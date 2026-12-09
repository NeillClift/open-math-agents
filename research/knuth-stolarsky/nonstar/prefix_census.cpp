// Exhaustive numeric prefixes, and star witnesses for pairs that miss the uniform bound.
// Compile with a C++20 compiler. The default depth is 10; use --witnesses to print witnesses.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string_view>
#include <stdexcept>
#include <vector>

int ceil_log2(std::uint64_t x) { return static_cast<int>(std::bit_width(x-1)); }

// sigma=Q/2^lambda(Q). For each binade, bound costs at the lower end
// of its feasible interval; a larger sigma only reduces the caps.
bool mantissa_bound(int i,unsigned t,unsigned w,int d) {
    using u64=std::uint64_t;
    const u64 u=w+t, U=w+u, W=std::bit_floor(U);
    for(int h=1;h<=d;++h) for(const u64 K:{W,2*W}) {
        const u64 left=u64(1)<<h;
        const u64 den=left*U;
        const u64 lo=std::max(den,(2*left-1)*K);
        if(lo>=2*den || lo*u>=K*den || lo*(u64(t)<<d)>=K*den)
            continue;
        auto cap=[&](u64 z,int len)->u64 {
            const int binade=static_cast<int>(std::bit_width((z*lo)/den))-1;
            if(binade>len) throw std::logic_error("impossible projected length");
            return std::min<u64>(std::popcount(z),u64(1)<<(len-binade));
        };
        const u64 atoms=cap(w,i)+cap(t,i-d);
        const u64 cu=std::min(cap(u,i+1),atoms);
        const u64 cU=std::min(cap(U,i+2),atoms);
        const u64 cHU=std::min(cap((2*left+1)*U,i+h+4),2*cU);
        if((cHU+cU+2*cu)*K > (u64(16)<<i)) return false;
    }
    return true;
}

struct PairSearch {
    int want, end;
    std::vector<int> steps{1};
    bool visit(int left, bool seen) {
        int x=steps.back();
        if (x==end) return seen;
        if (!left || (x<<left)<end || (!seen && x>want)) return false;
        for (int k=static_cast<int>(steps.size())-1;k>=0;--k) {
            int y=x+steps[k];
            if (y>end || (!seen && y>want)) continue;
            steps.push_back(y);
            if (visit(left-1,seen || y==want)) return true;
            steps.pop_back();
        }
        return false;
    }
    bool find(int depth) {
        if(!visit(depth,want==1)) return false;
        if(steps.empty() || steps.front()!=1 || steps.back()!=end ||
           steps.size()>static_cast<std::size_t>(depth+1) ||
           std::find(steps.begin(),steps.end(),want)==steps.end())
            throw std::logic_error("invalid star witness endpoints");
        for(std::size_t j=1;j<steps.size();++j) {
            const auto pos=steps.begin()+j;
            if(!std::binary_search(steps.begin(),pos,steps[j]-steps[j-1]))
                throw std::logic_error("invalid star witness addition");
        }
        return true;
    }
};

struct Census {
    const int depth, limit;
    const bool skip_uniform_subtrees;
    std::vector<std::vector<unsigned char>> min_index;
    std::vector<std::vector<std::uint64_t>> marks;
    std::array<int, 16> chain{1};
    std::array<std::uint64_t,16> visits{};
    std::uint64_t epoch=0;
    Census(int d,bool skip): depth(d),limit(1<<d),skip_uniform_subtrees(skip),min_index(limit+1),
                             marks(d+1,std::vector<std::uint64_t>(limit+1)) {
        for(int w=1;w<=limit;++w) min_index[w].resize(w,255);
    }
    void visit(int i) {
        const int w=chain[i];
        ++visits[i];
        const int small=i-static_cast<int>(std::bit_width(static_cast<unsigned>(w))-1);
        if(skip_uniform_subtrees && (1 << (small+1)) >= 5*(depth-small)+8) return;
        for(int k=0;k<i;++k) {
            auto& known=min_index[w][chain[k]];
            known=std::min<unsigned char>(known,static_cast<unsigned char>(i));
        }
        if (i==depth) return;
        const auto tag=++epoch;
        for (int j=i;j>=0;--j) {
            for(int k=j;k>=0;--k) {
                int n=chain[j]+chain[k];
                if(n<=w) break;
                if(marks[i][n]==tag) continue;
                marks[i][n]=tag;
                chain[i+1]=n;
                visit(i+1);
            }
        }
    }
    int run(bool print_witnesses) {
        visit(0);
        std::printf("Numeric enumeration finished through %d\n",depth);
        std::fflush(stdout);
        std::array<std::array<std::uint64_t,8>,16> stats{};
        int unsettled=0;
        for(int w=2;w<=limit;++w) for(int t=1;t<w;++t) {
            int i=min_index[w][t];
            if(i>depth) continue;
            auto& row=stats[i];
            ++row[0];
            unsigned u=w+t, U=u+w;
            int b=ceil_log2(22*U+3*u)-4;
            int cost=3*std::popcount(U)+2*std::popcount(u);
            if(ceil_log2(cost)<=i+5-b) {++row[1];continue;}
            PairSearch first{t,w};
            if(first.find(i)) {
                ++row[2];
                if(print_witnesses) {
                    std::printf("prefix %d %d %d:",i,t,w);
                    for(int x:first.steps) std::printf(" %d",x);
                    std::puts("");
                }
                continue;
            }
            PairSearch next{static_cast<int>(u),static_cast<int>(U)};
            if(next.find(i+2)) {
                ++row[3];
                if(print_witnesses) {
                    std::printf("boundary %d %d %d:",i,t,w);
                    for(int x:next.steps) std::printf(" %d",x);
                    std::puts("");
                }
                continue;
            }
            int d=0;
            while ((t<<d)<w) ++d;
            // Every residual pair has i-j=d and growth strictly greater than
            // 3/4 - 2^(-d-1). Above 3/4 all but the first gate double.
            const int maxw=t<<d;
            if(4*w<=3*maxw-2*t ||
               (4*w>3*maxw && w%(1<<(d-1))!=0)) {
                ++row[4];continue;
            }
            bool all_h=true;
            for(int h=1;h<=d;++h) {
                std::uint64_t scale=std::uint64_t(1)<<(h+3);
                int bh=ceil_log2(scale*U+6*U+3*u)-(h+3);
                std::uint64_t shifted=((std::uint64_t(1)<<(h+1))+1)*U;
                int costh=std::popcount(shifted)+std::popcount(U)+2*std::popcount(u);
                if(ceil_log2(costh)>i+5-bh) {all_h=false;break;}
            }
            if(all_h) {++row[5];continue;}
            if(mantissa_bound(i,t,w,d)) {++row[6];continue;}
            ++row[7];++unsettled;
            std::printf("unsettled i=%d t=%d w=%d\n",i,t,w);
            std::fflush(stdout);
        }
        std::printf("Uniform subtree suppression %s\n",skip_uniform_subtrees?"on":"off");
        std::puts("depth prefixes_visited new_pairs uniform star_prefix star_boundary growth combined_U mantissa unsettled");
        for(int i=1;i<=depth;++i) {
            const auto& r=stats[i];
            std::printf("%d %llu",i,(unsigned long long)visits[i]);
            for(int j=0;j<8;++j) std::printf(" %llu",(unsigned long long)r[j]);
            std::puts("");
        }
        return unsettled?1:0;
    }
};

int main(int argc,char**argv) {
    int depth=10;
    bool witnesses=false, fast=false;
    for(int a=1;a<argc;++a) {
        if(std::string_view(argv[a])=="--witnesses") witnesses=true;
        else if(std::string_view(argv[a])=="--fast") fast=true;
        else depth=std::atoi(argv[a]);
    }
    if(depth<1 || depth>14) return 2;
    return Census(depth,fast).run(witnesses);
}
