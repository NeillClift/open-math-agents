// Exhaust every ordered parent-pair spelling through the selected depth.
const limit=Number(process.argv[2]||10), opts=[], candidates=[];
const a=[1],rho=[0],index=[0],parents=[[-1,-1]],gaps=[];
let seen=0;
function dfs(depth,f,D,bad,zero,S) {
  if(depth){
    seen++;
    const target=a[depth];
    if(opts[target]===undefined||depth<opts[target])opts[target]=depth;
    if(zero===2&&S>0&&!bad&&D>=S+rho[depth]){
      if(!candidates[target]||depth<candidates[target].d)
        candidates[target]={d:depth,a:a.slice(0,depth+1),parents:parents.slice(0,depth+1),g:gaps.slice(0,f),rho:rho[depth],D,S};
    }
  }
  if(depth===limit)return;
  const slot=depth+1;
  for(let i=depth;i>=0;i--){
    if(2*a[i]<=a[depth])break;
    for(let j=i;j>=0;j--){
      const v=a[i]+a[j];if(v<=a[depth])break;
      a[slot]=v;parents[slot]=[i,j];
      if(i===j){
        rho[slot]=rho[i]+1;index[slot]=index[i];
        dfs(slot,f,D+1,bad,zero,S);
      }else{
        rho[slot]=rho[i];index[slot]=f+1;
        const g=rho[i]-rho[j];gaps[f]=g;
        dfs(slot,f+1,D,bad||(f>0&&index[j]===f),zero+(g===0),S+Math.max(0,-g));
      }
    }
  }
}
dfs(0,0,0,false,0,0);
console.log('chains',seen,'optimal candidates',candidates.map((c,n)=>c&&c.d===opts[n]?n:null).filter(Boolean));
for(const c of candidates)if(c&&c.d===opts[c.a[c.a.length-1]])console.log(JSON.stringify(c));
