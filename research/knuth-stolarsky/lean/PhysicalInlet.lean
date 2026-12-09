import PhysicalFour

/-! Population budgets and the rigidity of the physical prefix at a
four-occurrence cut with one skipped entry and two later reads of that entry. -/
namespace KS.PhysicalInlet
open KS.Crossings KS.PhysicalCrossingBounds KS.PhysicalObstruction KS.PhysicalMinimal
open KS.Propagation (population population_add_le)

private theorem replay {Y k L H d g f : Nat} {w : Nat→Nat}
    (short : Shorter L) (ok : KS.Endpoint.SiteChain Y k w) (len : k<L)
    (room : k+d≤H) (scaled : 2^(g+f)≤2^d*Y) :
    2^f*(population Y*2^g) ≤ 2^H := by
  have end_ := ok.2.1
  have pc := log_product_bound w k (end_ ▸ ok) (end_ ▸ short _ _ _ len ok)
  rw [end_] at pc
  have yp := (KS.Endpoint.entry_bounds ok k le_rfl).1
  rw [end_] at yp
  have le := log_scaled (x:=2^(g+f)) (by omega : Y≠0) scaled
  rw [Nat.log2_two_pow] at le
  calc
    _ = population Y * 2^(g+f) := by rw [Nat.pow_add]; ac_rfl
    _ ≤ population Y * 2^(d+Y.log2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)
    _ = (population Y * 2^Y.log2)*2^d := by rw [Nat.pow_add]; ac_rfl
    _ ≤ 2^k*2^d := Nat.mul_le_mul_right _ pc
    _ ≤ _ := by rw [←Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) room

abbrev head (p : Parents) (i L : Nat) := paths p (i+1) L
abbrev height (p : Parents) (i L : Nat) := i+tally (inner p (i+1)) L
abbrev bin (a : Nat→Nat) (p : Parents) (i L : Nat) := (a i*head p i L).log2

/-- Data used by the cut arithmetic. The tail may contain nonstar additions.
The only chronological segment required is the one ending at a crossing
that reads an old operand. -/
structure Access {L h} (q : Program L h) (i : Nat) : Prop where
  shorter : Shorter L
  atGate : i<L
  skip : Hole q.p i
  live : ∀ j, 0<j → j≤L → 0<paths q.p j L
  route : OneInlet q.p (i+1) L
  four : (cutSet q.p (i+1) L).card=4
  major : KS.PhysicalLayers.big q.p i+1=i
  wiring : ∃ t<L, ∃ u<L, i<t ∧ t<u ∧ ∃ b d : Bool, (q.p t b).val=i ∧ (q.p u d).val=i ∧
    cutSet q.p (i+1) L={(i,false),(i,true),(t,b),(u,d)}
  before_read : ∀ e∈cutSet q.p (i+1) L, ∀ j, i<j → j≤e.1 →
    (q.p j false).val=j ∨ (q.p j true).val=j
  nofull : ∀ e∈cutSet q.p (i+1) L, i<e.1 → ¬KS.PhysicalSix.Full q.p i L e

theorem Access.of_last {L h i} {q : Program L h} (m : Minimal (i:=i) q) : Access q i := by
  have ob := m.1
  obtain ⟨maj,wiring⟩ := KS.PhysicalFour.shape m
  refine ⟨ob.shorter,ob.atGate,ob.skip,ob.live,?_,KS.PhysicalFour.exactly_four m,maj,wiring,?_,?_⟩
  · intro j ij jl
    rcases ob.laterStar j (by omega) jl with f|t
    · exact Or.inl (by rw [f]; exact ij)
    · exact Or.inr (by rw [t]; exact ij)
  · intro e he j ij je
    have bound := (frontier_crosses q.p (i+1) L (List.mem_toFinset.mp he)).2
    exact ob.laterStar j ij (by omega)
  · exact fun _ he l => KS.PhysicalFive.no_full ob he l

theorem prefix_cap {L h i t j g f} {q : Program L h} (ob : Access q i)
    (before : j≤i) (late : i≤t) (tL : t<L) (room : height q.p i L<L)
    (scaled : 2^(g+f)≤2^(i-j)*(q.a j*head q.p i L)) :
    2^f*(population (q.a j*head q.p t L)*2^g)≤2^height q.p i L := by
  let ms := tally (missed q.p (i+1) (t+1)) L
  have site := labelled_site q.a q.p L q.start q.gate
  have live := ob.live _ (Nat.zero_lt_succ t) tL
  have part := tally_partition q.p (r:=i+1) (t:=t+1) (by omega) L
  have gain := compare_paths q.p (r:=i+1) (t:=t+1) (u:=i+1) (by omega) le_rfl L L le_rfl
  rw [max_eq_right live] at gain
  obtain ⟨k,hk,w,ok⟩ := term_construction q.a q.p site (l:=j) (by omega) (Nat.zero_lt_succ t) live
  change k≤j+tally (active q.p (t+1)) L at hk
  apply replay (d:=i-j+ms) ob.shorter ok (by unfold height at room; omega)
    (by dsimp [height,ms]; omega)
  apply scaled.trans
  rw [Nat.pow_add]
  calc
    _ ≤ 2^(i-j)*(q.a j*(2^ms*head q.p t L)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ gain)
    _ = _ := by ac_rfl

theorem no_budget {L h i H g b : Nat} {q : Program L h} (_ob : Access q i)
    (room : H+b≤L) (mass : q.a L<2^(g+b+1))
    (fit : population (q.a L)*2^g≤2^H) : False := by
  have site := labelled_site q.a q.p L q.start q.gate
  have sz := KS.Endpoint.entry_bounds site L le_rfl
  have pos : q.a L≠0 := by have := sz.1; omega
  have logle : (q.a L).log2≤g+b := by have := (Nat.log2_lt pos).mpr mass; omega
  have logL := log_scaled (d:=L) (x:=q.a L) (y:=1) (by decide) (by simpa using sz.2)
  simp only [show Nat.log2 1=0 by decide,Nat.add_zero] at logL
  have final : population (q.a L)*2^(q.a L).log2≤2^L := calc
    _ ≤ population (q.a L)*2^(g+b) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) logle)
    _ = (population (q.a L)*2^g)*2^b := by rw [Nat.pow_add,Nat.mul_assoc]
    _ ≤ 2^H*2^b := Nat.mul_le_mul_right _ fit
    _ ≤ _ := by rw [←Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) room
  apply Nat.not_lt_of_ge _ q.bad
  apply (KS.Endpoint.logarithmic_iff site).mpr
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (q.a L).log2)
  rwa [←Nat.pow_add,Nat.sub_add_cancel logL]

theorem room_access {L h i} {q : Program L h} (ob : Access q i) :
    height q.p i L+3≤L := by
  have route := ob.route
  have charge := crossing_charge q.p (Nat.zero_lt_succ i) route
  rw [if_pos (show i+1≤L from ob.atGate)] at charge
  change (allCross q.p (i+1) L).length+tally (inner q.p (i+1)) L+min i L≤L+1 at charge
  rw [min_eq_left ob.atGate.le] at charge
  have within : cutSet q.p (i+1) L ⊆ (allCross q.p (i+1) L).toFinset := by
    intro e he
    obtain ⟨cr,toL⟩ := frontier_crosses q.p (i+1) L (List.mem_toFinset.mp he)
    exact List.mem_toFinset.mpr (in_allCross q.p cr toL)
  have c := (Finset.card_le_card within).trans (List.toFinset_card_le _)
  rw [ob.four] at c
  dsimp [height]; omega

theorem room_four {L h i} {q : Program L h} (m : Minimal (i:=i) q) : height q.p i L+3≤L :=
  room_access (Access.of_last m)

/-- The endpoint equation, two replay seeds and all residual numeric
budgets at a minimal four-crossing obstruction. -/
structure Cut {L h : Nat} (q : Program L h) (i t u : Nat) : Prop where
  tLate : i<t
  ordered : t<u
  finalUse : u<L
  equation : q.a L = (q.a (i+1)*head q.p i L) +
    (q.a i*head q.p t L+q.a i*head q.p u L)
  high : 3*2^bin q.a q.p i L < q.a (i+1)*head q.p i L
  groupedHalf : 2*(population (q.a (i+1)*head q.p i L)*2^bin q.a q.p i L)≤2^height q.p i L
  range : q.a L<2^(bin q.a q.p i L+3)
  wiring : ∃ b d : Bool, (q.p t b).val=i ∧ (q.p u d).val=i ∧
    cutSet q.p (i+1) L={(i,false),(i,true),(t,b),(u,d)}

theorem cut_of_access {L h i : Nat} {q : Program L h} (ob : Access q i) :
    ∃ t u, Cut q i t u := by
  have site := labelled_site q.a q.p L q.start q.gate
  obtain ⟨t,tL,u,uL,it,tu,b,d,rt,ru,shape⟩ := ob.wiring
  let C := head q.p i L
  let z := q.a i
  let G := q.a (i+1)*C
  let A := z*C
  let g := A.log2
  let K := 2^g
  let H := height q.p i L
  let D := 2^H
  let Y := z*head q.p t L
  let Z := z*head q.p u L
  have pos := ob.live _ (Nat.zero_lt_succ i) ob.atGate
  have ap : 0<A := Nat.mul_pos ((KS.Endpoint.entry_bounds site i ob.atGate.le).1) pos
  have aup : A<2*K := by have l := (Nat.log2_lt (by omega : A≠0)).mp (Nat.lt_succ_self _); rw [pow_succ] at l; dsimp [K,g]; omega
  have alo : K≤A := Nat.log2_self_le (by omega)
  have room : H+3≤L := room_access ob
  have spare : H<L := by omega
  have equation : q.a L=G+(Y+Z) := by
    have eq := cut_equation q.p q.a L (i+1) q.gate (Nat.zero_lt_succ i) ob.atGate
    change q.a L=∑ e∈cutSet q.p (i+1) L,paths q.p (e.1+1) L*q.a (source q.p e) at eq
    rw [shape] at eq
    have d1 : i≠t := by omega
    have d2 : i≠u := by omega
    have d3 : t≠u := by omega
    simp [d1,d2,d3,source,rt,ru] at eq
    dsimp [G,C,Y,Z,z,head]
    rw [q.gate i ob.atGate,Nat.add_mul]
    simpa only [Nat.add_assoc,Nat.mul_comm] using eq
  have memT : (t,b)∈cutSet q.p (i+1) L := by rw [shape]; simp
  have memU : (u,d)∈cutSet q.p (i+1) L := by rw [shape]; simp
  have chron (j : Nat) (ij : i<j) (ju : j<u+1) := ob.before_read _ memU j ij (by simpa using Nat.le_of_lt_succ ju)
  have leHead (v : Nat) (iv : i≤v) (vu : v≤u) : head q.p v L≤C :=
    paths_dominate q.p (KS.PhysicalFive.reaches_through (q:=q) chron (Nat.lt_succ_self i)
      (v+1) (by omega) (by omega)) L
  have yA : Y≤A := Nat.mul_le_mul_left z (leHead t it.le tu.le)
  have zA : Z≤A := Nat.mul_le_mul_left z (leHead u (it.trans tu).le le_rfl)
  have gh : G≤2*A := by
    have hi := q.gate i ob.atGate
    have l := q.increasing.monotone (Nat.le_of_lt_succ (q.p i false).isLt)
    have r := q.increasing.monotone (Nat.le_of_lt_succ (q.p i true).isLt)
    have v := Nat.mul_le_mul_right C (show q.a (i+1)≤2*q.a i by omega)
    simpa only [G,A,z,Nat.mul_assoc] using v
  have lowG : K≤G := alo.trans (Nat.mul_le_mul_right C (q.increasing (Nat.lt_succ_self i)).le)
  have upper : q.a L<2^(g+3) := by rw [Nat.pow_add]; change q.a L<K*8; omega
  obtain ⟨k,hk,w,ok⟩ := KS.PhysicalSix.grouped_length q.a q.p site q.gate ob.atGate ob.skip pos
  have part := tally_partition q.p (r:=i+1) (t:=i+1) le_rfl L
  change KS.Endpoint.SiteChain G k w at ok
  have len : k≤H := by dsimp [H,height]; omega
  have gc : population G*K≤D := by
    simpa only [pow_zero,one_mul] using replay (d:=0) (g:=g) (f:=0) ob.shorter ok (by omega) (by change k+0≤H; omega) (by simpa [K] using lowG)
  have ycap (s : Nat) (past : i<s) (end_ : s<L) :
      population (z*head q.p s L)*K≤D := by
    have zc := prefix_cap (g:=g) (f:=0) ob (j:=i) le_rfl past.le end_ spare (by simpa only [Nat.add_zero,Nat.sub_self,pow_zero,one_mul] using alo)
    simpa only [pow_zero,one_mul] using zc
  have size : 4*K≤q.a L := by
    by_contra! low
    have yc := ycap t it tL
    have zc := ycap u (it.trans tu) uL
    change population Y*K≤D at yc
    change population Z*K≤D at zc
    have pp := (population_add_le G (Y+Z)).trans (Nat.add_le_add_left (population_add_le Y Z) _)
    rw [←equation] at pp
    have pop := Nat.mul_le_mul_right K pp
    simp only [Nat.add_mul] at pop
    apply no_budget (H:=H+2) (g:=g) (b:=1) ob (by omega)
    · rw [Nat.pow_add]; change q.a L<K*2*2; omega
    · rw [Nat.pow_add]; change population (q.a L)*K≤D*4; omega
  have notFull := ob.nofull _ memT it
  have miss : 0<tally (missed q.p (i+1) (t+1)) L := by
    by_contra! eq
    exact notFull ⟨rt,Nat.eq_zero_of_le_zero eq⟩
  have reach : 0<paths q.p (t+1) (u+1) := KS.PhysicalFive.reaches_through (q:=q) chron
    (by omega) _ (by omega) le_rfl
  have inact : active q.p (t+1) ((u+1)-1)=false := by
    have zero := paths_before q.p (t+1) (q.p u d) (by omega)
    cases d <;> simp [active] at zero ⊢ <;> simp [zero]
  obtain ⟨k',hk',w',ok'⟩ := paired_construction q.a q.p site ob.atGate.le (Nat.le_refl i)
    (Nat.zero_lt_succ t) (Nat.succ_lt_succ tu) reach inact (ob.live _ (Nat.zero_lt_succ t) tL)
  change KS.Endpoint.SiteChain (Y+Z) k' w' at ok'
  change k'≤i+tally (active q.p (t+1)) L+1 at hk'
  have laterPart := tally_partition q.p (r:=i+1) (t:=t+1) (by omega) L
  have len' : k'≤H := by dsimp [H,height]; omega
  have smallPair : Y+Z<K := by
    by_contra! big
    have cap : population (Y+Z)*K≤D := by
      simpa only [pow_zero,one_mul] using replay (d:=0) (g:=g) (f:=0) ob.shorter ok' (by omega) (by change k'+0≤H; omega) (by simpa [K] using big)
    have pp := Nat.mul_le_mul_right K (population_add_le G (Y+Z))
    rw [←equation,Nat.add_mul] at pp
    apply no_budget (H:=H+1) (g:=g) (b:=2) ob (by omega) upper
    rw [pow_succ]; change population (q.a L)*K≤D*2; omega
  have high : 3*K<G := by omega
  have half : 2*(population G*K)≤D := by
    exact replay (d:=0) (g:=g) (f:=1) ob.shorter ok (by omega) (by change k+0≤H; omega) (by rw [pow_succ]; change K*2≤1*G; omega)
  exact ⟨t,u,it,tu,uL,equation,high,half,upper,b,d,rt,ru,shape⟩

theorem cut {L h i} {q : Program L h} (m : Minimal (i:=i) q) : ∃ t u, Cut q i t u :=
  cut_of_access (Access.of_last m)

/-- A single failure to double after the first prefix gate gives a factor
3/4 loss across that gate and its predecessor. This applies to nonstar gates. -/
theorem high_growth {L h : Nat} {q : Program L h} {j k : Nat} (kL : k≤L)
    (fast : 3*2^(k-j)*q.a j < 4*q.a k) {i : Nat} (two : j+1≤i) (end_ : i<k) :
    q.a (i+1)=2*q.a i := by
  by_contra no
  have pos : 0<i := by omega
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  let a := q.a
  have prev : a (v+1)≤2*a v := by
    have x := q.increasing.monotone (Nat.le_of_lt_succ (q.p v false).isLt)
    have y := q.increasing.monotone (Nat.le_of_lt_succ (q.p v true).isLt)
    rw [show a (v+1)=q.a (q.p v false)+q.a (q.p v true) from q.gate _ (by omega)]; dsimp [a]; omega
  have drop : a (v+2)≤3*a v := by
    change q.a (v+1+1)≤3*q.a v
    change q.a (v+1+1)≠2*q.a (v+1) at no
    have h1 := (q.p (v+1) false).isLt
    have h2 := (q.p (v+1) true).isLt
    have first := q.increasing.monotone (Nat.le_of_lt_succ h1)
    have second := q.increasing.monotone (Nat.le_of_lt_succ h2)
    have add := q.gate (v+1) (by omega)
    by_cases h1' : (q.p (v+1) false).val≤v
    · have := q.increasing.monotone h1'; dsimp [a] at *; omega
    · by_cases h2' : (q.p (v+1) true).val≤v
      · have := q.increasing.monotone h2'; dsimp [a] at *; omega
      · rw [show (q.p (v+1) false).val=v+1 by omega,show (q.p (v+1) true).val=v+1 by omega] at add
        omega
  have mono : ∀ j k, j≤k → k≤L → q.a j≤q.a k := fun _ _ le _ => q.increasing.monotone le
  have beg := growth q.a q.p mono q.gate j v (by omega) (by omega)
  have tail := growth q.a q.p mono q.gate (v+2) k (by omega) kL
  have eval : 4*q.a k≤3*2^(k-j)*q.a j := calc
    _ ≤ 4*(2^(k-(v+2))*(3*(2^(v-j)*q.a j))) := Nat.mul_le_mul_left _ (tail.trans
      (Nat.mul_le_mul_left _ (drop.trans (Nat.mul_le_mul_left 3 beg))))
    _ = _ := by rw [show k-j=(k-(v+2))+(v-j)+2 by omega,Nat.pow_add,Nat.pow_add]; ring
  omega

/-- The two pre-hole gates in any minimal witness have the form
p, p+v, 2p. The physical prefix from v can have only its first
gate fail to double, even when it contains earlier nonstar sites. -/
theorem shape_of_access {L h i : Nat} {q : Program L h} (o : Access q i) :
    ∃ k j, i=k+1 ∧ j<k ∧ q.a i=q.a k+q.a j ∧ q.a (i+1)=2*q.a k ∧
      3*q.a j<q.a k ∧ 3*2^(k-j)*q.a j<4*q.a k ∧
      KS.PhysicalLayers.big q.p k=k ∧ KS.PhysicalLayers.side q.p k=j ∧
      KS.PhysicalLayers.big q.p i=k ∧ KS.PhysicalLayers.side q.p i=k ∧
      (∀ d, j<d → d<k → q.a (d+1)=2*q.a d) := by
  have site := labelled_site q.a q.p L q.start q.gate
  obtain ⟨t,u,c⟩ := cut_of_access o
  have major := o.major
  let k := KS.PhysicalLayers.big q.p i
  let j := KS.PhysicalLayers.side q.p k
  let l := KS.PhysicalLayers.big q.p k
  let b := KS.PhysicalLayers.side q.p i
  let C := head q.p i L
  let z := q.a i
  let G := q.a (i+1)*C
  let g := bin q.a q.p i L
  let K := 2^g
  let H := height q.p i L
  let D := 2^H
  let P := q.a k
  have ki : k+1=i := major
  have kL : k<L := by have := o.atGate; omega
  have ji : j≤l := (KS.PhysicalLayers.bounds q.p k).1
  have li : l≤k := (KS.PhysicalLayers.bounds q.p k).2
  have bi : b≤k := (KS.PhysicalLayers.bounds q.p i).1
  have room : H+3≤L := room_access o
  have zz : z=q.a l+q.a j := by
    change q.a i=q.a l+q.a j
    rw [←ki,q.gate k kL,KS.PhysicalLayers.split_pair q.p k q.a]
  have gate : q.a (i+1)=P+q.a b := by
    rw [q.gate i o.atGate,KS.PhysicalLayers.split_pair q.p i q.a]
  have kp := Nat.two_pow_pos g
  have pz : 0<C := o.live _ (Nat.zero_lt_succ i) o.atGate
  have apo := (KS.Endpoint.entry_bounds site i o.atGate.le).1
  have zie : z*C≠0 := Nat.mul_ne_zero (by dsimp [z]; omega) (by omega)
  have az : z*C<2*K := by
    have x := (Nat.log2_lt zie).mp (Nat.lt_succ_self _); rw [pow_succ] at x
    change z*C<2*2^(z*C).log2; omega
  have eq' : G=P*C+q.a b*C := by dsimp [G]; rw [gate,Nat.add_mul]
  have high : 3*K<G := c.high
  have pc : 3*K<2*(P*C) := by
    have x := Nat.mul_le_mul_right C (q.increasing.monotone bi)
    change q.a b*C≤P*C at x
    omega
  have tooLow (s : Nat) (is : i≤s) (sL : s<L) (v : Nat) (vk : v≤k) (f : Nat)
      (scaled : 2^(g+f)≤2^(k-v)*(q.a v*C)) :
      2^(f+1)*(population (q.a v*head q.p s L)*K) ≤ D := by
    apply prefix_cap (g:=g) (f:=f+1) o (by omega) is sL (by change H<L; omega)
    rw [show i-v=(k-v)+1 by omega,show g+(f+1)=(g+f)+1 by omega,Nat.pow_succ,Nat.pow_succ]
    have := Nat.mul_le_mul_right 2 scaled
    rwa [Nat.mul_right_comm (2^(k-v)) 2]
  have half (s : Nat) (past : i≤s) (end_ : s<L) (v : Nat) (vk : v≤k) :
      2*(population (q.a v*head q.p s L)*K)≤D := by
    apply tooLow s past end_ v vk 0
    have g := growth q.a q.p (fun _ _ le _ => q.increasing.monotone le) q.gate v k vk kL.le
    have gg := Nat.mul_le_mul_right C g
    rw [Nat.mul_assoc] at gg
    change P*C≤_ at gg
    change K≤_; omega
  have quarter (s : Nat) (past : i≤s) (end_ : s<L) (v : Nat) (vk : v≤k)
      (slow : 4*P≤3*2^(k-v)*q.a v) : 4*(population (q.a v*head q.p s L)*K)≤D := by
    apply tooLow s past end_ v vk 1
    have h := Nat.mul_le_mul_right C slow
    simp only [Nat.mul_assoc] at h
    rw [pow_succ]; change K*2≤_; omega
  have survive (lowT : 4*(population (z*head q.p t L)*K)≤3*D)
      (lowU : 4*(population (z*head q.p u L)*K)≤3*D) : False := by
    have pp := (population_add_le G (z*head q.p t L+z*head q.p u L)).trans
      (Nat.add_le_add_left (population_add_le _ _) _)
    have eq := c.equation
    change q.a L=G+(z*head q.p t L+z*head q.p u L) at eq
    rw [←eq] at pp
    have pop := Nat.mul_le_mul_right K pp
    simp only [Nat.add_mul] at pop
    have total : 2*(population G*K)≤D := c.groupedHalf
    apply no_budget (H:=H+1) (g:=g) (b:=2) o (by omega) c.range
    rw [pow_succ]; change population (q.a L)*K≤D*2; omega
  have diff : j<l := by
    by_contra! e
    have ej : j=l := by omega
    rw [ej] at zz
    have cap (s : Nat) (past : i≤s) (end_ : s<L) : 4*(population (z*head q.p s L)*K)≤3*D := by
      have eq : z*head q.p s L=2^1*(q.a l*head q.p s L) := by rw [zz,Nat.add_mul]; omega
      rw [eq,KS.Propagation.population_scale]
      have v := half s past end_ l li; omega
    exact survive (cap _ c.tLate.le (c.ordered.trans c.finalUse)) (cap _ (c.tLate.trans c.ordered).le c.finalUse)
  have quick : 3*2^(k-j)*q.a j<4*P := by
    by_contra! slow
    have cap (s : Nat) (past : i≤s) (end_ : s<L) : 4*(population (z*head q.p s L)*K)≤3*D := by
      have bigCap := half s past end_ l li
      have smallCap := quarter s past end_ j (ji.trans li) slow
      rw [zz,Nat.add_mul]
      have pp := Nat.mul_le_mul_right K (population_add_le (q.a l*head q.p s L) (q.a j*head q.p s L))
      rw [Nat.add_mul] at pp; omega
    exact survive (cap _ c.tLate.le (c.ordered.trans c.finalUse)) (cap _ (c.tLate.trans c.ordered).le c.finalUse)
  have previous (gap : j+1<k) (v : Nat) (vk : v<k) : 2*q.a v≤P := by
    have kpos : 0<k := by omega
    have doubling := high_growth (q:=q) (j:=j) (k:=k) kL.le quick (i:=k-1) (by omega) (by omega)
    rw [show k-1+1=k by omega] at doubling
    have le := q.increasing.monotone (show v≤k-1 by omega)
    change _≤q.a k; omega
  have lk : l=k := by
    by_contra ne
    have pl := previous (by omega) l (by omega)
    have pj := previous (by omega) j (by omega)
    have less : P<z := q.increasing (by dsimp [k]; omega : k<i)
    omega
  rw [lk] at zz
  have pro : 3*q.a j<P := by
    have h := az
    rw [zz,Nat.add_mul] at h
    change P*C+q.a j*C<2*K at h
    have less : (3*q.a j)*C<P*C := by rw [Nat.mul_assoc]; omega
    exact Nat.lt_of_mul_lt_mul_right less
  have gap : j+1<k := by
    have growth' := growth q.a q.p (fun _ _ le _ => q.increasing.monotone le) q.gate j k (ji.trans li) kL.le
    by_contra! no
    have jk : k=j+1 := by omega
    rw [show k-j=1 by omega] at growth'
    change P≤2*q.a j at growth'; omega
  have bk : b=k := by
    by_contra ne
    have bound := previous gap b (by omega)
    have lo := Nat.mul_le_mul_right C bound
    rw [Nat.mul_assoc] at lo
    have less : P*C<2*K := (Nat.mul_le_mul_right C (q.increasing (show k<i by omega)).le).trans_lt az
    omega
  exact ⟨k,j,ki.symm,by omega,zz,by rw [gate,bk]; change P+P=2*P; omega,pro,quick,lk,rfl,rfl,bk,
    fun d low high => high_growth (q:=q) kL.le quick low high⟩

theorem shape {L h i : Nat} {q : Program L h} (m : Minimal (i:=i) q) :
    ∃ k j, i=k+1 ∧ j<k ∧ q.a i=q.a k+q.a j ∧ q.a (i+1)=2*q.a k ∧
      3*q.a j<q.a k ∧ 3*2^(k-j)*q.a j<4*q.a k ∧
      KS.PhysicalLayers.big q.p k=k ∧ KS.PhysicalLayers.side q.p k=j ∧
      KS.PhysicalLayers.big q.p i=k ∧ KS.PhysicalLayers.side q.p i=k ∧
      (∀ d, j<d → d<k → q.a (d+1)=2*q.a d) :=
  shape_of_access (Access.of_last m)

/-- The forced full-cost link at either actual later read gives a
strictly more than three-quarters path ratio. -/
theorem right_ratio_of_access {L h i t u : Nat} {q : Program L h} (o : Access q i)
    (cut : Cut q i t u) (s : Nat) (atUse : s=t ∨ s=u) :
    3*2^(tally (missed q.p (i+1) (s+1)) L)*head q.p s L < 4*head q.p i L := by
  let z := q.a i
  let G := q.a (i+1)*head q.p i L
  let g := bin q.a q.p i L
  let K := 2^g
  let H := height q.p i L
  let D := 2^H
  let ms := tally (missed q.p (i+1) (s+1)) L
  have site := labelled_site q.a q.p L q.start q.gate
  have room : H+3≤L := room_access o
  have zpos : 0<z := (KS.Endpoint.entry_bounds site i o.atGate.le).1
  have live := o.live _ (Nat.zero_lt_succ i) o.atGate
  have zc := Nat.mul_pos zpos live
  change 0<z*head q.p i L at zc
  have low : K≤z*head q.p i L := Nat.log2_self_le zc.ne'
  have full := cut.high
  change 3*K<G at full
  have headBound : G≤2*z*head q.p i L := by
    apply Nat.mul_le_mul_right
    rw [q.gate i o.atGate]
    have l := q.increasing.monotone (Nat.le_of_lt_succ (q.p i false).isLt)
    have r := q.increasing.monotone (Nat.le_of_lt_succ (q.p i true).isLt)
    dsimp [z]; omega
  have leT := cut.tLate
  have tu := cut.ordered
  have uL := cut.finalUse
  have sL : s<L := by rcases atUse with e|e <;> omega
  have is_ : i<s := by rcases atUse with e|e <;> omega
  have basic (v : Nat) (past : i≤v) (end_ : v<L) : population (z*head q.p v L)*K ≤ D := by
    have p := prefix_cap (g:=g) (f:=0) o (j:=i) le_rfl past end_ (by change H<L; omega) (by simpa using low)
    simpa only [pow_zero,one_mul] using p
  by_contra! small
  have sz := Nat.mul_le_mul_left z small
  have eq1 : z * (3*2^ms*head q.p s L) = 3*(2^ms*(z*head q.p s L)) := by ac_rfl
  have eq2 : z * (4*head q.p i L) = 4*(z*head q.p i L) := by ac_rfl
  rw [eq1,eq2] at sz
  rw [Nat.mul_assoc] at headBound
  have scale : 2^(g+1) ≤ 2^ms*(z*head q.p s L) := by rw [pow_succ]; change K*2≤_; omega
  have active := tally_partition q.p (r:=i+1) (t:=s+1) (by omega) L
  have liveS := o.live _ (Nat.zero_lt_succ s) sL
  obtain ⟨k,hk,w,ok⟩ := term_construction q.a q.p site o.atGate.le (Nat.zero_lt_succ s) liveS
  change k≤i+tally (KS.PhysicalCrossingBounds.active q.p (s+1)) L at hk
  have hl : k+ms≤H := by dsimp [ms,H,height]; omega
  have cap : 2*(population (z*head q.p s L)*K)≤D :=
    replay (g:=g) (f:=1) o.shorter ok (by omega) hl scale
  have tcap := basic t leT.le (tu.trans uL)
  have ucap := basic u (leT.trans tu).le uL
  have gcap := cut.groupedHalf
  change 2*(population G*K)≤D at gcap
  have pp := (population_add_le G (z*head q.p t L+z*head q.p u L)).trans
    (Nat.add_le_add_left (population_add_le _ _) _)
  have eq := cut.equation
  change q.a L=G+(z*head q.p t L+z*head q.p u L) at eq
  rw [←eq] at pp
  have pop := Nat.mul_le_mul_right K pp
  simp only [Nat.add_mul] at pop
  apply no_budget (H:=H+1) (g:=g) (b:=2) o (by omega) cut.range
  rw [pow_succ]; change population (q.a L)*K≤D*2
  rcases atUse with e|e <;> subst s <;> omega

theorem right_ratio {L h i t u : Nat} {q : Program L h} (m : Minimal (i:=i) q)
    (cut : Cut q i t u) (s : Nat) (atUse : s=t ∨ s=u) :
    3*2^(tally (missed q.p (i+1) (s+1)) L)*head q.p s L < 4*head q.p i L :=
  right_ratio_of_access (Access.of_last m) cut s atUse

end KS.PhysicalInlet
