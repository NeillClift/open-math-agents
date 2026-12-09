import PhysicalInlet

/-! The first gate of the forced growth run uses its predecessor. This is
a physical statement, including prefixes containing earlier nonstar gates. -/
namespace KS.PhysicalIngress
open KS.PhysicalInlet KS.PhysicalLayers KS.PhysicalMinimal
open KS.PhysicalCrossingBounds KS.PhysicalObstruction KS.Crossings

/-- The local four-cut certificate plus the global minimal number of holes.
No chronology is assumed after its crossing gates. -/
structure Ranked {L h} (q : Program L h) (i : Nat) : Prop extends Access q i where
  fewer : ∀ k<h, ¬Nonempty (Program L k)

private theorem oriented (p : Parents) (i : Nat) :
    (KS.PhysicalThree.orient p i false).val=big p i ∧
    (KS.PhysicalThree.orient p i true).val=side p i := by
  have order := KS.PhysicalThree.ordered p i
  rcases KS.PhysicalThree.orient_sides p i with ⟨x,y⟩|⟨x,y⟩ <;>
    rw [x,y] at order ⊢ <;> dsimp [big,side] <;> omega

theorem endpoint_doubles {L h : Nat} {q : Program L h} (i : Nat) (iL : i<L)
    (double : q.a (i+1)=2*q.a i) : ∀ d, (q.p i d).val=i := by
  have f := Nat.le_of_lt_succ (q.p i false).isLt
  have t := Nat.le_of_lt_succ (q.p i true).isLt
  have fv := q.increasing.monotone f
  have tv := q.increasing.monotone t
  have g := q.gate i iL
  intro d
  cases d
  · by_contra ne
    have := q.increasing (lt_of_le_of_ne f ne)
    omega
  · by_contra ne
    have := q.increasing (lt_of_le_of_ne t ne)
    omega

/-- If there are precisely two later reads of z, every gate strictly
after the hole uses only z or labels on its own side. -/
theorem later {L h i t u : Nat} {q : Program L h} (m : Ranked q i) (c : Cut q i t u)
    (r : Nat) (ir : i<r) (rL : r<L) (f : Bool) : i≤(q.p r f).val := by
  by_contra! less
  have in_ := KS.PhysicalThree.edge_mem q.p (show crossing q.p (i+1) (r,f) from
    ⟨by dsimp [source]; omega,by dsimp; omega⟩) (m.1.live _ (Nat.zero_lt_succ r) rL)
  obtain ⟨b,d,xt,xu,exactly⟩ := c.wiring
  rw [exactly] at in_
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at in_
  rcases in_ with ⟨e,_⟩|⟨e,_⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

/-- If a skipped interval is used only once, its only receiver is
chronological and can absorb all its generators. The gate itself and
its receiver may have their slots ordered either way. -/
theorem no_unique {L h i r t : Nat} {q : Program L h} (m : Ranked q i)
    (skip : big q.p r<r) (past : r<t) (tL : t<L)
    (star : big q.p t=t) (below : big q.p r<side q.p t) (used : side q.p t≤r)
    (only : ∀ j, r<j → j<L → j≠t → ∀ b, (q.p j b).val≤big q.p r ∨ r<(q.p j b).val) : False := by
  let p := KS.PhysicalThree.orient q.p
  have major (s : Nat) : (p s false).val=big q.p s := (oriented _ _).1
  have minor (s : Nat) : (p s true).val=side q.p s := (oriented _ _).2
  have gates (j : Nat) (jL : j<L) : q.a (j+1)=q.a (p j false)+q.a (p j true) := by
    rw [major,minor,split_pair,q.gate j jL]
  have on (j : Nat) (rj : r<j) (jL : j<L) (ne : j≠t) (b : Bool) :
      (p j b).val≤big q.p r ∨ r<(p j b).val := by
    rcases KS.PhysicalThree.orient_sides q.p j with ⟨l,s⟩|⟨l,s⟩ <;>
      cases b <;> simp only [p,l,s] <;> exact only j rj jL ne _
  obtain ⟨d,x,c,len,fewer,one,strict,end_,steps⟩ := KS.PhysicalBypass.single_exit_rewrite
    q.a p q.start q.increasing gates skip past tL (major r)
    (by rw [minor]; exact (bounds q.p r).1) ((major t).trans star)
    (by rw [minor]; exact below) (by rw [minor]; exact used) on
  rw [show KS.PhysicalBypass.holes p L=KS.PhysicalBypass.holes q.p L from KS.PhysicalThree.cnt _ _] at fewer
  by_cases de : d=L
  · subst d
    exact m.fewer _ (q.count ▸ fewer) ⟨⟨x,c,one,strict,steps,rfl,end_ ▸ q.bad⟩⟩
  · have wins := m.1.shorter _ d x (by omega) (labelled_site x c d one steps)
    rw [end_] at wins
    exact Nat.not_lt_of_ge (wins.trans len) q.bad

/-- The optional first step v→U in the inlet is chronological. Physical
liveness supplies the two true reads and precludes a separate bypass there. -/
theorem entry_gate {L h i k j : Nat} {q : Program L h} (m : Ranked q i)
    (ki : k+1=i) (jk : j<k) (receiver : big q.p k=k) (saved : side q.p k=j)
    (cutMajor : big q.p i=k) (cutMinor : side q.p i=k)
    (doubles : ∀ s, j<s → s<k → q.a (s+1)=2*q.a s) : big q.p j=j := by
  have kL : k<L := by have := m.1.atGate; omega
  obtain ⟨t,u,c⟩ := cut_of_access m.toAccess
  by_contra ne
  have skip : big q.p j<j := lt_of_le_of_ne (bounds _ _).2 ne
  apply no_unique m skip jk kL receiver (saved ▸ skip) saved.le
  intro s js sL sk d
  right
  by_cases below : s<k
  · rw [endpoint_doubles s sL (doubles s js below) d]; exact js
  by_cases eq : s=i
  · subst s
    have sz : k≤(q.p i d).val := by
      cases d <;> dsimp [big,side] at cutMajor cutMinor <;> omega
    omega
  · exact jk.trans_le ((show k≤i by omega).trans (later m c s (by omega) sL d))

/-- With v the saved small operand, U at its next gate, all gates from
U up to P are physical doublings and U>3v/2. -/
theorem inlet {L h i : Nat} {q : Program L h} (m : Ranked q i) :
    ∃ k j w, i=k+1 ∧ j+1<k ∧ w≤j ∧ big q.p k=k ∧ side q.p k=j ∧
      big q.p i=k ∧ side q.p i=k ∧ big q.p j=j ∧ side q.p j=w ∧
      q.a (j+1)=q.a j+q.a w ∧ q.a j<2*q.a w ∧
      q.a k=2^(k-(j+1))*q.a (j+1) ∧ (∀ d, j<d → d<k → ∀ b, (q.p d b).val=d) := by
  obtain ⟨k,j,ki,jk,_,_,three,fast,mk,sk,mi,si,dbl⟩ := KS.PhysicalInlet.shape_of_access m.toAccess
  have kL : k<L := by have := m.1.atGate; omega
  have hop := entry_gate m ki.symm jk mk sk mi si dbl
  let w := side q.p j
  have wj : w≤j := hop ▸ (bounds q.p j).1
  have value : q.a (j+1)=q.a j+q.a w := by rw [q.gate _ (by omega),←split_pair,hop]
  have coeff : ∀ x, j+1≤x → x≤k → q.a x=2^(x-(j+1))*q.a (j+1) := by
    intro x
    induction x with
    | zero => omega
    | succ x ih =>
      intro lo hi
      by_cases same : x=j
      · subst x; simp
      · rw [dbl x (by omega) (by omega),ih (by omega) (by omega),
          show x+1-(j+1)=x-(j+1)+1 by omega,pow_succ]
        ac_rfl
  have total := coeff k (by omega) le_rfl
  have gap : j+1<k := by
    by_contra! no
    have eq : k=j+1 := by omega
    have le := q.increasing.monotone wj
    rw [eq,value] at three; omega
  let F := 2^(k-(j+1))
  have ratio : q.a j<2*q.a w := by
    have rewrite : 3*2^(k-j)*q.a j = F*(6*q.a j) := by
      rw [show k-j=(k-(j+1))+1 by omega,pow_succ]; dsimp [F]; ring
    rw [rewrite,total,value] at fast
    have transfer : F*(6*q.a j)<F*(4*(q.a j+q.a w)) := by simpa only [F,Nat.mul_left_comm] using fast
    have e := Nat.lt_of_mul_lt_mul_left transfer
    omega
  exact ⟨k,j,w,ki,gap,wj,mk,sk,mi,si,hop,rfl,value,ratio,total,
    fun d jd dk => endpoint_doubles d (by omega) (dbl d jd dk)⟩

theorem beyond_saved {L h i k j : Nat} {q : Program L h} (m : Ranked q i)
    (ki : i=k+1) (jk : j<k) (receiver : big q.p k=k) (saved : side q.p k=j)
    (cutMajor : big q.p i=k) (cutMinor : side q.p i=k)
    (doubles : ∀ s, j<s → s<k → ∀ b, (q.p s b).val=s)
    (s : Nat) (js : j<s) (sL : s<L) (b : Bool) : j≤(q.p s b).val := by
  by_cases low : s<k
  · rw [doubles s js low b]; omega
  by_cases atK : s=k
  · subst s; cases b <;> dsimp [side,big] at saved receiver <;> omega
  by_cases atI : s=i
  · subst s; cases b <;> dsimp [side,big] at cutMinor cutMajor <;> omega
  obtain ⟨t,u,c⟩ := cut_of_access m.toAccess
  exact (show j≤i by omega).trans (later m c s (by omega) sL b)

/-- In the open strip (w,v), liveness forces a chronological spine. A gate
has at most one parent above w because v<2w. Each vertex strictly between
w and v must therefore be that parent of its immediate successor. -/
theorem spine {L h i j w : Nat} {q : Program L h} (m : Ranked q i)
    (_wj : w≤j) (jL : j<L) (size : q.a j<2*q.a w)
    (maj : big q.p j=j) (min : side q.p j=w)
    (closed : ∀ s, j<s → s<L → ∀ b, j≤(q.p s b).val) :
    ∀ r, w<r → r<j → big q.p r=r ∧ side q.p r≤w := by
  have go : ∀ n r, j-r=n → w<r → r<j → big q.p r=r ∧ side q.p r≤w := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro r dist wr rj
      obtain ⟨s,sL,b,ex⟩ := has_read q.a q.p q.start q.gate m.1.shorter q.bad r (by omega) (by omega)
      have readBound := (q.p s b).isLt
      have rs : r≤s := by omega
      have sj : s<j := by
        by_contra! le
        by_cases eq : s=j
        · subst s; cases b <;> dsimp [side,big] at maj min <;> omega
        · have := closed s (by omega) sL b; omega
      have sr : s=r := by
        by_contra ne
        have ⟨top,small⟩ := ih (j-s) (by omega) s rfl (by omega) sj
        cases b <;> dsimp [side,big] at top small <;> omega
      subst s
      have bigg : big q.p r=r := by
        have v := (bounds q.p r).2
        cases b <;> dsimp [big] at * <;> omega
      refine ⟨bigg,?_⟩
      by_contra! large
      have z := q.gate r sL
      rw [←split_pair,bigg] at z
      have zz := q.increasing.monotone (Nat.succ_le_of_lt rj)
      change q.a (r+1)≤q.a j at zz
      have l := q.increasing wr
      have rr := q.increasing large
      omega
  exact fun r => go (j-r) r rfl

private def terms (a : Nat→Nat) (p : Parents) (first : Nat) : Nat→List Nat
 | 0 => []
 | n+1 => a (side p (first+n))::terms a p first n

private theorem term_info (a : Nat→Nat) (p : Parents) (first n : Nat) :
    (terms a p first n).length=n ∧
    ∀ x, x∈terms a p first n ↔ ∃ s, first≤s ∧ s<first+n ∧ a (side p s)=x := by
  induction n with
  | zero => simp [terms]; omega
  | succ n ih =>
    refine ⟨by simp [terms,ih.1],?_⟩
    intro x
    rw [terms,List.mem_cons,ih.2]
    constructor
    · rintro (rfl|⟨s,lo,hi,rfl⟩)
      · exact ⟨_,by omega,by omega,rfl⟩
      · exact ⟨s,lo,by omega,rfl⟩
    · rintro ⟨s,lo,hi,rfl⟩
      by_cases e : s=first+n
      · left; rw [e]
      · right; exact ⟨s,lo,by omega,rfl⟩

private theorem term_value {L h : Nat} (q : Program L h) (first n : Nat) (bound : first+n≤L)
    (spine : ∀ s, first≤s → s<first+n → big q.p s=s) :
    q.a (first+n)=q.a first+(terms q.a q.p first n).sum := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    have atGate := spine (first+n) (by omega) (by omega)
    have prev := ih (by omega) (fun s lo hi => spine s lo (by omega))
    rw [show first+(n+1)=(first+n)+1 by omega,q.gate _ (by omega),←split_pair,atGate,prev,terms,List.sum_cons]
    omega

private theorem take_one {x : Nat} {xs : List Nat} (hx : x∈xs) :
    ∃ ys : List Nat, ys⊆xs ∧ ys.length+1=xs.length ∧ xs.sum=x+ys.sum := by
  induction xs with
  | nil => simp at hx
  | cons v vs ih =>
    rcases List.mem_cons.mp hx with rfl|tail
    · exact ⟨vs,List.subset_cons_self _ _,by simp,by simp⟩
    · obtain ⟨ys,sub,len,sum⟩ := ih tail
      exact ⟨v::ys,List.cons_subset_cons _ sub,by simp [len],by simp [sum, Nat.add_left_comm]⟩

private theorem restart {L h i j : Nat} {q : Program L h} (m : Ranked q i)
    (end_ : j+1≤L) (closed : ∀ s, j<s → s<L → ∀ b, j≤(q.p s b).val)
    {h' : Nat} {old : List Nat} (prefixBuild : KS.PhysicalBypass.Built h' (q.a (j+1)) old)
    (rank : h'<KS.PhysicalBypass.holes q.p (j+1)) (len : old.length≤j+1)
    (saved : q.a j∈q.a (j+1)::old) : False := by
  let good (s : Nat) := ∃ h old, KS.PhysicalBypass.Built h (q.a s) old ∧
    h<KS.PhysicalBypass.holes q.p s ∧ old.length≤s ∧ ∀ v, j≤v → v≤s → q.a v∈q.a s::old
  have walk : ∀ s, j+1≤s → s≤L → good s := by
    intro s
    induction s with
    | zero => omega
    | succ s ih =>
      intro low hi
      by_cases atJ : s=j
      · subst s; refine ⟨h',old,prefixBuild,rank,len,?_⟩
        intro v lo hi; rcases (show v=j ∨ v=j+1 by omega) with rfl|rfl
        · exact saved
        · exact List.Mem.head _
      obtain ⟨z,prev,hist,budget,lens,keep⟩ := ih (by omega) (by omega)
      have parent (b) := keep _ (closed s (by omega) (by omega) b) (Nat.le_of_lt_succ (q.p s b).isLt)
      have eq := q.gate s (by omega)
      have step := KS.PhysicalBypass.Built.add hist (parent false) (parent true)
        (eq ▸ q.increasing (Nat.lt_succ_self s))
      rw [←eq] at step
      refine ⟨_,_,step,?_,by simp; omega,?_⟩
      · simp only [KS.PhysicalBypass.holes,q.increasing.injective.eq_iff]; split <;> omega
      · intro v lo hi; by_cases now : v=s+1
        · rw [now]; exact List.Mem.head _
        · exact List.mem_cons_of_mem _ (keep _ lo (by omega))
  obtain ⟨h',prev,built,rank,len,_⟩ := walk L end_ le_rfl
  obtain ⟨a,p,one,strict,fin,gates,num,_⟩ := built.realize
  by_cases eq : prev.length=L
  · rw [eq] at fin gates num
    exact m.fewer _ (q.count ▸ rank) ⟨⟨a,p,one,strict,gates,num,fin ▸ q.bad⟩⟩
  · have good := m.1.shorter _ _ a (by omega) (labelled_site a p _ one gates)
    rw [fin] at good
    exact Nat.not_lt_of_ge (good.trans len) q.bad

/-- A hole at the very first gate after w can also be removed. If a
spine side operand is drawn from its bypass, retain the prefix through
the largest such operand, reach v with the hole's two operands and the
other additions, and expand w from that prefix in the gate for U. -/
theorem before_optional {L h i j w : Nat} {q : Program L h} (m : Ranked q i)
    (wj : w<j) (jL : j<L) (size : q.a j<2*q.a w)
    (maj : big q.p j=j) (min : side q.p j=w)
    (closed : ∀ s, j<s → s<L → ∀ b, j≤(q.p s b).val) : big q.p w=w := by
  classical
  by_contra ne
  let M := big q.p w
  let v := side q.p w
  have gap : M<w := lt_of_le_of_ne (bounds _ _).2 ne
  have vM : v≤M := (bounds _ _).1
  have hole : ¬((q.p w false).val=w ∨ (q.p w true).val=w) := by
    dsimp [M,big] at gap; omega
  have spine_ := spine m wj.le jL size maj min closed
  let edges := Finset.Ioo w j
  by_cases active : ∃ r∈edges, M<side q.p r
  · obtain ⟨r,hr,used⟩ := active
    obtain ⟨s,hs,largest⟩ := Finset.exists_max_image edges (side q.p) ⟨r,hr⟩
    let x := side q.p s
    have Mx : M<x := used.trans_le (largest r hr)
    have swj := Finset.mem_Ioo.mp hs
    have xw : x≤w := (spine_ s swj.1 swj.2).2
    let n := j-(w+1)
    let xs := terms q.a q.p (w+1) n
    have last : w+1+n=j := by dsimp [n]; omega
    have info := term_info q.a q.p (w+1) n
    change xs.length=n ∧ _ at info
    have value := term_value q (w+1) n (by omega) (fun z lo hi => (spine_ z (by omega) (by omega)).1)
    rw [last] at value
    change q.a j=q.a (w+1)+xs.sum at value
    have xmem : q.a x∈xs := (info.2 _).mpr ⟨s,by omega,by omega,rfl⟩
    obtain ⟨ys,sub,lenY,sumY⟩ := take_one xmem
    have gate := q.gate w (by omega)
    rw [←split_pair] at gate
    change q.a (w+1)=q.a M+q.a v at gate
    have small : q.a w<2*q.a x := by
      have inc := q.increasing (Nat.lt_succ_self w)
      change q.a w<q.a (w+1) at inc
      have mx := q.increasing Mx
      have v' := q.increasing.monotone vM
      omega
    obtain ⟨h',old,hist,budget,lenO,known⟩ := KS.PhysicalBypass.prefix_built q.a q.p L
      q.start q.increasing q.gate x (by omega)
    let addends := q.a M::q.a v::ys
    have safe : ∀ y∈addends, y∈q.a x::old := by
      intro y hy
      simp only [addends,List.mem_cons] at hy
      rcases hy with rfl|rfl|hy
      · exact known _ Mx.le
      · exact known _ (vM.trans Mx.le)
      · obtain ⟨a,wa,aj,rfl⟩ := (info.2 _).mp (sub hy)
        exact known _ (largest a (Finset.mem_Ioo.mpr ⟨by omega,by omega⟩))
    obtain ⟨first,built,len1,keep1⟩ := KS.PhysicalBypass.append_values hist addends safe
    have main : q.a x+addends.sum=q.a j := by
      simp only [addends,List.sum_cons]; rw [sumY] at value; omega
    rw [main] at built keep1
    obtain ⟨pieces,_,seen,lp,weq⟩ := KS.PhysicalBypass.expand_bypass q.a q.p x w q.increasing small
      (fun d lt => q.gate d (by omega))
    have safeP (u) (hu : u∈pieces) : u∈q.a j::first := by
      obtain ⟨z,lt,rfl⟩ := seen u hu
      exact keep1 _ (known _ lt)
    obtain ⟨more,built2,len2,keep2⟩ := KS.PhysicalBypass.append_values built pieces safeP
    have back : q.a j+pieces.sum=q.a (j+1) := by rw [weq,q.gate j jL,←split_pair,maj,min]
    rw [back] at built2 keep2
    apply restart m jL closed built2 _ _ (keep2 _ (List.Mem.head _))
    · have le := KS.PhysicalBypass.holes_mono q.p xw
      have laterH := KS.PhysicalBypass.holes_mono q.p (show w+1≤j+1 by omega)
      rw [show KS.PhysicalBypass.holes q.p (w+1)=KS.PhysicalBypass.holes q.p w+1 by
        simp [KS.PhysicalBypass.holes,hole]] at laterH
      omega
    · have lx := info.1
      dsimp [addends] at len1
      dsimp [n] at lx; omega
  · apply no_unique m gap wj jL maj (by rw [min]; exact gap) min.le
    intro s ws sL sj b
    by_cases lo : s<j
    · have no : side q.p s≤M := by
        by_contra! extra
        exact active ⟨s,Finset.mem_Ioo.mpr ⟨ws,lo⟩,extra⟩
      have t := (spine_ s ws lo).1
      cases b <;> dsimp [side,big] at no t <;> omega
    · exact Or.inr (wj.trans_le (closed s (by omega) sL b))

/-- A full left inlet at one cut. The optional addition may coincide with
a doubling (w=j). Every gate starting at w through the gate for p+v uses its
immediate predecessor; any earlier hole is strictly below w. -/
structure LeftBlock (p : Parents) (a : Nat→Nat) (i k j w : Nat) : Prop where
  next : i=k+1
  distance : j+1<k
  older : w≤j
  savedParents : big p k=k ∧ side p k=j
  headParents : big p i=k ∧ side p i=k
  entryParents : big p j=j ∧ side p j=w
  entryValue : a (j+1)=a j+a w
  entrySize : a j<2*a w
  growth : a k=2^(k-(j+1))*a (j+1)
  doubling : ∀ d, j<d → d<k → ∀ b, (p d b).val=d
  chronology : ∀ d, w≤d → d≤k → big p d=d
  spineSides : ∀ d, w<d → d<j → side p d≤w
  afterEntry : ∀ d, j<d → d<i+1 → ∀ b, j≤(p d b).val

theorem block_of_access {L h i : Nat} {q : Program L h} (m : Ranked q i) :
    ∃ k j w, LeftBlock q.p q.a i k j w := by
  obtain ⟨k,j,w,next,distance,older,mk,sk,mi,si,mj,sj,entry,size,power,doubling⟩ := inlet m
  have jl : j<L := by have := m.1.atGate; omega
  have closed := beyond_saved m next (by omega) mk sk mi si doubling
  have spine_ := spine m older jl size mj sj closed
  refine ⟨k,j,w,next,distance,older,⟨mk,sk⟩,⟨mi,si⟩,⟨mj,sj⟩,entry,size,power,doubling,?_,
    fun d wd dj => (spine_ d wd dj).2,fun d jd di => closed d jd (by have := m.1.atGate; omega)⟩
  intro d wd dk
  by_cases rest : d<j
  · by_cases first : d=w
    · subst d; exact before_optional m (by omega) jl size mj sj closed
    · exact (spine_ d (by omega) rest).1
  by_cases atJ : d=j
  · subst d; exact mj
  by_cases atK : d=k
  · subst d; exact mk
  · simp only [big,doubling d (by omega) (by omega),max_self]

theorem block {L h i : Nat} {q : Program L h} (m : Minimal (i:=i) q) :
    ∃ k j w, LeftBlock q.p q.a i k j w :=
  block_of_access ⟨Access.of_last m,m.1.fewer⟩

end KS.PhysicalIngress
