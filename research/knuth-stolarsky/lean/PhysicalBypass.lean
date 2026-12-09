import Crossings

/-! Moving a bypassed block to its single later use. Both a repeated read
and a genuine nonstar step are recorded at their actual labelled gates. -/
namespace KS.PhysicalBypass
open KS.Crossings

/-- A chronological label at index i+1 receives no hole charge. -/
def holes (p : Parents) : Nat → Nat
  | 0 => 0
  | i+1 => holes p i + if (p i false).val=i ∨ (p i true).val=i then 0 else 1

private theorem holes_mono (p : Parents) : Monotone (holes p) :=
  monotone_nat_of_le_succ (fun i => by simp only [holes]; omega)

/-- A construction history, with the current entry stored separately.
The third argument contains all earlier entries in reverse order. -/
inductive Built : Nat → Nat → List Nat → Prop
  | start : Built 0 1 []
  | add {h top old x y} (history : Built h top old)
      (hx : x∈top::old) (hy : y∈top::old) (increases : top<x+y) :
      Built (h + if x=top ∨ y=top then 0 else 1) (x+y) (top::old)

private theorem history_pos {h top old} (t : Built h top old) :
    ∀ x∈top::old, 0<x := by
  induction t with
  | start => simp
  | add t hx hy inc ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl|orig
    · have := ih _ hx; omega
    · exact ih a orig

theorem append_values {h top old} (t : Built h top old) (pieces : List Nat)
    (known : ∀ x∈pieces, x∈top::old) :
    ∃ more, Built h (top+pieces.sum) more ∧ more.length = old.length+pieces.length ∧
      ∀ x∈top::old, x∈(top+pieces.sum)::more := by
  induction pieces generalizing top old with
  | nil => exact ⟨old,by simpa using t,by simp,fun _ hx => by simpa using hx⟩
  | cons x xs ih =>
    have mem := known x (by simp)
    have xPos := history_pos t x mem
    have grow := Built.add t (List.Mem.head _) mem (show top<top+x by omega)
    simp only [true_or,if_true,Nat.add_zero] at grow
    have retain (s) (hs : s∈top::old) : s∈(top+x)::top::old := List.mem_cons_of_mem _ hs
    obtain ⟨more,tree,len,kept⟩ := ih grow (fun y hy => retain y (known y (by simp [hy])))
    refine ⟨more,by simpa only [List.sum_cons,←Nat.add_assoc] using tree,?_,?_⟩
    · simp at len ⊢; omega
    · intro y hy
      simpa only [List.sum_cons,←Nat.add_assoc] using kept y (retain y hy)

/-- A bypass value strictly below twice the preceding retained value expands
into at most one more prefix read than the number of bypass gates used.
There is no assumption that a bypass gate used its chronological predecessor. -/
theorem expand_bypass (a : Nat → Nat) (p : Parents) (k j : Nat)
    (inc : StrictMono a) (below : a j < 2*a k)
    (gate : ∀ i<j, a (i+1)=a (p i false)+a (p i true)) :
    ∃ pieces : List Nat, pieces≠[] ∧ (∀ x∈pieces, ∃ t≤k, a t=x) ∧
      pieces.length ≤ (j-k)+1 ∧ pieces.sum=a j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases pref : j≤k
    · exact ⟨[a j],by simp,by simpa using ⟨j,pref,rfl⟩,by simp,by simp⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    let x := (p i false).val
    let y := (p i true).val
    have xt : x < i+1 := (p i false).isLt
    have yt : y < i+1 := (p i true).isLt
    have eq : a (i+1) = a x+a y := gate i (by omega)
    have one : x≤k ∨ y≤k := by
      by_contra! hh
      rw [eq] at below
      have hx := inc hh.1; have hy := inc hh.2; omega
    obtain ⟨earlier,later,he,hl,add⟩ : ∃ earlier later, earlier≤k ∧ later<i+1 ∧
        a (i+1)=a earlier + a later := by
      rcases one with hx|hy
      · exact ⟨x,y,hx,yt,eq⟩
      · exact ⟨y,x,hy,xt,eq.trans (Nat.add_comm ..)⟩
    obtain ⟨ps,_,entries,sz,weight⟩ := ih later hl (lt_trans (inc hl) below)
      (fun q hq => gate q (by omega))
    refine ⟨a earlier::ps,by simp,?_,?_,by simp [weight,add]⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|tail
      · exact ⟨earlier,he,rfl⟩
      · exact entries u tail
    · simp only [List.length_cons]; omega

theorem prefix_built (a : Nat → Nat) (p : Parents) (L : Nat) (start : a 0=1)
    (inc : StrictMono a) (gate : ∀ i<L, a (i+1)=a (p i false)+a (p i true)) (s : Nat) (hs : s≤L) :
    ∃ h old, Built h (a s) old ∧ h≤holes p s ∧ old.length=s ∧
      ∀ j≤s, a j∈a s::old := by
  induction s with
  | zero => exact ⟨0,[],by rw [start]; exact Built.start,by simp [holes],rfl,by simp⟩
  | succ i ih =>
    obtain ⟨h,old,hist,hole,len,known⟩ := ih (by omega)
    have eq := gate i (by omega)
    have hx := known _ (Nat.le_of_lt_succ (p i false).isLt)
    have hy := known _ (Nat.le_of_lt_succ (p i true).isLt)
    have hnew := Built.add hist hx hy (eq ▸ inc (Nat.lt_succ_self i))
    rw [←eq] at hnew
    refine ⟨_,_,hnew,?_,by simp [len],?_⟩
    · simpa only [holes,inc.injective.eq_iff] using Nat.add_le_add_right hole (if
          (p i false).val=i ∨ (p i true).val=i then 0 else 1)
    · intro j hj
      by_cases prev : j≤i
      · exact List.mem_cons_of_mem _ (known j prev)
      · have : j=i+1 := by omega
        simp [this]

private def Good (a : Nat → Nat) (p : Parents) (k r t i : Nat) : Prop :=
  ∃ h old, Built h (a i) old ∧ h+1 ≤ holes p i ∧
    old.length ≤ (if i≤t then i-(r-k) else i) ∧
    ∀ j≤i, j≤k ∨ r<j → a j∈a i::old

/-- Labelled exchange. Gate r+1 skips entries k+1,...,r and uses k as
its larger parent. One chronological gate t+1 reads the bypass. All other
gates after r+1 may be nonstar and may read any retained earlier entry.
The witness is a strictly increasing program of no greater length with
strictly fewer labelled holes, measured before choosing any new parents. -/
theorem single_exit (a : Nat → Nat) (p : Parents) {L k r t : Nat}
    (start : a 0=1) (inc : StrictMono a)
    (gate : ∀ i<L, a (i+1)=a (p i false)+a (p i true))
    (skip : k<r) (receive : r<t) (time : t<L)
    (major : (p r false).val=k) (minor : (p r true).val≤k)
    (star : (p t false).val=t) (read : k<(p t true).val) (block : (p t true).val≤r)
    (other : ∀ i, r<i → i<L → i≠t → ∀ b, (p i b).val≤k ∨ r<(p i b).val) :
    ∃ h old, Built h (a L) old ∧ h<holes p L ∧ old.length≤L := by
  let j := (p t true).val
  have cap : a j < 2*a k := by
    have s := gate r (by omega)
    rw [major] at s
    have l := inc.monotone minor
    have b := inc (show j<r+1 by dsimp [j]; omega)
    omega
  obtain ⟨pieces,_,seen,sz,val⟩ := expand_bypass a p k j inc cap (fun i hi => gate i (by dsimp [j] at hi; omega))
  have b0 : Good a p k r t (r+1) := by
    obtain ⟨h,old,hist,budget,len,known⟩ := prefix_built a p L start inc gate k (by omega)
    have eq := gate r (by omega)
    rw [major] at eq
    have b := Built.add hist (List.Mem.head _) (known _ minor) (eq ▸ inc (show k<r+1 by omega))
    simp only [true_or,if_true,Nat.add_zero] at b
    rw [←eq] at b
    refine ⟨_,_,b,?_,?_,?_⟩
    · have hx := holes_mono p skip.le
      have notStar : ¬((p r false).val=r ∨ (p r true).val=r) := by omega
      simp only [holes,if_neg notStar]; omega
    · simp only [if_pos (by omega : r+1≤t),List.length_cons,len]; omega
    · intro q hq old'
      rcases old' with hk|hr
      · exact List.mem_cons_of_mem _ (known _ hk)
      · have e : q=r+1 := by omega
        simp [e]
  have walk : ∀ i, r+1≤i → i≤L → Good a p k r t i := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro hi hiL
      by_cases first : i=r
      · simpa [first] using b0
      obtain ⟨h,old,hist,budget,len,known⟩ := ih (by omega) (by omega)
      have eq := gate i (by omega)
      by_cases atUse : i=t
      · subst i
        have ready (u) (hu : u∈pieces) : u∈a t::old := by
          obtain ⟨q,hq,rfl⟩ := seen u hu
          exact known q (by omega) (.inl hq)
        obtain ⟨more,b,hsize,keep⟩ := append_values hist pieces ready
        have same : a t+pieces.sum=a (t+1) := by rw [val,eq,star]
        rw [same] at b keep
        refine ⟨h,more,b,budget.trans (holes_mono p (Nat.le_succ _)),?_,?_⟩
        · simp only [if_pos le_rfl] at len
          simp only [if_neg (by omega : ¬t+1≤t)]
          dsimp [j] at sz
          omega
        · intro q hq in_
          by_cases earlier : q≤t
          · exact keep _ (known _ earlier in_)
          · have : q=t+1 := by omega
            simp [this]
      · have mem (b) := known _ (Nat.le_of_lt_succ (p i b).isLt) (other i (by omega) (by omega) atUse b)
        have fresh := Built.add hist (mem false) (mem true) (eq ▸ inc (Nat.lt_succ_self _))
        rw [←eq] at fresh
        refine ⟨_,_,fresh,?_,?_,?_⟩
        · simp only [holes,inc.injective.eq_iff]
          split <;> omega
        · simp only [List.length_cons]
          split at len <;> split <;> omega
        · intro q hq in_
          by_cases earlier : q≤i
          · exact List.mem_cons_of_mem _ (known _ earlier in_)
          · have : q=i+1 := by omega
            simp [this]
  obtain ⟨h,old,cert,budget,len,_⟩ := walk L (by omega) le_rfl
  exact ⟨h,old,cert,budget,by simpa only [if_neg (by omega : ¬L≤t)] using len⟩

private theorem holes_congr {p q : Parents} (n : Nat)
    (eq : ∀ i<n, ∀ b, (p i b).val=(q i b).val) : holes p n=holes q n := by
  induction n with
  | zero => rfl
  | succ i ih => rw [holes,holes,ih (fun j hj => eq j (by omega)),eq i (by omega),eq i (by omega)]

/-- Interpret the constructed history back in the same parent-labelled,
strictly increasing model as the input. The hole count is exact. -/
theorem Built.realize {h top old} (build : Built h top old) : ∃ (a : Nat→Nat) (p : Parents),
    a 0=1 ∧ StrictMono a ∧ a old.length=top ∧
    (∀ i<old.length, a (i+1)=a (p i false)+a (p i true)) ∧
    holes p old.length=h ∧ ∀ x∈top::old, ∃ i≤old.length, a i=x := by
  induction build with
  | start =>
    exact ⟨fun i => i+1,fun i _ => ⟨0,by omega⟩,rfl,by intro i j h; dsimp; omega,
      rfl,by simp,rfl,by simp⟩
  | @add h top old x y build hx hy grows ih =>
    obtain ⟨a,p,start,strict,last,gates,holesEq,known⟩ := ih
    let k := old.length
    obtain ⟨ix,ixk,ixv⟩ := known x hx
    obtain ⟨iy,iyk,iyv⟩ := known y hy
    let w := fun i => if i≤k then a i else x+y+(i-(k+1))
    let q : Parents := fun i b => if eq : i=k then
        ⟨if b then iy else ix,by cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> dsimp [k] at eq ⊢ <;> omega⟩
      else p i b
    have before (i) (hi : i≤k) : w i=a i := if_pos hi
    have next : w (k+1)=x+y := by simp [w]
    have prev (i) (hi : i<k) (b) : (q i b).val=(p i b).val := by simp [q,Nat.ne_of_lt hi]
    have newX : (q k false).val=ix := by simp [q]
    have newY : (q k true).val=iy := by simp [q]
    have st : StrictMono w := by
      apply strictMono_nat_of_lt_succ
      intro i
      by_cases less : i<k
      · rw [before i less.le,before _ (by omega)]
        exact strict (Nat.lt_succ_self _)
      · by_cases same : i=k
        · subst i; rw [before _ le_rfl,next]; exact last ▸ grows
        · simp only [w,if_neg (by omega : ¬i≤k),if_neg (by omega : ¬i+1≤k)]
          omega
    refine ⟨w,q,(before _ (by omega)).trans start,st,next,?_,?_,?_⟩
    · intro i hi
      change i<k+1 at hi
      by_cases less : i<k
      · rw [before _ (by omega),prev i less false,prev i less true,
            before _ ((Nat.le_of_lt_succ (p i false).isLt).trans less.le),
            before _ ((Nat.le_of_lt_succ (p i true).isLt).trans less.le),gates i less]
      · have eq : i=k := by omega
        subst i; rw [next,newX,newY,before _ ixk,before _ iyk,ixv,iyv]
    · have ex : ix=k ↔ x=top := by rw [←ixv,←last]; exact strict.injective.eq_iff.symm
      have ey : iy=k ↔ y=top := by rw [←iyv,←last]; exact strict.injective.eq_iff.symm
      change holes q (k+1) = _
      rw [holes,holes_congr k prev,holesEq,newX,newY]
      simp only [ex,ey]
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|mem
      · exact ⟨k+1,le_rfl,next⟩
      · obtain ⟨j,hj,eq⟩ := known z mem
        exact ⟨j,by simp; omega,(before j hj).trans eq⟩

/-- The rewritten chain has exactly the original endpoint, no additional
additions, and strictly fewer missing predecessors. -/
theorem single_exit_rewrite (a : Nat → Nat) (p : Parents) {L k r t : Nat}
    (start : a 0=1) (inc : StrictMono a)
    (gate : ∀ i<L, a (i+1)=a (p i false)+a (p i true))
    (skip : k<r) (receive : r<t) (time : t<L)
    (major : (p r false).val=k) (minor : (p r true).val≤k)
    (star : (p t false).val=t) (read : k<(p t true).val) (block : (p t true).val≤r)
    (other : ∀ i, r<i → i<L → i≠t → ∀ b, (p i b).val≤k ∨ r<(p i b).val) :
    ∃ (d : Nat) (x : Nat→Nat) (q : Parents), d≤L ∧ holes q d<holes p L ∧ x 0=1 ∧
      StrictMono x ∧ x d=a L ∧ ∀ i<d, x (i+1)=x (q i false)+x (q i true) := by
  obtain ⟨h,old,cert,fewer,size⟩ := single_exit a p start inc gate skip receive time major minor star read block other
  obtain ⟨x,q,base,sorted,en,gates,eq,_⟩ := cert.realize
  exact ⟨old.length,x,q,size,eq ▸ fewer,base,sorted,en,gates⟩

end KS.PhysicalBypass
