import PhysicalTopSplit
import PhysicalSurplus

/-!
# Reattaching an arbitrary labelled suffix

A prefix exchange only has to keep its last value and the earlier values
which the suffix actually reads. The two parent slots at each later gate
are transported separately. Both outputs of any later fork, nested
nonstar gates, and coincident parent slots are present at their translated
indices.
-/
namespace KS.PhysicalAttach
open KS.Crossings KS.PhysicalBypass KS.PhysicalObstruction

/-- A prefix read by a gate of the unmodified suffix. -/
def Read (p : Parents) (t L j : Nat) : Prop :=
  j≤t ∧ ∃ g, t≤g ∧ g<L ∧ ∃ b, (p g b).val=j

/-- The witness exposes the vertex map so that several later marked
outputs and their incoming slots can be used in a subsequent proof. -/
structure Splice (a u : Nat → Nat) (p q : Parents) (t k L : Nat) where
  val : Nat → Nat
  parents : Parents
  index : Nat → Nat
  inc : StrictMono val
  prefVal : ∀ j≤k, val j=u j
  prefParents : ∀ j<k, ∀ b, parents j b=q j b
  prefixRead : ∀ j, Read p t L j → index j≤k ∧ val (index j)=a j
  joins : index t=k
  suffixIndex : ∀ s, index (t+s)=k+s
  suffixVal : ∀ s, val (k+s)=a (t+s)
  suffixSlot : ∀ s, t+s<L → ∀ b, (parents (k+s) b).val=index (p (t+s) b)
  suffixStar : ∀ s, t+s<L → ∀ b, (parents (k+s) b).val=k+s ↔ (p (t+s) b).val=t+s
  gate : ∀ j<k+(L-t), val (j+1)=val (parents j false)+val (parents j true)
  count : ∀ s, t+s≤L → holes parents (k+s)+holes p t=holes q k+holes p (t+s)

/-- No assumptions about the number or positions of holes on either
side. Both programs use strictly increasing values; their cuts may be at
different indices. -/
theorem reattach (a u : Nat → Nat) (p q : Parents) {t k L : Nat}
    (whole : t≤L) (inc : StrictMono a) (newInc : StrictMono u)
    (eq : u k=a t) (oldGate : ∀ j<L, a (j+1)=a (p j false)+a (p j true))
    (newGate : ∀ j<k, u (j+1)=u (q j false)+u (q j true))
    (available : ∀ j, Read p t L j → ∃ x≤k, u x=a j) :
    Nonempty (Splice a u p q t k L) := by
  classical
  let v (j : Nat) := if j≤k then u j else a (t+(j-k))
  have pref (j : Nat) (h : j≤k) : v j=u j := if_pos h
  have suff (s : Nat) : v (k+s)=a (t+s) := by
    cases s with
    | zero => simpa using (pref k le_rfl).trans eq
    | succ s => simp [v]
  have newMono : StrictMono v := by
    apply strictMono_nat_of_lt_succ
    intro j
    by_cases pre : j<k
    · rw [pref _ pre.le,pref _ (by omega)]; exact newInc (Nat.lt_succ_self _)
    · obtain ⟨s,es⟩ : ∃ s, j=k+s := ⟨j-k,by omega⟩
      rw [es,suff,show k+s+1=k+(s+1) by omega,suff]; exact inc (by omega)
  let idx (j : Nat) := if t≤j then k+(j-t) else
    if h : Read p t L j then (available j h).choose else 0
  have after (s : Nat) : idx (t+s)=k+s := by simp [idx]
  have join : idx t=k := by simpa using after 0
  have covered (j : Nat) (h : Read p t L j) : idx j≤k ∧ v (idx j)=a j := by
    by_cases atJoin : j=t
    · subst j; exact ⟨join.le,by rw [join,pref k le_rfl,eq]⟩
    have no : ¬t≤j := by have := h.1; omega
    simp only [idx,if_neg no,dif_pos h]
    obtain ⟨bound,val⟩ := (available j h).choose_spec
    exact ⟨bound,(pref _ bound).trans val⟩
  have readSlot (s : Nat) (end_ : t+s<L) (b : Bool) : idx (p (t+s) b) ≤ k+s ∧
      v (idx (p (t+s) b))=a (p (t+s) b) := by
    let j := (p (t+s) b).val
    have ord : j≤t+s := Nat.le_of_lt_succ (p (t+s) b).isLt
    by_cases old : j≤t
    · obtain ⟨l,h⟩ := covered j ⟨old,t+s,by omega,end_,b,rfl⟩
      exact ⟨by change idx j ≤ k+s; omega,h⟩
    · let z := j-t
      have ej : j=t+z := by dsimp [z]; omega
      change idx j≤k+s ∧ v (idx j)=a j
      rw [ej,after,suff]; exact ⟨by omega,rfl⟩
  let P : Parents := fun j b => if before : j<k then q j b else
    if e : t+(j-k)<L then
      ⟨idx (p (t+(j-k)) b),by
        have h := (readSlot (j-k) e b).1
        omega⟩
    else 0
  have oldSlots (j : Nat) (h : j<k) (b : Bool) : P j b=q j b := by simp [P,h]
  have newSlots (s : Nat) (end_ : t+s<L) (b : Bool) :
      (P (k+s) b).val=idx (p (t+s) b) := by
    simp [P,end_]
    exact congrArg (fun j => idx (p (t+j) b)) (show k+s-k=s by omega)
  have sameStar (s : Nat) (end_ : t+s<L) (b : Bool) :
      (P (k+s) b).val=k+s ↔ (p (t+s) b).val=t+s := by
    rw [newSlots s end_ b]
    have e := (readSlot s end_ b).2
    constructor
    · intro hi
      rw [hi,suff] at e
      exact inc.injective e.symm
    · intro hi
      rw [hi,after]
  have gate (j : Nat) (end_ : j<k+(L-t)) : v (j+1)=v (P j false)+v (P j true) := by
    by_cases pre : j<k
    · rw [oldSlots _ pre,oldSlots _ pre,pref _ (by omega),
        pref _ (by have := (q j false).isLt; omega),pref _ (by have := (q j true).isLt; omega),newGate j pre]
    · let s := j-k
      have ej : j=k+s := by dsimp [s]; omega
      have st : t+s<L := by dsimp [s]; omega
      rw [ej,newSlots s st false,newSlots s st true,(readSlot s st false).2,(readSlot s st true).2,
        show k+s+1=k+(s+1) by omega,suff]
      exact oldGate _ st
  have countPref (j : Nat) (hj : j≤k) : holes P j=holes q j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [holes,holes,oldSlots j (by omega),oldSlots j (by omega),ih (by omega)]
  have count (s : Nat) (end_ : t+s≤L) : holes P (k+s)+holes p t=holes q k+holes p (t+s) := by
    induction s with
    | zero => simp [countPref]
    | succ s ih =>
      change holes P ((k+s)+1)+holes p t=holes q k+holes p ((t+s)+1)
      simp only [holes,sameStar s (by omega) false,sameStar s (by omega) true]
      have h := ih (by omega)
      split <;> omega
  exact ⟨⟨v,P,idx,newMono,pref,oldSlots,covered,join,after,suff,newSlots,sameStar,gate,count⟩⟩


/-- The unique use can be at the boundary itself. Everything strictly
after that gate, including nonstar joins, is copied with its labelled
inputs. No chronological condition is imposed to the right. -/
theorem top_under_suffix (a : Nat → Nat) (p : Parents) {d t L : Nat}
    (start : a 0=1) (inc : StrictMono a)
    (gate : ∀ j<L, a (j+1)=a (p j false)+a (p j true))
    (hole : Hole p (d+1)) (time : d+1<t) (finish : t<L)
    (chron : ∀ j, d+1<j → j≤t → (p j false).val=j ∨ (p j true).val=j)
    (used : ∃ b, (p t b).val=d+1)
    (only : ∀ j b, d+1<j → j<L → (p j b).val=d+1 → j=t) :
    ∃ u q, u 0=1 ∧ (∀ j, d<j → j≤t → (q j false).val=j) ∧
      ∃ S : Splice a u p q (t+1) (t+1) L, holes S.parents L≤holes p L := by
  obtain ⟨u,q,one,up,eq,nGate,fewer,star,kept⟩ := KS.PhysicalTopSplit.split_with_map a p
    start inc (L:=t+1) (fun j jl => gate j (by omega)) hole time (by omega)
    (fun j dj jt => chron j dj (by omega)) used (fun j b dj jt => only j b dj (by omega))
  have avail (j : Nat) (hj : Read p (t+1) L j) : ∃ k≤t+1, u k=a j := by
    apply kept j hj.1
    obtain ⟨v,tv,vl,b,read⟩ := hj.2
    intro eq
    have := only v b (by omega) vl (read.trans eq)
    omega
  obtain ⟨S⟩ := reattach a u p q finish inc up eq gate nGate avail
  have budget := S.count (L-(t+1)) (by omega)
  rw [show t+1+(L-(t+1))=L by omega] at budget
  simp only [Nat.succ_eq_add_one] at budget fewer
  exact ⟨u,q,one,fun j dj jt => star j dj (by omega),S,by omega⟩

private theorem absent {f : Nat → Bool} {L : Nat} (h : KS.PhysicalCrossingBounds.tally f L=0) :
    ∀ j<L, f j=false := by
  induction L with
  | zero => omega
  | succ i ih =>
    intro j hj
    simp only [KS.PhysicalCrossingBounds.tally] at h
    by_cases e : j=i
    · subst j; cases z : f i <;> simp_all
    · exact ih (by omega) j (by omega)

private theorem tally_zero {f : Nat → Bool} (k : Nat) (h : ∀ j<k, f j=false) :
    KS.PhysicalCrossingBounds.tally f k=0 := by
  induction k with
  | zero => rfl
  | succ j ih =>
    simp [KS.PhysicalCrossingBounds.tally,h j (by omega),ih (fun n hn => h n (by omega))]

/-- Descendants of a tag-zero vertex on the new side cannot merge with
positive tagged paths at a no-missed cut: such a first merge would be
an internal gate with a zero tagged parent. -/
private theorem disjoint_seed (p : Parents) {r s u L : Nat} (rs : r≤s) (su : s<u) (_sp : 0<s)
    (uz : paths p s u=0) (all : ∀ j<L, KS.PhysicalCrossingBounds.inner p r j=true →
      KS.PhysicalCrossingBounds.active p s j=true) :
    ∀ j≤L, 0<paths p u j → paths p s j=0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro jb reach
    by_cases e : j=u
    · simpa only [e] using uz
    by_cases before : j<u
    · have := paths_before p u j before; omega
    cases j with
    | zero => omega
    | succ j =>
      have u_ne : u≠j+1 := by omega
      have s_ne : s≠j+1 := by omega
      rw [paths,if_neg u_ne] at reach
      rw [paths,if_neg s_ne]
      have branch (b : Bool) (bpos : 0<paths p u (p j b)) : paths p s (p j (!b))=0 := by
        have z := ih _ (p j b).isLt ((p j b).isLt.le.trans jb) bpos
        by_contra! hp
        have pastU : u≤(p j b).val := by
          by_contra! low; have := paths_before p u (p j b).val low; omega
        have pastS : s≤(p j (!b)).val := by
          by_contra! low; have := paths_before p s (p j (!b)).val low; omega
        have inner : KS.PhysicalCrossingBounds.inner p r j=true := by
          apply decide_eq_true
          cases b <;> simp_all <;> omega
        have act := all j (by omega) inner
        simp only [KS.PhysicalCrossingBounds.active,decide_eq_true_eq] at act
        cases b <;> omega
      by_cases hp : 0<paths p u (p j false)
      · have z := ih _ (p j false).isLt ((p j false).isLt.le.trans jb) hp
        have w := branch false hp
        change paths p s (p j true)=0 at w
        omega
      · have tp : 0<paths p u (p j true) := by omega
        have z := ih _ (p j true).isLt ((p j true).isLt.le.trans jb) tp
        have w := branch true tp
        change paths p s (p j false)=0 at w
        omega

/-- The tagged support forces every prefix operand read after the special
use to be retained. Liveness is required of the later outputs; their
parent patterns are arbitrary. -/
theorem full_protects_reads (p : Parents) {i t L : Nat} {b : Bool} (later : i<t) (time : t<L)
    (full : KS.PhysicalSix.Full p i L (t,b))
    (live : ∀ j, t<j → j≤L → 0<paths p j L) :
    ∀ x, Read p (t+1) L x → x≤i ∨ t<x := by
  have none := absent full.2
  have act (j : Nat) (end_ : j<L) (ins : KS.PhysicalCrossingBounds.inner p (i+1) j=true) :
      KS.PhysicalCrossingBounds.active p (t+1) j=true := by
    have e := none j end_
    simpa only [KS.PhysicalCrossingBounds.missed,ins,Bool.true_and,Bool.not_eq_false'] using e
  have positive (j : Nat) (tj : t<j) (end_ : j≤L) : 0<paths p (t+1) j := by
    by_contra! z
    by_cases eq : t+1=j
    · subst j; simp [paths] at z
    · have disj := disjoint_seed p (r:=i+1) (s:=t+1) (u:=j) (by omega) (by omega) (by omega)
          (by omega) act L le_rfl (live _ tj end_)
      have := live (t+1) (by omega) time
      omega
  intro x h
  obtain ⟨j,tj,jl,d,read⟩ := h.2
  by_contra! fail
  have zp : paths p (t+1) (p j d)=0 := paths_before _ _ _ (by rw [read]; omega)
  have jp := positive (j+1) (by omega) jl
  rw [paths,if_neg (show t+1≠j+1 by omega)] at jp
  have other : 0<paths p (t+1) (p j (!d)) := by cases d <;> simp_all
  have after : t+1≤(p j (!d)).val := by
    by_contra! lo; have := paths_before p (t+1) (p j (!d)).val lo; omega
  have ins : KS.PhysicalCrossingBounds.inner p (i+1) j=true := by
    apply decide_eq_true; cases d <;> simp_all <;> omega
  have good := act j jl ins
  simp only [KS.PhysicalCrossingBounds.active,decide_eq_true_eq] at good
  cases d <;> omega

/-- The zero-missed surplus exchange under an arbitrary live suffix. It
keeps the original endpoint at the same length and removes a hole. Both
slots, exact vertex positions and the hole count of every protected
suffix prefix are exposed through the returned splice. -/
theorem surplus_under_suffix (a : Nat → Nat) (p : Parents) {L i t : Nat} (b : Bool)
    (start : a 0=1) (inc : StrictMono a)
    (gates : ∀ j<L, a (j+1)=a (p j false)+a (p j true))
    (skip : (p i false).val<i ∧ (p i true).val<i) (later : i<t) (time : t<L)
    (chron : ∀ j, i<j → j≤t → (p j false).val=j ∨ (p j true).val=j)
    (full : KS.PhysicalSix.Full p i L (t,b))
    (live : ∀ j, t<j → j≤L → 0<paths p j L) :
    ∃ u q, u 0=1 ∧
      ∃ S : Splice a u p q (t+1) (t+1) L, holes S.parents L<holes p L := by
  have none := absent full.2
  have localFull : KS.PhysicalSix.Full p i (t+1) (t,b) :=
    ⟨full.1,tally_zero _ (fun j hj => none j (by omega))⟩
  obtain ⟨h,old,tree,less,sz,known⟩ := KS.PhysicalSurplus.surplus_keeps a p b start inc
    (L:=t+1) (fun j jl => gates j (by omega)) skip later (by omega) (fun j ij jt => chron j ij (by omega))
    localFull
  obtain ⟨u,q,one,up,en,eq,holesEq,memory⟩ := tree.realize
  rw [sz] at en eq holesEq memory
  have avail (j : Nat) (hj : Read p (t+1) L j) : ∃ z≤t+1, u z=a j :=
    memory _ (known j hj.1 (full_protects_reads p later time full live j hj))
  obtain ⟨S⟩ := reattach a u p q time inc up en gates eq avail
  have budget := S.count (L-(t+1)) (by omega)
  rw [show t+1+(L-(t+1))=L by omega] at budget
  simp only [Nat.succ_eq_add_one] at budget less holesEq
  exact ⟨u,q,one,S,by omega⟩


/-- At any skipped gate of a least-length, least-hole witness, seven
crossings are excluded by the scalar cut. At six, every full link would
admit the surplus exchange if the segment through its use is chronological.
The remainder of the chain can contain arbitrary holes. -/
theorem accessible_at_most_five {L h i : Nat} (w : Program L h) (shorter : KS.PhysicalCrossingBounds.Shorter L)
    (fewer : ∀ k<h, ¬Nonempty (Program L k))
    (cut : i<L) (skip : Hole w.p i)
    (route : KS.PhysicalCrossingBounds.OneInlet w.p (i+1) L)
    (through : ∀ g b, i<g → g<L → (w.p g b).val=i → ∀ j, i<j → j≤g →
      (w.p j false).val=j ∨ (w.p j true).val=j) :
    (KS.PhysicalCrossingBounds.cutSet w.p (i+1) L).card≤5 := by
  by_contra! big
  have site := labelled_site w.a w.p L w.start w.gate
  have mono : ∀ j k, j≤k → k≤L → w.a j≤w.a k := fun _ _ hj _ => w.increasing.monotone hj
  have live := all_live w.a w.p w.start w.gate shorter w.bad
  by_cases high : 7≤(KS.PhysicalCrossingBounds.cutSet w.p (i+1) L).card
  · exact (Nat.not_lt_of_ge (KS.PhysicalCrossingBounds.seven_crossings w.a w.p site shorter mono
        w.gate (Nat.zero_lt_succ i) cut high route)) w.bad
  have six : (KS.PhysicalCrossingBounds.cutSet w.p (i+1) L).card=6 := by omega
  rcases KS.PhysicalSix.six_or_full w.a w.p site shorter mono w.gate cut skip
    (live _ (Nat.zero_lt_succ _) cut) route six with solved|ex
  · exact (Nat.not_lt_of_ge solved) w.bad
  obtain ⟨⟨t,b⟩,ht,time,full⟩ := ex
  have tl := (frontier_crosses w.p (i+1) L (List.mem_toFinset.mp ht)).2
  change t+1≤L at tl
  have read : (w.p t b).val=i := full.1
  obtain ⟨u,q,one,S,less⟩ := surplus_under_suffix w.a w.p b w.start w.increasing w.gate skip
    time tl (through t b time tl read) full (fun j tj jl => live j (by omega) jl)
  have end_ := S.suffixVal (L-(t+1))
  have size : t+1+(L-(t+1))=L := by omega
  rw [size] at end_
  have gate := S.gate
  rw [size] at gate
  have start : S.val 0=1 := (S.prefVal 0 (by omega)).trans one
  have bad : L<score (S.val L) := by rw [end_]; exact w.bad
  exact fewer _ (less.trans_le w.count.le) ⟨⟨S.val,S.parents,start,S.inc,gate,rfl,bad⟩⟩

/-- A convenient sufficient hypothesis for the preceding theorem: all
gates that may read the old side precede a boundary and are chronological.
Later blocks are confined to the new side. -/
theorem sealed_at_most_five {L h i u : Nat} (w : Program L h) (shorter : KS.PhysicalCrossingBounds.Shorter L)
    (fewer : ∀ k<h, ¬Nonempty (Program L k)) (cut : i<L) (skip : Hole w.p i)
    (chron : ∀ j, i<j → j≤u → j<L →
      (w.p j false).val=j ∨ (w.p j true).val=j)
    (sealed : ∀ j, i<j → u<j → j<L → ∀ b, i<(w.p j b).val) :
    (KS.PhysicalCrossingBounds.cutSet w.p (i+1) L).card≤5 := by
  apply accessible_at_most_five w shorter fewer cut skip
  · intro j ij jl
    by_cases old : j≤u
    · rcases chron j ij old jl with a|a
      · exact Or.inl (by rw [a]; exact ij)
      · exact Or.inr (by rw [a]; exact ij)
    · exact Or.inl (sealed j ij (by omega) jl false)
  · intro g b ig gl read j ij jg
    have ug : g≤u := by
      by_contra! e
      have := sealed g ig e gl b; omega
    exact chron j ij (by omega) (by omega)

end KS.PhysicalAttach
