import PhysicalFiveSealed
import PhysicalMinimal
import PhysicalThree

/-! Minimize the high-to-low bit pattern of nonstar gates after
minimizing length and hole count. Removing a hole at any index improves
this order when all higher unchanged holes are protected. -/
namespace KS.PhysicalHoleProfile
open KS.Crossings KS.PhysicalObstruction KS.PhysicalCrossingBounds KS.PhysicalAttach
open KS.PhysicalFiveSealed KS.Endpoint KS.PhysicalBypass
noncomputable section
open Classical

def profile (p : Parents) : Nat → Nat
  | 0 => 0
  | j+1 => profile p j + if Hole p j then 2^j else 0

theorem profile_lt (p : Parents) (k : Nat) : profile p k < 2^k := by
  induction k with
  | zero => simp [profile]
  | succ k ih => rw [profile,pow_succ]; split <;> omega

theorem monotone_profile (p : Parents) : Monotone (profile p) := by
  apply monotone_nat_of_le_succ
  intro i; rw [profile]; omega

theorem no_holes_from {p : Parents} {i n : Nat} (lo : i≤n)
    (none : ∀ j, i≤j → j<n → ¬Hole p j) : profile p n=profile p i := by
  induction n with
  | zero => have := Nat.le_zero.mp lo; subst i; rfl
  | succ n ih =>
    by_cases eq : i=n+1
    · rw [eq]
    · rw [profile,if_neg (none n (by omega) (by omega)),Nat.add_zero]
      exact ih (by omega) (fun j ij jn => none j ij (by omega))

theorem suffix_order {p q : Parents} {i L} (cut : i≤L) (less : profile q i<profile p i)
    (same : ∀ j, i≤j → j<L → (Hole q j ↔ Hole p j)) : profile q L<profile p L := by
  induction L with
  | zero => have := Nat.le_zero.mp cut; subst i; exact less
  | succ L ih =>
    by_cases eq : i=L+1
    · rwa [eq] at less
    · have prev := ih (by omega) (fun j ij jl => same j ij (by omega))
      rw [profile,profile,same L (by omega) (by omega)]
      omega

structure Minimal {L h} (w : Program L h) : Prop where
  shorter : Shorter L
  fewer : ∀ k<h, ¬Nonempty (Program L k)
  least : ∀ c : Program L h, profile w.p L≤profile c.p L

theorem target_iff : Target ↔ ¬∃ (L h : Nat) (w : Program L h), Minimal w := by
  constructor
  · intro ks ⟨L,h,w,_⟩
    exact Nat.not_lt_of_ge (ks _ (by have := (entry_bounds (labelled_site w.a w.p L w.start w.gate) L le_rfl).1; omega)
      L w.a (labelled_site w.a w.p L w.start w.gate)) w.bad
  · intro none
    by_contra fail
    obtain ⟨L,h,shorter,fewer,⟨w⟩⟩ := least_program fail
    let attained (k : Nat) := ∃ v : Program L h, profile v.p L=k
    have ex : ∃ k, attained k := ⟨_,w,rfl⟩
    obtain ⟨v,eq⟩ := Nat.find_spec ex
    exact none ⟨L,h,v,shorter,fewer,fun d => eq ▸ Nat.find_min' ex ⟨d,rfl⟩⟩

theorem at_last {L h i} {q : Program L h} (m : Minimal q) (cut : i<L) (skip : Hole q.p i)
    (last : ∀ j, i<j → j<L → (q.p j false).val=j ∨ (q.p j true).val=j) :
    KS.PhysicalMinimal.Minimal (i:=i) q := by
  refine ⟨of_last q m.shorter m.fewer cut skip last,?_⟩
  intro c j jL _ end_
  by_contra! earlier
  have closed := no_holes_from (p:=c.p) (i:=j+1) (n:=L) jL (by
    intro k jk kL ⟨a,b⟩
    rcases end_ k jk kL with l|r <;> omega)
  have own : 2^i≤profile q.p (i+1) := by rw [profile,if_pos skip]; omega
  have bound := (profile_lt c.p (j+1)).trans_le (Nat.pow_le_pow_right (by decide : 0<2) earlier)
  have up : profile q.p (i+1) ≤ profile q.p L := monotone_profile q.p cut
  have := m.least c
  omega

/-- A one-use bypass at any accessible cut can be split, even if the
reattached right suffix contains other holes. Binary-profile minimality
rules this out without an assumption about the number of right blocks. -/
theorem twice {L h i u} {w : Program L h} (m : Minimal w) (cut : i<L) (skip : Hole w.p i)
    (chron : Chron w.p i u L) (sealed : Sealed w.p i u L) :
    ∃ t<L, ∃ v<L, i<t ∧ t<v ∧ ∃ b d : Bool, (w.p t b).val=i ∧ (w.p v d).val=i := by
  obtain ⟨t,tL,b,read⟩ := has_read w.a w.p w.start w.gate m.shorter w.bad i
    (Nat.zero_lt_of_lt skip.1) cut
  have later (j : Nat) (c : Bool) (eq : (w.p j c).val=i) : i<j := by
    have sz := (w.p j c).isLt
    have non : i≠j := by intro z; subst j; cases c <;> obtain ⟨a,b⟩ := skip <;> omega
    omega
  have it := later t b read
  have within : t≤u := by by_contra! tu; have := sealed t it tu tL b; omega
  by_cases other : ∃ v<L, v≠t ∧ ∃ d, (w.p v d).val=i
  · obtain ⟨v,vL,ne,d,eq⟩ := other
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact ⟨v,vL,t,tL,later _ _ eq,lt,d,b,eq,read⟩
    · exact ⟨t,tL,v,vL,it,gt,b,d,read,eq⟩
  · cases i with
    | zero => exact False.elim (Nat.not_lt_zero _ skip.1)
    | succ i =>
      have only (j : Nat) (c : Bool) (_ : i+1<j) (end_ : j<L) (eq : (w.p j c).val=i+1) : j=t := by
        by_contra ne; exact other ⟨j,end_,ne,c,eq⟩
      obtain ⟨v,p,one,star,S,le⟩ := top_under_suffix w.a w.p w.start w.increasing w.gate skip it tL
        (fun j ij jt => chron j ij (jt.trans within) (by omega)) ⟨b,read⟩ only
      have size : t+1+(L-(t+1))=L := by omega
      have fin := S.suffixVal (L-(t+1))
      have eq := S.gate
      rw [size] at fin eq
      let c : Program L (holes S.parents L) := ⟨S.val,S.parents,(S.prefVal 0 (by omega)).trans one,
        S.inc,eq,rfl,fin ▸ w.bad⟩
      have newEq : profile S.parents (t+1)=profile S.parents (i+1) := by
        apply no_holes_from (by omega)
        intro j ji jt ⟨f,_⟩
        have l := S.prefParents j jt false
        rw [l,star j ji (by omega)] at f
        omega
      have own : 2^(i+1)≤profile w.p (i+1+1) := by rw [profile,if_pos skip]; omega
      have orig := monotone_profile w.p (show i+1+1≤t+1 by omega)
      have lo := profile_lt S.parents (i+1)
      have decrease := suffix_order (p:=w.p) (q:=S.parents) (i:=t+1) (L:=L) tL (by omega) (by
        intro j tj jL
        have jt : t+1+(j-(t+1))=j := by omega
        have same (b : Bool) : (S.parents j b).val=j ↔ (w.p j b).val=j := by
          exact Eq.mp (congrArg (fun k => (S.parents k b).val=k ↔ (w.p k b).val=k) jt)
            (S.suffixStar (j-(t+1)) (by omega) b)
        have cutF := (w.p j false).isLt; have cutT := (w.p j true).isLt
        have newF := (S.parents j false).isLt; have newT := (S.parents j true).isLt
        have f := same false; have v := same true
        unfold Hole; omega)
      rw [w.count] at le
      rcases lt_or_eq_of_le le with low|same
      · exact False.elim (m.fewer _ low ⟨c⟩)
      · exact False.elim (Nat.not_le.mpr decrease (m.least
          ⟨S.val,S.parents,c.start,c.increasing,c.gate,same,c.bad⟩))

/-- Every chronologically accessible sealed hole, in one and the same
minimal witness, has exactly four crossing slots. Both later slots read
the immediately skipped value, at distinct gates. -/
theorem four {L h i u} {w : Program L h} (m : Minimal w) (cut : i<L) (skip : Hole w.p i)
    (chron : Chron w.p i u L) (sealed : Sealed w.p i u L) :
    (cutSet w.p (i+1) L).card=4 ∧
    ∃ t<L, ∃ v<L, i<t ∧ t<v ∧ ∃ b d : Bool, (w.p t b).val=i ∧ (w.p v d).val=i ∧
      cutSet w.p (i+1) L={(i,false),(i,true),(t,b),(v,d)} := by
  obtain ⟨t,tL,v,vL,it,tv,b,d,xt,xv⟩ := twice m cut skip chron sealed
  have live := all_live w.a w.p w.start w.gate m.shorter w.bad
  have member (g : Nat) (z : Bool) (ig : i≤g) (gl : g<L) (src : (w.p g z).val≤i) :
      (g,z)∈cutSet w.p (i+1) L :=
    KS.PhysicalThree.edge_mem _ ⟨by change (w.p g z).val<i+1; omega,by dsimp; omega⟩
      (live _ (by dsimp; omega) (by dsimp; omega))
  have x := member i false le_rfl cut skip.1.le
  have y := member i true le_rfl cut skip.2.le
  have z := member t b it.le tL xt.le
  have s := member v d (it.trans tv).le vL xv.le
  let S : Finset Edge := {(i,false),(i,true),(t,b),(v,d)}
  have card : S.card=4 := by simp [S,it.ne,tv.ne,(it.trans tv).ne]
  have subset : S⊆cutSet w.p (i+1) L := by
    intro e he
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl
    · exact x
    · exact y
    · exact z
    · exact s
  have lower := Finset.card_le_card subset
  have upper := sealed_at_most_five w m.shorter m.fewer cut skip chron sealed
  have four : (cutSet w.p (i+1) L).card=4 := by
    by_contra neq
    have five : (cutSet w.p (i+1) L).card=5 := by omega
    have contra := sealed_increasing_sources w m.shorter m.fewer cut skip chron sealed five z s it tv
    change (w.p t b).val<(w.p v d).val at contra
    omega
  exact ⟨four,t,tL,v,vL,it,tv,b,d,xt,xv,
    KS.PhysicalThree.four_cut_shape _ cut tL vL it (it.trans tv) tv.ne b d xt xv.le live four⟩

end
end KS.PhysicalHoleProfile
