import FactorMap
import Mathlib.Data.Finset.Max

/-! The optimizing deletion in the residual-zero reduction, on arbitrary
finite undirected graphs. An integer objective avoids truncated subtraction. -/
namespace KS.ZeroCore
open KS.FactorMap

variable {V : Type} [Fintype V] [DecidableEq V]

def score (N : V → Finset V) (S : Finset V) : Int :=
  ((isolated N S).card : Int) - 2 * S.card

structure Optimal (N : V → Finset V) (S : Finset V) : Prop where
  maximum : ∀ T, score N T ≤ score N S
  smallest : ∀ T, score N T = score N S → S.card ≤ T.card

theorem exists_optimal (N : V → Finset V) : ∃ S, Optimal N S := by
  classical
  obtain ⟨U,_,best⟩ := Finset.univ.exists_max_image (score N) Finset.univ_nonempty
  let winners := Finset.univ.filter (fun T => score N T = score N U)
  have uw : U ∈ winners := by simp [winners]
  obtain ⟨S,hs,small⟩ := winners.exists_min_image Finset.card ⟨U,uw⟩
  have hs' := (Finset.mem_filter.mp hs).2
  refine ⟨S,⟨fun T => ?_,fun T ht => ?_⟩⟩
  · rw [hs']
    exact best T (Finset.mem_univ _)
  · apply small T
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.trans hs'⟩

def residual (N : V → Finset V) (S : Finset V) : Finset V :=
  Finset.univ \ (S ∪ isolated N S)

def induced (N : V → Finset V) (R : Finset V) (v : R) : Finset R :=
  Finset.univ.filter (fun u => u.val ∈ N v)

private theorem in_residual {N : V → Finset V} {S : Finset V} {v : V} :
    v ∈ residual N S ↔ v ∉ S ∧ v ∉ isolated N S := by simp [residual]

theorem residual_criterion (N : V → Finset V)
    (symm : ∀ x y, y ∈ N x → x ∈ N y) {S : Finset V} (opt : Optimal N S)
    (B : Finset (residual N S)) :
    (isolated (induced N (residual N S)) B).card ≤ 2*B.card := by
  classical
  let R := residual N S
  let J := isolated (induced N R) B
  let emb : R ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let lift := fun (X : Finset R) => X.map emb
  have inLift {X : Finset R} {v : R} : v.val ∈ lift X ↔ v ∈ X := by
    change emb v ∈ X.map emb ↔ v ∈ X
    simp
  have range {X : Finset R} {x : V} (h : x ∈ lift X) : x ∈ R := by
    rcases Finset.mem_map.mp h with ⟨u,_,rfl⟩
    exact u.property
  have apart : Disjoint (isolated N S) (lift J) :=
    Finset.disjoint_left.mpr fun z hz hj => (in_residual.mp (range hj)).2 hz
  have bound : isolated N S ∪ lift J ⊆ isolated N (S ∪ lift B) := by
    intro z hz
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨_,hs,hn⟩ := Finset.mem_filter.mp hz
      refine ⟨?_,fun y hy => Finset.mem_union_left _ (hn hy)⟩
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact hs h
      · exact (in_residual.mp (range h)).2 hz
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨_,hb,hn⟩ := Finset.mem_filter.mp hu
      change (u.val ∉ S ∪ lift B) ∧ (N u.val ⊆ S ∪ lift B)
      have ur := in_residual.mp u.property
      refine ⟨fun h => (Finset.mem_union.mp h).elim ur.1 (fun x => hb (inLift.mp x)), ?_⟩
      intro y hy
      by_cases ys : y ∈ S
      · exact Finset.mem_union_left _ ys
      · have yz : y ∉ isolated N S := by
          intro bad
          exact ur.1 ((Finset.mem_filter.mp bad).2.2 (symm _ _ hy))
        let v : R := ⟨y,in_residual.mpr ⟨ys,yz⟩⟩
        have hh : v ∈ induced N R u := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩
        exact Finset.mem_union_right _ (inLift.mpr (hn hh))
  have h := Finset.card_le_card bound
  rw [Finset.card_union_of_disjoint apart] at h
  have cnt : ∀ X : Finset R, (lift X).card = X.card := fun X => Finset.card_map _ (s := X)
  rw [cnt J] at h
  have comparison := opt.maximum (S ∪ lift B)
  have add := Finset.card_union_le S (lift B)
  rw [cnt B] at add
  unfold score at comparison
  change J.card ≤ _
  omega

/-- Restoring any nonempty group T of deleted vertices must destroy at
least 2|T|+1 old isolated anchors. This is the reason for choosing the
smallest maximizing deletion. -/
theorem restore_touches (N : V → Finset V) (symm : ∀ x y, y ∈ N x → x ∈ N y)
    {S T : Finset V} (opt : Optimal N S) (inside : T ⊆ S) (nonempty : T.Nonempty) :
    2*T.card < ((isolated N S) ∩ T.biUnion N).card := by
  classical
  let Z := isolated N S
  let J := Z ∩ T.biUnion N
  have retained : Z \ J ⊆ isolated N (S \ T) := by
    intro z hz
    obtain ⟨hZ,hJ⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨_,outside,hn⟩ := Finset.mem_filter.mp hZ
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,fun h => outside (Finset.mem_sdiff.mp h).1,?_⟩
    intro v hv
    apply Finset.mem_sdiff.mpr
    refine ⟨hn hv,fun vt => hJ (Finset.mem_inter.mpr ⟨hZ,?_⟩)⟩
    exact Finset.mem_biUnion.mpr ⟨v,vt,symm _ _ hv⟩
  have keep := Finset.card_le_card retained
  have hj : J ⊆ Z := Finset.inter_subset_left
  have hsplit := Finset.card_sdiff_add_card_eq_card hj
  have splitS := Finset.card_sdiff_add_card_eq_card inside
  have pos := Finset.card_pos.mpr nonempty
  have cmp := opt.maximum (S \ T)
  have strict : score N (S \ T) < score N S := by
    apply lt_of_le_of_ne cmp
    intro eq
    have := opt.smallest _ eq
    omega
  unfold score at strict
  change 2*T.card < J.card
  dsimp [Z] at keep hsplit
  omega

theorem deleted_vertex_touches_three (N : V → Finset V)
    (symm : ∀ x y, y ∈ N x → x ∈ N y) {S : Finset V} (opt : Optimal N S)
    {x : V} (hx : x ∈ S) : 3 ≤ ((isolated N S) ∩ N x).card := by
  have h := restore_touches N symm (T := {x}) opt (Finset.singleton_subset_iff.mpr hx)
    (Finset.singleton_nonempty x)
  simp at h
  omega

end KS.ZeroCore
