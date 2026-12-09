import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Prod

/-!
# Two neighbor slots from the isolated-vertex deletion inequality

The graph is specified by finite neighbor sets. Symmetry is used to show that
neighbors of a vertex of `S ∖ N(S)` all lie outside `S`. Hall then matches
every vertex to a distinct slot over one of its neighbors.
-/

namespace KS.FactorMap

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertices still present and isolated after deleting `B`. -/
def isolated (neighbors : V → Finset V) (B : Finset V) : Finset V :=
  Finset.univ.filter (fun x => x ∉ B ∧ neighbors x ⊆ B)

theorem neighbor_capacity (neighbors : V → Finset V)
    (symmetric : ∀ x y, y ∈ neighbors x → x ∈ neighbors y)
    (criterion : ∀ B, (isolated neighbors B).card ≤ 2 * B.card)
    (s : Finset V) : s.card ≤ 2 * (s.biUnion neighbors).card := by
  let N := s.biUnion neighbors
  have hsub : s \ N ⊆ isolated neighbors (N \ s) := by
    intro x hx
    obtain ⟨hxs, hxn⟩ := Finset.mem_sdiff.mp hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp h).2 hxs, ?_⟩
    intro y hy
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hxs, hy⟩, ?_⟩
    intro hys
    exact hxn (Finset.mem_biUnion.mpr ⟨y, hys, symmetric x y hy⟩)
  have left := (Finset.card_le_card hsub).trans (criterion (N \ s))
  have sizesS := Finset.card_sdiff_add_card_inter s N
  have sizesN := Finset.card_sdiff_add_card_inter N s
  rw [Finset.inter_comm N s] at sizesN
  change s.card ≤ 2 * N.card
  omega

theorem slot_assignment (neighbors : V → Finset V)
    (symmetric : ∀ x y, y ∈ neighbors x → x ∈ neighbors y)
    (criterion : ∀ B, (isolated neighbors B).card ≤ 2 * B.card) :
    ∃ f : V → V × Fin 2, Function.Injective f ∧ ∀ x, (f x).1 ∈ neighbors x := by
  let slots := fun x => (neighbors x).product (Finset.univ : Finset (Fin 2))
  have hall (s : Finset V) : s.card ≤ (s.biUnion slots).card := by
    have expand : s.biUnion slots =
        (s.biUnion neighbors).product (Finset.univ : Finset (Fin 2)) := by
      ext a
      simp [slots]
    rw [expand]
    rw [show ((s.biUnion neighbors).product (Finset.univ : Finset (Fin 2))).card =
      (s.biUnion neighbors).card * (Finset.univ : Finset (Fin 2)).card from Finset.card_product _ _]
    simpa [Nat.mul_comm] using neighbor_capacity neighbors symmetric criterion s
  obtain ⟨f, inj, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' slots).mp hall
  exact ⟨f, inj, fun x => (Finset.mem_product.mp (hmem x)).1⟩

/-- Every vertex picks a neighbor, and at most two vertices pick any one neighbor. -/
theorem bounded_neighbor_map (neighbors : V → Finset V)
    (symmetric : ∀ x y, y ∈ neighbors x → x ∈ neighbors y)
    (criterion : ∀ B, (isolated neighbors B).card ≤ 2 * B.card) :
    ∃ g : V → V, (∀ x, g x ∈ neighbors x) ∧
      ∀ y, (Finset.univ.filter (fun x => g x = y)).card ≤ 2 := by
  obtain ⟨f, inj, adjacent⟩ := slot_assignment neighbors symmetric criterion
  refine ⟨fun x => (f x).1, adjacent, ?_⟩
  intro y
  let fiber := Finset.univ.filter (fun x => (f x).1 = y)
  have htag : Set.InjOn (fun x => (f x).2) (↑fiber : Set V) := by
    intro a ha b hb hab
    exact inj (Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hab)
  change fiber.card ≤ 2
  rw [← Finset.card_image_of_injOn htag]
  exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)

end KS.FactorMap
