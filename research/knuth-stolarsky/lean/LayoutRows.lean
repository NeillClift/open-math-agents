import LayoutMass
import LayoutLabels

/-! Encode a residual independent set by the chronological light positions
it blocks. A list retains multiplicity even when residual choices have the
same effect. Reserve one empty-choice row and sort all the others. -/
namespace KS.LayoutRows
open KS.PrefixMass KS.LayoutMass KS.LayoutTerms KS.LayoutLabels
noncomputable section
open Classical

def row (g : Graph V A) (light z : List V) : Nat :=
  code (fun x => ∃ y ∈ z, g.rules.conflict x y) light

def rows (g : Graph V A) (light rs : List V) : List Nat :=
  (families g rs).map (row g light)

theorem row_compatible [DecidableEq V] (g : Graph V A) (light z s : List V)
    (ins : ∀ x ∈ s, x ∈ light) :
    row g light z &&& unionMask (fun x => 2^(light.idxOf x)) s = 0 ↔ Compatible g s z := by
  rw [Nat.and_comm,used_clear_iff]
  constructor
  · intro clear x hx y hy edge
    have h := clear x hx
    rw [row,code_at _ (ins _ hx)] at h
    have none : ¬(∃ y ∈ z, g.rules.conflict x y) := by simpa using h
    exact none ⟨y,hy,edge⟩
  · intro ok x hx
    rw [row,code_at _ (ins _ hx)]
    simpa using (show ¬(∃ y ∈ z, g.rules.conflict x y) from fun ⟨y,hy,edge⟩ => ok x hx y hy edge)

private theorem empty_choice (xs : List V) : [] ∈ choices xs := by
  induction xs with
  | nil => simp [choices]
  | cons x xs ih => simp [choices,ih]

theorem row_nil (g : Graph V A) (light : List V) : row g light [] = 0 :=
  code_none _ _ (by simp)

theorem rows_length (g : Graph V A) (light rs : List V) :
    (rows g light rs).length = GraphRank.residualCount g rs := by
  simp only [rows,List.length_map]
  apply Eq.symm
  exact GraphRank.residualCount_filter g rs _ (fun _ => decide_eq_true_iff)

theorem zero_mem (g : Graph V A) (light rs : List V) : 0 ∈ rows g light rs := by
  exact List.mem_map.mpr ⟨[],List.mem_filter.mpr ⟨empty_choice _,by simp [Independent]⟩,
    row_nil g light⟩

/-- All residual graphs are accepted by the word enumerator at their true
cardinality and light width. Zero masks contributed by nonempty independent
choices remain alongside the one distinguished empty-choice row. -/
theorem sorted_rows (g : Graph V A) (light rs : List V) :
    ∃ rest : List Nat, (0::rest).Perm (rows g light rs) ∧ rest.Pairwise (· ≤ ·) ∧
      (∀ k∈rest, k < 2^light.length) ∧ rest.length+1 = GraphRank.residualCount g rs := by
  let other := (rows g light rs).erase 0
  let le := fun (x y : Nat) => decide (x≤y)
  let sorted := other.mergeSort le
  have p : sorted.Perm other := List.mergeSort_perm _ _
  have q : (0::sorted).Perm (rows g light rs) :=
    (p.cons 0).trans (List.perm_cons_erase (zero_mem g light rs)).symm
  refine ⟨sorted,q,?_,?_,q.length_eq.trans (rows_length g light rs)⟩
  · have h := List.pairwise_mergeSort (le:=le)
      (fun a b c h k => by simpa [le] using Nat.le_trans (by simpa [le] using h) (by simpa [le] using k))
      (fun a b => by simp [le]; omega) other
    simpa [le,sorted] using h
  · intro k hk
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp (q.mem_iff.mp (List.mem_cons_of_mem 0 hk))
    exact code_lt _ _

/-- An exact identity for each bit heading in the finite extremal filter. -/
theorem singleton_allowed (g : Graph V A) (light rs : List V) (i : Nat)
    (hi : i<light.length) (actual : List Nat) (p : actual.Perm (rows g light rs)) :
    Layouts.allowed actual (1 <<< i) = compatibleCount g rs [light[i]] := by
  unfold Layouts.allowed compatibleCount
  rw [(p.filter _).length_eq]
  unfold rows
  rw [List.filter_map,List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro z _
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,beq_iff_eq,decide_eq_true_eq]
  have set : unionMask (fun _ : V => 2^i) [light[i]] = 1 <<< i := by simp [unionMask,Nat.one_shiftLeft]
  rw [Nat.and_comm,←set,used_clear_iff]
  simp [row,code_bit,hi,Compatible]

/-- The actual labelled terms at every chronological prefix evaluate to the
ordinary graph numerator. The anchor labels here are the ones already seen,
in their first-contact order. The row labels remain fixed for the whole word. -/
theorem terms_value_eq_mass [DecidableEq V] (g : Graph V A) (light pos rs : List V)
    (old : List A) (seen : Seen g (pos++rs) old) (ins : ∀ x ∈ pos, x ∈ light)
    (actual : List Nat) (rp : actual.Perm (rows g light rs))
    (zero : cost g rs=0)
    (free : ∀ x ∈ pos++rs, ∀ y ∈ pos++rs, ¬g.rules.requires x y) (e : Nat) :
    Layouts.value actual e (terms g light.idxOf (fun v => code (g.touches v) old) pos) =
      mass g e (pos++rs) := by
  apply value_eq_mass g pos rs e zero free _ _ (termOf g light.idxOf (fun v => code (g.touches v) old))
    (row g light) (.refl _) rp (fun _ _ => rfl)
  · intro s hs
    exact selection_population g (pos++rs) old seen s
      (fun v hv => List.mem_append_left _ ((sublist_of_choice (List.mem_filter.mp hs).1).mem hv))
  · intro s hs z _
    exact row_compatible g light z s (fun x hx => ins x ((sublist_of_choice (List.mem_filter.mp hs).1).mem hx))

theorem terms_value_eq_tightMass [DecidableEq V] (g : Graph V A) (light pos rs : List V)
    (old : List A) (seen : Seen g (pos++rs) old) (ins : ∀ x ∈ pos, x ∈ light)
    (actual : List Nat) (rp : actual.Perm (rows g light rs))
    (zero : cost g rs=0)
    (free : ∀ x ∈ pos++rs, ∀ y ∈ pos++rs, ¬g.rules.requires x y) :
    Layouts.value actual (cost g (pos++rs)) (terms g light.idxOf (fun v => code (g.touches v) old) pos) =
      tightMass g (pos++rs) :=
  terms_value_eq_mass g light pos rs old seen ins actual rp zero free _

/-- The finite checker uses the chronological sum of raw weights and the
number of anchor slots currently allocated as its exact dyadic scale. -/
theorem layout_scale (g : Graph V A) (pos rs : List V) (old : List A)
    (seen : Seen g (pos++rs) old) (zero : cost g rs=0) :
    (pos.map g.raw).sum+old.length=cost g (pos++rs) := by
  have paid := seen_length g (pos++rs) old seen
  simp only [cost,List.map_append,List.sum_append] at zero ⊢
  omega

end
end KS.LayoutRows
