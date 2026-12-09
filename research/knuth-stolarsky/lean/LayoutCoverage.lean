import Layouts

/-! Soundness of branching in the finite layout checker. The chosen anchor
incidences and positive conflicts may depend on all preceding choices. -/

namespace KS.LayoutCoverage
open KS.Marked KS.Layouts
open KS.Propagation (population)

structure Choice where
  shared : Nat
  clashes : Nat

def legal (route : Nat → Choice) (depth D : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (_,b)::tail =>
    let a := route depth
    a.shared < 2^D ∧ population a.shared + b ≤ 2 ∧ a.clashes < 2^depth ∧
      legal route (depth+1) (D+b) tail

/-- Evaluate only the prescribed sequence of placements. -/
def follow (route : Nat → Choice) (rows : List Nat) (r c depth W D : Nat)
    (terms : List Term) : List (Nat × Nat) → Bool
  | [] => (verdict rows r c depth W D terms []).getD false
  | (w,b)::tail =>
    match verdict rows r c depth W D terms ((w,b)::tail) with
    | some x => x
    | none =>
      let a := route depth
      let anchors := (((2^b-1) <<< D) ||| a.shared)
      let extra := (terms.filter (fun t => (t.used &&& a.clashes) == 0)).map fun t =>
        { used := t.used ||| (1 <<< depth), anchors := t.anchors ||| anchors, raw := t.raw+w }
      follow route rows r c (depth+1) (W+w) (D+b) (terms++extra) tail

theorem follows_checked_tree (route : Nat → Choice) (rows : List Nat) (r c : Nat)
    (ls : List (Nat × Nat)) (depth W D : Nat) (terms : List Term)
    (valid : legal route depth D ls) (checked : tree rows r c depth W D terms ls = true) :
    follow route rows r c depth W D terms ls = true := by
  induction ls generalizing depth W D terms with
  | nil => exact checked
  | cons head tail ih =>
    rcases head with ⟨w,b⟩
    obtain ⟨hs,hb,hc,hl⟩ := valid
    simp only [follow,tree] at checked ⊢
    split at checked <;> rename_i he
    · simpa [he] using checked
    · rw [he]
      have h := List.all_eq_true.mp checked (route depth).shared (List.mem_range.mpr hs)
      simp only [Nat.not_lt.mpr hb, ↓reduceIte] at h
      exact ih _ _ _ _ hl (List.all_eq_true.mp h (route depth).clashes (List.mem_range.mpr hc))

/-- The complete finite calculation covers every such (possibly
history-dependent) route at each one of the scalar survivors. -/
theorem all_routes {t : Trace} (ht : t ∈ traces) {xs : List Nat}
    (size : xs.length < min (packing t.residual) (2^t.binade-1))
    (sorted : xs.Pairwise (· ≤ ·)) (masks : ∀ x ∈ xs, x < 2^t.light.length)
    (special : extremalOK t (0::xs) = true)
    (route : Nat → Choice) (valid : legal route 0 0 t.light) :
    follow route (0::xs) t.residual t.binade 0 0 0 [⟨0,0,0⟩] t.light = true :=
  follows_checked_tree _ _ _ _ _ _ _ _ _ valid (all_eligible_trees ht size sorted masks special)

/-- Encode a residual choice by the light positive positions it blocks.
Neighbors and choices use zero-based masks on the residual vertices. -/
def rowCode (neighbor : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => if s &&& neighbor m = 0 then rowCode neighbor s m
    else rowCode neighbor s m ||| 2^m

private theorem row_bit (neighbor : Nat → Nat) (s m i : Nat) :
    (rowCode neighbor s m).testBit i = decide (i < m ∧ s &&& neighbor i ≠ 0) := by
  induction m with
  | zero => simp [rowCode]
  | succ m ih =>
    rw [rowCode]
    split <;> rename_i hs
    · rw [ih]
      by_cases h : i = m
      · simp [h,hs]
      · have lt : i < m+1 ↔ i < m := by omega
        simp [lt]
    · rw [Nat.testBit_or,ih,Nat.testBit_two_pow]
      by_cases h : i = m
      · simp [h,hs]
      · have lt : i < m+1 ↔ i < m := by omega
        simp [lt,Ne.symm h]

private theorem singleton_clear (x i : Nat) :
    (x &&& (1 <<< i) = 0) ↔ x.testBit i = false := by
  rw [Nat.one_shiftLeft]
  constructor
  · intro h
    have h' := congrArg (fun y : Nat => y.testBit i) h
    simpa [Nat.testBit_and,Nat.testBit_two_pow] using h'
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : i = j
    · subst j
      simp [Nat.testBit_and,h]
    · simp [Nat.testBit_and,hj]

theorem rowCode_count (neighbor : Nat → Nat) (sets : List Nat) {i m : Nat} (hi : i < m) :
    allowed (sets.map (fun s => rowCode neighbor s m)) (1 <<< i) = allowed sets (neighbor i) := by
  induction sets with
  | nil => rfl
  | cons x xs ih =>
    have he : (rowCode neighbor x m &&& (1 <<< i) = 0) ↔ (x &&& neighbor i = 0) := by
      rw [singleton_clear,row_bit]; simp [hi]
    by_cases h : x &&& neighbor i = 0
    · simpa [allowed,h,he.mpr h,List.filter_cons] using ih
    · simpa [allowed,h,mt he.mp h,List.filter_cons] using ih

/-- Extra edges of a residual graph remove independent sets. At the exact
capacity of the spanning factor none were removed. The extremal rejection
is therefore safe for any real incidence masks on this labelled factor. -/
theorem extremal_transfer {t : Trace} {sets actual rows : List Nat} (neighbor : Nat → Nat)
    (sub : actual.Sublist sets) (full : actual.length = sets.length)
    (represented : rows.Perm (actual.map (fun s => rowCode neighbor s t.light.length)))
    (residualMasks : ∀ i < t.light.length, neighbor i < 2^t.residual)
    (stable : robust t.residual sets = true) : extremalOK t rows = true := by
  replace sub := sub.eq_of_length full
  subst actual
  have len : rows.length = sets.length := by simpa using represented.length_eq
  apply Bool.or_eq_true_iff.mpr
  right
  apply List.all_eq_true.mpr
  intro i hi
  have hi' := List.mem_range.mp hi
  have eq : allowed rows (1 <<< i) = allowed sets (neighbor i) := by
    apply Eq.trans (represented.filter _).length_eq
    exact rowCode_count neighbor sets hi'
  have bound := List.all_eq_true.mp stable (neighbor i) (List.mem_range.mpr (residualMasks _ hi'))
  simpa [eq,len] using bound

end KS.LayoutCoverage
