import StarInterval
import Crossings
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Expanding side computations along a path of an addition chain

Choose a path from 1 to the endpoint, and orient the two parent slots so
that the first one continues the path at each selected gate. A side
computation unfolds into a list of earlier path values. At its use on the
path we add these values one at a time. Vertices can appear repeatedly in
this list; the cost calculation below counts both slots of a doubling.
-/
namespace KS.PhysicalReduction

abbrev Parent := (i : Nat) → Fin (i + 1)

/-- `take i` selects vertex `i+1` on the path. The initial 1 is always selected. -/
def selected (take : Nat → Bool) : Nat → Bool
  | 0 => true
  | i+1 => take i

def lastOn (take : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => if take i then i+1 else lastOn take i

def Follows (take : Nat → Bool) (left : Parent) (L : Nat) : Prop :=
  ∀ i < L, take i = true → (left i).val = lastOn take i

def leaves (left right : Parent) (take : Nat → Bool) : Nat → List Nat
  | 0 => [0]
  | i+1 => if take i then [i+1] else
      leaves left right take (left i).val ++ leaves left right take (right i).val
termination_by i => i
decreasing_by all_goals exact (by first | exact (left _).isLt | exact (right _).isLt)

private theorem leaves_spec (left right : Parent) (take : Nat → Bool) (i : Nat) :
    leaves left right take i ≠ [] ∧
    ∀ j ∈ leaves left right take i, j ≤ i ∧ selected take j = true := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [leaves, selected]
    | succ i =>
      rw [leaves]
      split
      · rename_i ht
        simp [selected,ht]
      · obtain ⟨hl,pl⟩ := ih _ (left i).isLt
        obtain ⟨hr,pr⟩ := ih _ (right i).isLt
        refine ⟨by simp [hl], ?_⟩
        intro j hj
        rcases List.mem_append.mp hj with h|h
        · obtain ⟨hj,hs⟩ := pl j h
          exact ⟨hj.trans (left i).isLt.le, hs⟩
        · obtain ⟨hj,hs⟩ := pr j h
          exact ⟨hj.trans (right i).isLt.le, hs⟩

private theorem leaves_sum (left right : Parent) (take : Nat → Bool) (a : Nat → Nat) (L : Nat)
    (gates : ∀ i < L, a (i+1) = a (left i) + a (right i)) (i : Nat) (hi : i ≤ L) :
    ((leaves left right take i).map a).sum = a i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [leaves]
    | succ i =>
      rw [leaves]
      split
      · simp
      · rw [List.map_append,List.sum_append,ih _ (left i).isLt ((left i).isLt.le.trans hi),
            ih _ (right i).isLt ((right i).isLt.le.trans hi), gates i (by omega)]

private def Star (c : Nat → Nat) (k : Nat) : Prop :=
  c 0 = 1 ∧ ∀ i < k, ∃ j ≤ i, c (i+1) = c i + c j

/-- Append the terms to the accumulator by legal star additions. The
previously available values stay available throughout this operation. -/
private theorem append_terms (xs : List Nat) (a c : Nat → Nat) (k : Nat)
    (sc : Star c k) (known : ∀ j ∈ xs, ∃ t ≤ k, c t = a j) :
    ∃ c', Star c' (k + xs.length) ∧ (∀ t ≤ k, c' t = c t) ∧
      c' (k + xs.length) = c k + (xs.map a).sum := by
  induction xs generalizing c k with
  | nil => exact ⟨c, sc, fun _ _ => rfl, by simp⟩
  | cons j xs ih =>
    obtain ⟨t,ht,et⟩ := known j (by simp)
    let u (i : Nat) := if i ≤ k then c i else c k + a j
    have old (i : Nat) (hi : i ≤ k) : u i = c i := if_pos hi
    have en : u (k+1) = c k + a j := if_neg (by omega)
    have su : Star u (k+1) := by
      refine ⟨(old 0 (by omega)).trans sc.1, ?_⟩
      intro i hi
      by_cases hk : i < k
      · obtain ⟨v,hv,ev⟩ := sc.2 i hk
        exact ⟨v,hv,by rw [old _ (by omega), old _ (by omega), old _ (by omega),ev]⟩
      · have eq : i = k := by omega
        subst i
        exact ⟨t,ht,by rw [en,old _ le_rfl,old _ ht,et]⟩
    have ku (z : Nat) (hz : z ∈ xs) : ∃ t ≤ k+1, u t = a z := by
      obtain ⟨v,hv,ev⟩ := known z (List.mem_cons_of_mem j hz)
      exact ⟨v,by omega,(old _ hv).trans ev⟩
    obtain ⟨w,sw,ow,ew⟩ := ih u (k+1) su ku
    have hl : k + (j :: xs).length = k+1+xs.length := by simp; omega
    rw [hl]
    refine ⟨w,sw,fun v hv => (ow _ (by omega)).trans (old _ hv),?_⟩
    rw [ew,en]; simp [Nat.add_assoc]

/-- Number of additions in the reconstructed star prefix. -/
def cost (left right : Parent) (take : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => cost left right take i + (if take i then (leaves left right take (right i)).length else 0)

private theorem compile_prefix (a : Nat → Nat) (left right : Parent) (take : Nat → Bool)
    (L : Nat) (start : a 0 = 1) (gates : ∀ i < L, a (i+1) = a (left i) + a (right i))
    (path : Follows take left L) (i : Nat) (hi : i ≤ L) :
    ∃ c, Star c (cost left right take i) ∧ c (cost left right take i) = a (lastOn take i) ∧
      ∀ j ≤ i, selected take j = true → ∃ t ≤ cost left right take i, c t = a j := by
  induction i with
  | zero =>
    refine ⟨fun _ => a 0, ⟨start,fun _ h => by simp [cost] at h⟩,rfl,?_⟩
    intro j hj _
    have eq : j = 0 := by omega
    exact ⟨0,le_rfl,by simp [eq]⟩
  | succ i ih =>
    obtain ⟨c,sc,ec,hc⟩ := ih (by omega)
    cases hs : take i with
    | false =>
      simp only [cost, hs, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,lastOn]
      refine ⟨c,sc,ec,?_⟩
      intro j hj sj
      by_cases eq : j = i+1
      · simp [eq,selected,hs] at sj
      · exact hc j (by omega) sj
    | true =>
      let xs := leaves left right take (right i).val
      have known (j : Nat) (hj : j ∈ xs) : ∃ t ≤ cost left right take i, c t = a j := by
        obtain ⟨h,hs⟩ := (leaves_spec _ _ _ _).2 j hj
        exact hc _ (h.trans (Nat.le_of_lt_succ (right i).isLt)) hs
      obtain ⟨w,sw,ow,ew⟩ := append_terms xs a c _ sc known
      have sum : (xs.map a).sum = a (right i) :=
        leaves_sum _ _ take a _ gates _ ((right i).isLt.le.trans hi)
      have eq : w (cost left right take i + xs.length) = a (i+1) := by
        rw [ew,ec,sum,← path i (by omega) hs,← gates i (by omega)]
      simp only [cost,hs,↓reduceIte,lastOn]
      refine ⟨w,sw,eq,?_⟩
      intro j hj sj
      by_cases e : j = i+1
      · subst j; exact ⟨_,le_rfl,eq⟩
      · obtain ⟨t,ht,et⟩ := hc j (by omega) sj
        exact ⟨t,by omega,(ow _ ht).trans et⟩

/-- A physical parent path gives a star construction of exactly the cost
computed from its side trees. No uniqueness-of-use hypothesis is needed. -/
theorem path_to_star (a : Nat → Nat) (left right : Parent) (take : Nat → Bool)
    (L : Nat) (start : a 0 = 1) (gates : ∀ i < L, a (i+1) = a (left i) + a (right i))
    (path : Follows take left L) (endOn : selected take L = true) :
    ∃ c : Nat → Nat, c 0 = 1 ∧
      (∀ i < cost left right take L, ∃ j ≤ i, c (i+1) = c i + c j) ∧
      c (cost left right take L) = a L := by
  obtain ⟨c,sc,ec,_⟩ := compile_prefix a left right take L start gates path L le_rfl
  have e : lastOn take L = L := by
    cases L with
    | zero => rfl
    | succ i => simpa [selected,lastOn] using (show (if take i then i+1 else lastOn take i) = i+1 by
                    have h : take i = true := endOn
                    simp [h])
  exact ⟨c,sc.1,sc.2,by simpa only [e] using ec⟩


/-- Additional additions required to unfold a side vertex on one use. -/
def debt (left right : Parent) (take : Nat → Bool) (v : Nat) : Nat :=
  (leaves left right take v).length - 1

private theorem debt_selected (left right : Parent) (take : Nat → Bool) {v : Nat}
    (hv : selected take v = true) : debt left right take v = 0 := by
  cases v with
  | zero => simp [debt,leaves]
  | succ i =>
    have eq : take i = true := hv
    simp [debt,leaves,eq]

private theorem selected_last (take : Nat → Bool) (i : Nat) :
    selected take (lastOn take i) = true := by
  induction i with
  | zero => rfl
  | succ i ih =>
    cases eq : take i with
    | false => simpa only [lastOn,eq,Bool.false_eq_true,↓reduceIte] using ih
    | true => simp [lastOn,eq,selected]

/-- All physical parent occurrences, including both slots at a doubling. -/
def reads (left right : Parent) : Nat → List Nat
  | 0 => []
  | i+1 => reads left right i ++ [(left i).val,(right i).val]

private theorem read_before (left right : Parent) (L v : Nat) (h : v ∈ reads left right L) : v < L := by
  induction L with
  | zero => simp [reads] at h
  | succ i ih =>
    simp only [reads,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h | h | h
    · exact Nat.lt_succ_of_lt (ih h)
    · exact h ▸ (left i).isLt
    · exact h ▸ (right i).isLt

/-- Exact accounting for a path. Each extra physical use of a side vertex
costs its full unfolding debt; a side vertex that is never used contributes
a credit of the same size. Path vertices have zero debt. -/
theorem cost_balance (left right : Parent) (take : Nat → Bool) (L : Nat) (path : Follows take left L) :
    cost left right take L + ∑ j ∈ Finset.range (L+1), debt left right take j =
    L + ((reads left right L).map (debt left right take)).sum := by
  induction L with
  | zero => simp [cost,reads,debt,leaves]
  | succ i ih =>
    have old := ih fun j hj => path j (by omega)
    have len (v : Nat) : 1 ≤ (leaves left right take v).length := by
      have := (leaves_spec left right take v).1
      exact List.length_pos_iff.mpr this
    have lh := len (left i).val
    have rh := len (right i).val
    rw [Finset.sum_range_succ,cost,reads,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    cases h : take i with
    | true =>
      have zl := debt_selected left right take (path i (by omega) h ▸ selected_last take i)
      have zv := debt_selected left right take (v:=i+1) h
      simp only [↓reduceIte,zv,zl]
      change debt left right take (left i) = 0 at zl
      unfold debt at *
      omega
    | false =>
      have zv : debt left right take (i+1) = debt left right take (left i) + debt left right take (right i) + 1 := by
        simp [debt,leaves,h]
        omega
      simp only [Bool.false_eq_true,↓reduceIte,Nat.add_zero,zv]
      omega

/-- The useful condition is only charged on side vertices. A value on the
path has already been constructed and may be read arbitrarily many times. -/
def SingleUse (left right : Parent) (take : Nat → Bool) (L : Nat) : Prop :=
  ∀ j < L, selected take j = false → (reads left right L).count j ≤ 1

theorem cost_le_of_single_use (left right : Parent) (take : Nat → Bool) (L : Nat)
    (path : Follows take left L) (single : SingleUse left right take L) :
    cost left right take L ≤ L := by
  let xs := reads left right L
  let D := debt left right take
  have hsum : (xs.map D).sum ≤ ∑ j ∈ Finset.range (L+1), D j := by
    rw [Finset.sum_list_map_count]
    calc
      _ ≤ ∑ j ∈ xs.toFinset, D j := by
        apply Finset.sum_le_sum
        intro j hj
        have lt : j < L := read_before _ _ _ _ (List.mem_toFinset.mp hj)
        cases eq : selected take j with
        | true =>
          have z : D j = 0 := debt_selected left right take eq
          simp [z]
        | false =>
          have one : xs.count j ≤ 1 := single j lt eq
          simpa [nsmul_eq_mul] using Nat.mul_le_mul_right (D j) one
      _ ≤ _ := Finset.sum_le_sum_of_subset (fun j hj =>
        Finset.mem_range.mpr (Nat.lt_succ_of_lt (read_before _ _ _ _ (List.mem_toFinset.mp hj))))
  have h := cost_balance left right take L path
  change ((reads left right L).map (debt left right take)).sum ≤
     ∑ j ∈ Finset.range (L+1), debt left right take j at hsum
  omega

/-- Knuth–Stolarsky for any parent-labelled chain admitting a path through
every multiply-read gate. There is no bound on the number of nonstar
additions or on the length of the side computations. -/
theorem single_use_logarithmic (a : Nat → Nat) (left right : Parent) (take : Nat → Bool)
    (L : Nat) (start : a 0 = 1) (gates : ∀ i < L, a (i+1) = a (left i) + a (right i))
    (path : Follows take left L) (endOn : selected take L = true)
    (single : SingleUse left right take L) :
    Nat.log 2 (a L) + Nat.clog 2 (Nat.digits 2 (a L)).sum ≤ L := by
  obtain ⟨c,one,star,fin⟩ := path_to_star a left right take L start gates path endOn
  exact KS.StarInterval.site_of_star_no_longer one star fin (cost_le_of_single_use _ _ _ _ path single)

end KS.PhysicalReduction
