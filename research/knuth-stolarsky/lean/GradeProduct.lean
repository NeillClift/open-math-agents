import HeavyRanks

/-! The cumulative grade cap permits at most k ones and then one grade at
each successive rank in the extremal product. A rational 5/3 bounds the
entire tail starting at rank k+1, independently of the number of grades. -/
namespace KS.GradeProduct

private theorem rank_count (ws : List Nat) (sorted : ws.Pairwise (· ≤ ·))
    (i : Nat) (h : i < ws.length) :
    i+1 ≤ (ws.filter (fun w => decide (w ≤ ws[i]))).length := by
  induction ws generalizing i with
  | nil => simp at h
  | cons a ws ih =>
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < ws.length := by simpa using h
      have le := (List.pairwise_cons.mp sorted).1 _ (List.getElem_mem hi)
      have rest := ih (List.pairwise_cons.mp sorted).2 i hi
      simpa [le] using Nat.succ_le_succ rest

private theorem upper_tail (ws : List Nat) (hw : ∀ i (h : i < ws.length), 2+i ≤ ws[i]) :
    3*(ws.map (fun w => 2^w+1)).prod ≤ 5*2^ws.sum := by
  cases ws with
  | nil => decide
  | cons w ws =>
    have first : 2 ≤ w := hw 0 (by simp)
    have tail := KS.HeavyRanks.geometric_tail 2 ws (fun i hi => by
      have := hw (i+1) (by simpa using hi)
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using this)
    change 3*(ws.map (fun w => 2^w+1)).prod ≤ 4*2^ws.sum at tail
    have large : 4 ≤ 2^w := Nat.pow_le_pow_right (n := 2) (by decide) first
    have lead : (2^w+1)*4 ≤ 5*2^w := by omega
    simp only [List.map_cons,List.prod_cons,List.sum_cons,Nat.pow_add]
    calc
      _ = (2^w+1) * (3*(ws.map (fun v => 2^v+1)).prod) := by ac_rfl
      _ ≤ (2^w+1) * (4*2^ws.sum) := Nat.mul_le_mul_left _ tail
      _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (2^ws.sum) lead

theorem sorted_rank (ws : List Nat) (sorted : ws.Pairwise (· ≤ ·))
    (k : Nat) (pos : ∀ w ∈ ws, 1 ≤ w)
    (counts : ∀ j, 1 ≤ j → (ws.filter (fun w => decide (w ≤ j))).length ≤ k+j-1)
    (i : Nat) (hi : i < (ws.drop k).length) : 2+i ≤ (ws.drop k)[i] := by
  have idx : k+i < ws.length := by simp at hi; omega
  have rank := rank_count ws sorted (k+i) idx
  have cap := counts ws[k+i] (pos _ (List.getElem_mem idx))
  rw [List.getElem_drop]
  omega

theorem product_of_cumulative (gs : List Nat) (k : Nat) (pos : ∀ w ∈ gs, 1 ≤ w)
    (counts : ∀ j, 1 ≤ j → (gs.filter (fun w => decide (w ≤ j))).length ≤ k+j-1) :
    3 * 2^k * (gs.map (fun w => 2^w+1)).prod ≤ 5 * 3^k * 2^gs.sum := by
  let ws := gs.mergeSort (fun x y => decide (x ≤ y))
  have perm : ws.Perm gs := List.mergeSort_perm _ _
  have sorted : ws.Pairwise (· ≤ ·) := by
    have s := List.pairwise_mergeSort (le := fun x y : Nat => decide (x ≤ y))
      (by intro a b c hab hbc; simp at *; omega)
      (by intro a b; simp; omega) gs
    simpa only [decide_eq_true_eq] using s
  have wsPos (w) (h : w ∈ ws) : 1 ≤ w := pos _ (perm.mem_iff.mp h)
  have wsCount (j) (hj : 1 ≤ j) : (ws.filter (fun w => decide (w ≤ j))).length ≤ k+j-1 := by
    rw [(perm.filter (fun w => decide (w ≤ j))).length_eq]; exact counts j hj
  have right := upper_tail _ (sorted_rank ws sorted k wsPos wsCount)
  have left := KS.Scalar.raw_suffix_bound 1 k (ws.take k) (List.length_take_le _ _)
    (fun w h => wsPos w ((List.take_sublist k ws).mem h))
  simp only [Nat.pow_one] at left
  have both := Nat.mul_le_mul left right
  rw [← (perm.map (fun w => 2^w+1)).prod_nat, ← perm.sum_nat]
  rw [←List.take_append_drop k ws]
  simpa only [List.map_append,List.prod_append,List.sum_append,Nat.pow_add,
    Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using both

end KS.GradeProduct
