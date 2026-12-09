import Endpoint

/-! Standard shortest-addition-chain formulation. The minimum below is
taken over finite strictly increasing chains. The statement on the site
quantifies over every parent-labelled sequence, also permitting unused or
repeated entries. -/
namespace KS.PhysicalOptimum
open KS.Endpoint
noncomputable section
open Classical

/-- The chain 1,2,...,n uses n−1 additions; the endpoint 1 uses none. -/
theorem counting (n : Nat) (pos : 0<n) : SiteChain n (n-1) (fun j => j+1) := by
  refine ⟨rfl,by dsimp; omega,?_⟩
  intro j lo _
  exact ⟨j-1,by omega,0,lo,by dsimp; omega⟩

theorem exists_sorted (n : Nat) (pos : 0<n) : ∃ k, Nonempty (Sorted n k) := by
  obtain ⟨k,_,w⟩ := normalize (counting n pos)
  exact ⟨k,w⟩

/-- Ordinary minimum length for n≥1, with an arbitrary value 0 off domain. -/
def length (n : Nat) : Nat :=
  if pos : 0<n then Nat.find (exists_sorted n pos) else 0

theorem attained (n : Nat) (pos : 0<n) : Nonempty (Sorted n (length n)) := by
  simpa only [length,dif_pos pos] using Nat.find_spec (exists_sorted n pos)

theorem le_sorted {n k} (pos : 0<n) (c : Sorted n k) : length n≤k := by
  simpa only [length,dif_pos pos] using Nat.find_min' (exists_sorted n pos) ⟨c⟩

theorem le_site {n k c} (pos : 0<n) (w : SiteChain n k c) : length n≤k := by
  obtain ⟨d,dk,⟨s⟩⟩ := normalize w
  exact (le_sorted pos s).trans dk

theorem sorted_site {n k : Nat} (c : Sorted n k) : ∃ a, SiteChain n k a := by
  let a (j : Nat) := c.val ⟨min j k,by omega⟩
  have val (v : Fin (k+1)) : a v=c.val v := by simp [a,min_eq_left (show v.val≤k by omega)]
  refine ⟨a,(val 0).trans c.start,(val (Fin.last k)).trans c.finish,?_⟩
  intro j zero hi
  let v : Fin (k+1) := ⟨j,by omega⟩
  have nz : v≠0 := by intro eq; have := congrArg Fin.val eq; change j=0 at this; omega
  obtain ⟨r,rv,s,sv,sum⟩ := c.parents v nz
  exact ⟨r,rv,s,sv,(val v).trans (sum.trans ((val r) ▸ (val s) ▸ rfl))⟩

@[simp] theorem length_one : length 1=0 :=
  Nat.le_zero.mp (le_site (by decide : 0<1) (counting 1 (by decide)))

def smallSteps (n : Nat) : Nat := length n-n.log2

/-- The minimum dominates floor(log₂ n), so the subtraction in smallSteps
is the actual difference even at powers of two. -/
theorem log_le_length {n : Nat} (pos : 0<n) : n.log2≤length n := by
  obtain ⟨sorted⟩ := attained n pos
  obtain ⟨c,hc⟩ := sorted_site sorted
  have upper := (entry_bounds hc (length n) le_rfl).2
  rw [hc.2.1] at upper
  apply Nat.le_of_lt_succ
  apply (Nat.log2_lt (by omega : n≠0)).mpr
  rw [pow_succ]
  have := Nat.two_pow_pos (length n)
  omega

theorem target_iff : Target ↔
    ∀ n : Nat, 0<n → KS.Propagation.population n≤2^smallSteps n := by
  constructor
  · intro target n pos
    obtain ⟨sorted⟩ := attained n pos
    obtain ⟨a,ok⟩ := sorted_site sorted
    exact (logarithmic_iff ok).mp (target n pos _ a ok)
  · intro optimal n pos k c ok
    exact (logarithmic_iff ok).mpr ((optimal n pos).trans
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right (le_site pos ok) n.log2)))

end
end KS.PhysicalOptimum
