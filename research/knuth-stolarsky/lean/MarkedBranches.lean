import Propagation

/-!
# Relaxing a set of missing roots

Each row is one outside choice at a common integer scale. Availability of each
child may depend on that same row, so two children of different roots can be
blocked by a shared ordinary vertex. No independence between those events is
assumed. Only the remaining child choices within a fixed row are independent.

All branch inequalities below use the same dyadic denominator. True full sums
incorporate the additional root denominators; these multiply different branches
by powers of two, which preserve their binary populations.
-/

namespace KS.MarkedBranches

open KS.Propagation (population population_add_le population_scale)

structure Child (α : Type) where
  weight : Nat
  available : α → Bool

def Child.den (c : Child α) : Nat := 2 ^ c.weight

def Child.free (c : Child α) (x : α) : Nat :=
  c.den + (if c.available x then 1 else 0)

theorem Child.free_le (c : Child α) (x : α) : c.free x ≤ 2 * c.den := by
  have h : 0 < c.den := Nat.two_pow_pos _
  unfold Child.free
  split <;> omega

structure Root (α : Type) where
  weight : Nat
  left : Child α
  right : Child α

def Root.bare (r : Root α) : Nat := r.left.den * r.right.den
def Root.free (r : Root α) (x : α) : Nat := r.left.free x * r.right.free x

theorem Root.free_le (r : Root α) (x : α) : r.free x ≤ 4 * r.bare := by
  calc
    _ ≤ (2 * r.left.den) * (2 * r.right.den) :=
      Nat.mul_le_mul (r.left.free_le x) (r.right.free_le x)
    _ = 4 * r.bare := by unfold Root.bare; ac_rfl

/-- Missing roots are absent but their children remain available in the relaxation. -/
def relaxed (x : α) : List (Root α) → Nat
  | [] => 1
  | r :: rs => r.free x * relaxed x rs

/-- True numerator with the denominator of every root also cleared. An absent
root requires both children to be absent. -/
def actual (x : α) : List (Root α) → Nat
  | [] => 1
  | r :: rs => (2 ^ r.weight * r.bare + r.free x) * actual x rs

/-- In a true branch every missing root is either forbidden or fixed selected. -/
inductive Branch {α : Type} : List (Root α) → Type where
  | nil : Branch []
  | forbid (r : Root α) {rs : List (Root α)} : Branch rs → Branch (r :: rs)
  | select (r : Root α) {rs : List (Root α)} : Branch rs → Branch (r :: rs)

def Branch.skipped : {rs : List (Root α)} → Branch rs → Nat
  | _, .nil => 0
  | _, .forbid _ b => b.skipped + 1
  | _, .select _ b => b.skipped

theorem Branch.skipped_le {rs : List (Root α)} (b : Branch rs) :
    b.skipped ≤ rs.length := by
  induction b with
  | nil => simp [Branch.skipped]
  | forbid r b ih => simp [Branch.skipped]; omega
  | select r b ih => simp [Branch.skipped]; omega

/-- Unshifted branch, with no denominator for the fixed root choices. -/
def Branch.value (x : α) : {rs : List (Root α)} → Branch rs → Nat
  | _, .nil => 1
  | _, .forbid r b => r.bare * b.value x
  | _, .select r b => r.free x * b.value x

theorem branch_row {rs : List (Root α)} (b : Branch rs) (x : α) :
    relaxed x rs ≤ 4 ^ b.skipped * b.value x := by
  induction b with
  | nil => simp [relaxed, Branch.skipped, Branch.value]
  | forbid r b ih =>
    simp only [relaxed, Branch.skipped, Branch.value, Nat.pow_succ]
    calc
      _ ≤ (4 * r.bare) * (4^b.skipped * b.value x) := Nat.mul_le_mul (r.free_le x) ih
      _ = _ := by ac_rfl
  | select r b ih =>
    simp only [relaxed, Branch.skipped, Branch.value]
    calc
      _ ≤ r.free x * (4^b.skipped * b.value x) := Nat.mul_le_mul_left _ ih
      _ = _ := by ac_rfl

def total (xs : List α) (w f : α → Nat) : Nat :=
  (xs.map (fun x => w x * f x)).sum

/-- The missing-root inequality on arbitrary correlated ordinary rows. -/
theorem missing_root_bound (xs : List α) (w : α → Nat) {rs : List (Root α)}
    (b : Branch rs) :
    total xs w (fun x => relaxed x rs) ≤ 4 ^ b.skipped * total xs w (fun x => b.value x) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have h : w x * relaxed x rs ≤ 4 ^ b.skipped * (w x * b.value x) := calc
      _ ≤ w x * (4 ^ b.skipped * b.value x) := Nat.mul_le_mul_left _ (branch_row b x)
      _ = _ := by ac_rfl
    simp only [total, List.map_cons, List.sum_cons, Nat.mul_add] at *
    omega

private theorem expose_branch (xs : List α) (w : α → Nat) (g : α → Nat) (f : α → Nat) :
    total xs (fun x => w x * g x) f = total xs w (fun x => g x * f x) := by
  simp [total, Nat.mul_assoc]

private theorem split_root (xs : List α) (w : α → Nat) (r : Root α) (rs : List (Root α)) :
    total xs w (fun x => actual x (r::rs)) =
      2 ^ r.weight * total xs (fun x => w x * r.bare) (fun x => actual x rs) +
      total xs (fun x => w x * r.free x) (fun x => actual x rs) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    rw [ih, Nat.mul_add]
    simp only [actual, Nat.add_mul, Nat.mul_add]
    ac_rfl

/-- Summing the populations of 2^t true branches costs at most 2^t copies of
a uniform cap on *unshifted* branch populations. -/
theorem branch_population_budget (xs : List α) (w : α → Nat) (rs : List (Root α)) (B : Nat)
    (cap : ∀ b : Branch rs, population (total xs w (fun x => b.value x)) ≤ B) :
    population (total xs w (fun x => actual x rs)) ≤ 2 ^ rs.length * B := by
  induction rs generalizing w with
  | nil => simpa [actual, Branch.value] using cap Branch.nil
  | cons r rs ih =>
    have yes := ih (fun x => w x * r.free x) (by
      intro b; rw [expose_branch]; exact cap (.select r b))
    have no := ih (fun x => w x * r.bare) (by
      intro b; rw [expose_branch]; exact cap (.forbid r b))
    rw [split_root]
    have h := population_add_le
      (2 ^ r.weight * total xs (fun x => w x * r.bare) (fun x => actual x rs))
      (total xs (fun x => w x * r.free x) (fun x => actual x rs))
    rw [population_scale] at h
    simp only [List.length_cons, Nat.pow_succ]
    rw [show 2 ^ rs.length * 2 * B = 2 * (2 ^ rs.length * B) by ac_rfl]
    omega

/-- Proper-prefix clipping for any number of missing roots. The smaller-branch
hypothesis is used only when the relaxed binade forces its branch-specific
threshold. No monotone increase of prefix masses is assumed. -/
theorem missing_root_clip (xs : List α) (w : α → Nat) (rs : List (Root α)) (K B : Nat)
    (smaller : ∀ b : Branch rs,
      K ≤ 4 ^ b.skipped * total xs w (fun x => b.value x) →
      population (total xs w (fun x => b.value x)) ≤ B)
    (violates : 2 ^ rs.length * B < population (total xs w (fun x => actual x rs))) :
    total xs w (fun x => relaxed x rs) < K := by
  apply Nat.lt_of_not_ge
  intro hk
  apply (Nat.not_le_of_gt violates)
  apply branch_population_budget
  exact fun b => smaller b (Nat.le_trans hk (missing_root_bound xs w b))

def Branch.allOff : (rs : List (Root α)) → Branch rs
  | [] => .nil
  | r :: rs => .forbid r (allOff rs)

@[simp] theorem Branch.allOff_skipped (rs : List (Root α)) :
    (Branch.allOff rs).skipped = rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [Branch.allOff, Branch.skipped, ih]

private theorem Child.den_le (c : Child α) (x : α) : c.den ≤ c.free x :=
  Nat.le_add_right _ _

theorem Branch.allOff_le {rs : List (Root α)} (b : Branch rs) (x : α) :
    (Branch.allOff rs).value x ≤ b.value x := by
  induction b with
  | nil => exact Nat.le_refl _
  | forbid r b ih => exact Nat.mul_le_mul_left _ ih
  | select r b ih =>
    exact Nat.mul_le_mul (Nat.mul_le_mul (r.left.den_le x) (r.right.den_le x)) ih

private theorem total_mono (xs : List α) (w f g : α → Nat) (hf : ∀ x, f x ≤ g x) :
    total xs w f ≤ total xs w g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_left (w x) (hf x)) ih

private theorem four_pow (u : Nat) : 4^u = 2^(2*u) := by rw [Nat.pow_mul]

private theorem forced_level {scale v u k : Nat} (h0 : scale ≤ v)
    (h : scale * 2^k ≤ 4^u * v) : scale * 2^(k - 2*u) ≤ v := by
  by_cases hu : 2*u ≤ k
  · have he : 2*u + (k - 2*u) = k := by omega
    have fac : scale * 2^k = 4^u * (scale * 2^(k - 2*u)) := calc
      _ = scale * (2^(2*u) * 2^(k - 2*u)) := by rw [← Nat.pow_add, he]
      _ = _ := by rw [four_pow]; ac_rfl
    rw [fac] at h
    exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide))
  · have he : k - 2*u = 0 := by omega
    simpa [he] using h0

/-- Manuscript binade and position budgets. With t missing roots, n₀ counts
all positions outside their t triples; a branch forbidding u roots has
n₀+2(t-u) remaining positions. All numerators except the true full numerator
are scaled by the same positive denominator. The lower/upper bounds on the
all-forbidden branch express the empty choice and the crude unmarked count.
The induction hypothesis for each smaller represented graph is explicit. -/
theorem missing_root_binade_clip (xs : List α) (w : α → Nat) (rs : List (Root α))
    (scale k n₀ : Nat) (hs : 0 < scale)
    (hmin : scale ≤ total xs w (fun x => (Branch.allOff rs).value x))
    (hmax : total xs w (fun x => (Branch.allOff rs).value x) ≤ scale * 2^n₀)
    (smaller : ∀ (b : Branch rs) (j : Nat),
      scale * 2^j ≤ total xs w (fun x => b.value x) →
      population (total xs w (fun x => b.value x)) ≤ 2^(n₀ + 2*(rs.length - b.skipped) - j))
    (violates : 2^(n₀ + 3*rs.length - k) < population (total xs w (fun x => actual x rs))) :
    total xs w (fun x => relaxed x rs) < scale * 2^k := by
  apply Nat.lt_of_not_ge
  intro hk
  have off := missing_root_bound xs w (Branch.allOff rs)
  rw [Branch.allOff_skipped] at off
  have hpow : scale * 2^k ≤ scale * 2^(n₀ + 2*rs.length) := calc
    _ ≤ _ := Nat.le_trans hk off
    _ ≤ 4^rs.length * (scale * 2^n₀) := Nat.mul_le_mul_left _ hmax
    _ = _ := by rw [four_pow, Nat.pow_add]; ac_rfl
  have hk' : k ≤ n₀ + 2*rs.length := by
    have hp := Nat.le_of_mul_le_mul_left hpow hs
    apply Nat.le_of_not_gt
    intro h
    exact (Nat.not_lt_of_ge hp) (Nat.pow_lt_pow_right (by decide : 1 < 2) h)
  have caps (b : Branch rs) :
      population (total xs w (fun x => b.value x)) ≤ 2^(n₀ + 2*rs.length - k) := by
    have h0 := Nat.le_trans hmin
      (total_mono xs w (fun x => (Branch.allOff rs).value x) (fun x => b.value x) b.allOff_le)
    have hj := forced_level h0 (Nat.le_trans hk (missing_root_bound xs w b))
    have hu := b.skipped_le
    exact Nat.le_trans (smaller b _ hj) (Nat.pow_le_pow_right (by decide) (by omega))
  have full := branch_population_budget xs w rs _ caps
  rw [←Nat.pow_add] at full
  have he : rs.length + (n₀ + 2*rs.length - k) = n₀ + 3*rs.length - k := by omega
  rw [he] at full
  omega

end KS.MarkedBranches
