import Std

namespace KS.Rectangle

/-! Integer forms of the two escape inequalities in the star-chain rectangle.
The hypotheses of `finite_rectangle` are the consequences of the analytic
estimates, after exponentiation and clearing denominators. -/

private theorem polynomial_step {a b : Nat} (h : 8*b ≤ a) : (a+b)^20 ≤ 16*a^20 := by
  have h₁ : 8*(a+b) ≤ 9*a := by omega
  have h₂ := Nat.pow_le_pow_left h₁ 20
  simp only [Nat.mul_pow] at h₂
  have h₃ : (9:Nat)^20 ≤ 8^20*16 := by decide
  have h₄ := Nat.mul_le_mul_right (a^20) h₃
  apply (Nat.mul_le_mul_left_iff (by decide : 0 < 8^20)).mp
  exact Nat.le_trans h₂ (by simpa only [Nat.mul_assoc] using h₄)

private theorem many_from_32 (k : Nat) :
    (2+3*(32+k))^20 < 2^(4*(32+k)+5) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h := polynomial_step (a := 2+3*(32+k)) (b := 3) (by omega)
    have grow := Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_left ih (by decide : 0 < 16))
    rw [show 2+3*(32+(k+1)) = (2+3*(32+k))+3 by omega,
      show 4*(32+(k+1))+5 = (4*(32+k)+5)+4 by omega, Nat.pow_add,
      Nat.mul_comm (2^(4*(32+k)+5)) (2^4)]
    exact grow

private theorem one_from_32 (k : Nat) :
    2^27*(1+(32+k))^20 < 2^(4*(32+k)) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h := polynomial_step (a := 1+(32+k)) (b := 1) (by omega)
    have hh := Nat.mul_le_mul_left (2^27) h
    rw [Nat.mul_left_comm (2^27) 16] at hh
    have grow := Nat.lt_of_le_of_lt hh (Nat.mul_lt_mul_of_pos_left ih (by decide : 0 < 16))
    rw [show 1+(32+(k+1)) = (1+(32+k))+1 by omega,
      show 4*(32+(k+1)) = 4*(32+k)+4 by omega, Nat.pow_add,
      Nat.mul_comm (2^(4*(32+k))) (2^4)]
    exact grow

/-- The reverse of the strict escape test for at least two light labels. -/
theorem many_escape_fails (t : Nat) (ht : 32 ≤ t) : (2+3*t)^20 < 2^(4*t+5) := by
  simpa only [show 32+(t-32) = t by omega] using many_from_32 (t-32)

/-- The reverse of the strict escape test for one light label. -/
theorem one_escape_fails (r : Nat) (hr : 32 ≤ r) : 2^27*(1+r)^20 < 2^(4*r) := by
  simpa only [show 32+(r-32) = r by omega] using one_from_32 (r-32)

/-- The two exponentiated escape tests and the rational upper bound for C
force the search into the stated rectangle. -/
theorem finite_rectangle {r k c : Nat} (hk : 1 ≤ k)
    (hc : 20*c ≤ 16*r+12*k+15)
    (one : k=1 → 2^(4*r) < 2^27*(1+r)^20)
    (many : 2≤k → 2^(4*(r+2*k)+5) < (2+3*(r+2*k))^20) :
    r ≤ 31 ∧ k ≤ 15 ∧ c ≤ 26 := by
  by_cases e : k=1
  · have limit : r < 32 := by
      apply Nat.lt_of_not_ge
      intro h
      exact Nat.lt_asymm (one e) (one_escape_fails r h)
    omega
  · have limit : r+2*k < 32 := by
      apply Nat.lt_of_not_ge
      intro h
      exact Nat.lt_asymm (many (by omega)) (many_escape_fails (r+2*k) h)
    omega

end KS.Rectangle
