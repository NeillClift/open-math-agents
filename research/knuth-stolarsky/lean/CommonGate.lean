import Endpoint
import StarPaths

/-! An end-to-end subclass of the star argument. If every proper jump crosses a
common gate, the minor summand of each such jump is a power of two. The binary
method's construction length is then a lower bound for the length of the given
construction. All logarithms and lengths in the conclusion are the site's. -/

namespace KS.CommonGate
open Propagation StarPaths

private theorem pop_one : population 1 = 1 := by simp [population_step 1]

/-- Adding a single bit at or below the current leading bit costs at most one
unit of floor-logarithm plus population, even when the addition changes binade. -/
theorem add_power (x e : ℕ) (hx : 2^e ≤ x) :
    Nat.log 2 (x+2^e) + population (x+2^e) ≤ Nat.log 2 x + population x + 1 := by
  let l := Nat.log 2 x
  let k := 2^l
  have p : 0 < 2^e := by positivity
  have low : k ≤ x := Nat.pow_log_le_self _ (by omega)
  have high : x < k+k := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
    simpa [k,l,pow_succ,Nat.mul_two] using h
  have unit : 2^e ≤ k :=
    Nat.pow_le_pow_right (by decide) (Nat.le_log_of_pow_le (by decide) hx)
  have one : population (2^e) = 1 := by simpa [pop_one] using population_scale e 1
  by_cases stays : x+2^e < k+k
  · have hl : Nat.log 2 (x+2^e) ≤ l := by
      have top : x+2^e < 2^(l+1) := by simpa [pow_succ,Nat.mul_two,k] using stays
      have := Nat.log_lt_of_lt_pow (by omega : x+2^e ≠ 0) top
      omega
    have := population_add_le x (2^e)
    dsimp [l] at hl
    omega
  · let u := x-k
    let v := x+2^e-(k+k)
    have hu : u < 2^l := by change x-k < k; omega
    have hv : v < 2^l := by change x+2^e-(k+k) < k; omega
    have hun : x = 2^l + u := by change x = k + (x-k); omega
    have huv : u+2^e = 2^l + v := by change (x-k)+2^e = k+(x+2^e-(k+k)); omega
    have hsum : x+2^e = 2^(l+1) + v := by
      rw [pow_succ,Nat.mul_two]
      change x+2^e = k+k+(x+2^e-(k+k)); omega
    have hv' : v < 2^(l+1) := by rw [pow_succ,Nat.mul_two]; omega
    have hpop := population_add_le u (2^e)
    rw [huv,population_leading _ _ hv,one] at hpop
    have xp : population x = population u + 1 := by rw [hun, population_leading _ _ hu]
    have yp : population (x+2^e) = population v + 1 := by rw [hsum, population_leading _ _ hv']
    have yl : Nat.log 2 (x+2^e) = l+1 :=
      Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ (2:ℕ) (l+1),Nat.mul_two]; omega)
    change _ ≤ l + population x + 1
    omega

private theorem linear_bits (t : ℕ) : t+1 ≤ 2^t := by
  induction t with
  | zero => decide
  | succ t ih => rw [pow_succ]; omega

/-- The crossing hypothesis is on labelled proper jump intervals [p(i),i].
Pure doublings impose no restriction on the common gate. -/
theorem common_gate_KS {p : Parents} {a : ℕ → ℕ} {n g : ℕ} (chain : Realizes p a n)
    (gate : ∀ i < n, (p i).val < i → (p i).val ≤ g ∧ g ≤ i) :
    Nat.log 2 (a n) + Nat.clog 2 (Nat.digits 2 (a n)).sum ≤ n := by
  have step : ∀ i < n, a i ≤ a (i+1) := fun i h => by rw [chain.2 i h]; omega
  have mono : ∀ j ≤ n, ∀ i ≤ j, a i ≤ a j := by
    intro j
    induction j with
    | zero =>
      intro _ i hi
      rw [show i = 0 from by omega]
    | succ j ih =>
      intro hj i hi
      by_cases he : i = j+1
      · rw [he]
      · exact (ih (by omega) i (by omega)).trans (step j (by omega))
  have pure : ∀ i ≤ n, i ≤ g → a i = 2^i := by
    intro i
    induction i with
    | zero => simp [chain.1]
    | succ i ih =>
      intro hi hg
      have lt := (p i).isLt
      have eq : (p i).val = i := by
        by_contra h
        have := (gate i (by omega) (by omega)).2
        omega
      rw [chain.2 i (by omega),eq,ih (by omega) (by omega),pow_succ,Nat.mul_two]
  have all : ∀ i ≤ n, Nat.log 2 (a i) + population (a i) ≤ i+1 := by
    intro i
    induction i with
    | zero => simp [chain.1,pop_one]
    | succ i ih =>
      intro hi
      have prev := ih (by omega)
      have lt := (p i).isLt
      by_cases eq : (p i).val = i
      · have pos := mono i (by omega) 0 (by omega)
        rw [chain.1] at pos
        have pd := population_scale 1 (a i)
        simp only [pow_one,Nat.mul_comm 2 (a i)] at pd
        rw [chain.2 i (by omega),eq,← Nat.mul_two, Nat.log_mul_base (by decide) (by omega),pd]
        omega
      · have small := (gate i (by omega) (by omega)).1
        have ep := pure (p i).val (by omega) small
        have le := mono i (by omega) (p i).val (by omega)
        rw [ep] at le
        have pop := add_power (a i) (p i).val le
        rw [chain.2 i (by omega),ep]
        omega
  rw [Endpoint.digit_sum_eq_population]
  have bound := all n (by omega)
  have ap : 0 < a n := by have := mono n (by omega) 0 (by omega); rw [chain.1] at this; omega
  have weight : population (a n) ≠ 0 := by
    let l := Nat.log 2 (a n)
    have lo := Nat.pow_log_le_self 2 (by omega : a n ≠ 0)
    have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (a n)
    have eq : a n = 2^l + (a n-2^l) := by dsimp [l]; omega
    have top : a n-2^l < 2^l := by
      have hh : a n < 2^l+2^l := by simpa [pow_succ,Nat.mul_two,l] using hi
      omega
    have lead := population_leading l (a n-2^l) top
    rw [←eq] at lead
    omega
  have ub : population (a n) ≤ 2^(population (a n)-1) := by
    have := linear_bits (population (a n)-1)
    omega
  have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 ub
  omega
/-- For intervals on a line, the pairwise formulation needs no distinguished
gate as input. Choose the earliest ending proper jump. -/
theorem pairwise_KS {p : Parents} {a : ℕ → ℕ} {n : ℕ} (chain : Realizes p a n)
    (meet : ∀ i < n, ∀ j < i, (p i).val < i → (p j).val < j → (p i).val ≤ j) :
    Nat.log 2 (a n) + Nat.clog 2 (Nat.digits 2 (a n)).sum ≤ n := by
  classical
  by_cases someJump : ∃ i, i < n ∧ (p i).val < i
  · let g := Nat.find someJump
    have h : g < n ∧ (p g).val < g := Nat.find_spec someJump
    apply common_gate_KS (g := g) chain
    intro i hi hj
    have order : g ≤ i := Nat.find_min' someJump ⟨hi,hj⟩
    refine ⟨?_,order⟩
    by_cases eq : i = g
    · omega
    · exact meet i hi g (by omega) hj h.2
  · apply common_gate_KS (g := 0) chain
    intro i hi hj
    exact (someJump ⟨i,hi,hj⟩).elim

end KS.CommonGate
