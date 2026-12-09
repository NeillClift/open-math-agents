import Std

/-!
# Dyadic arithmetic at the end of a marked interval prefix

The terminal excess estimate and the last-two-shift argument in
`star/proof.md`, using natural numerators on a common power-of-two scale.
No monotonicity of marked prefix masses is assumed.
-/

namespace KS.Propagation

/-- Binary population, recursively reading the lowest bit. -/
def population (n : Nat) : Nat :=
  if h : n = 0 then 0 else population (n / 2) + n % 2
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

@[simp] theorem population_zero : population 0 = 0 := by
  rw [population]
  simp

theorem population_step (n : Nat) :
    population n = population (n / 2) + n % 2 := by
  by_cases h : n = 0
  · simp [h]
  · conv => lhs; rw [population]
    simp [h]

/-- In width `e`, reaching population `e` requires *all* bits to be set.
The strict alternative is essential at the last positive position. -/
theorem population_width (e : Nat) :
    (∀ n, n < 2 ^ e → population n ≤ e) ∧
    (∀ n, n + 1 < 2 ^ e → population n < e) := by
  induction e with
  | zero =>
    constructor
    · intro n h
      have : n = 0 := by simpa using h
      simp [this]
    · intro n h
      simp at h
  | succ e ih =>
    constructor
    · intro n h
      rw [Nat.pow_succ] at h
      have hw := ih.1 (n / 2) (by omega)
      rw [population_step n]
      omega
    · intro n h
      rw [Nat.pow_succ] at h
      rw [population_step n]
      by_cases he : n % 2 = 0
      · have hw := ih.1 (n / 2) (by omega)
        omega
      · have hw := ih.2 (n / 2) (by omega)
        omega

/-- The minimum integer with a given population consists of consecutive ones.
This form also bounds the population of a numerator bounded by any integer. -/
theorem ones_lower_bound (n : Nat) : 2 ^ population n ≤ n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · simp [h]
    · have step := ih (n / 2) (Nat.div_lt_self (by omega) (by decide))
      rw [population_step n]
      by_cases low : n % 2 = 0
      · rw [low, Nat.add_zero]
        omega
      · have low' : n % 2 = 1 := by omega
        rw [low', Nat.pow_succ]
        omega

private theorem weight_with_carry (s : Nat) :
    ∀ a b c : Nat, c ≤ 1 → a + b + c = s →
    population s ≤ population a + population b + c := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro a b c hc hs
    by_cases small : s ≤ 1
    · have atMostOne : ∀ x, x ≤ 1 → population x = x := by
        intro x hx
        by_cases h : x = 0
        · simp [h]
        · have : x = 1 := by omega
          simp [this, population_step 1]
      rw [atMostOne s small, atMostOne a (by omega), atMostOne b (by omega)]
      omega
    · let carry := (a % 2 + b % 2 + c) / 2
      have carryBit : carry ≤ 1 := by dsimp [carry]; omega
      have split : a / 2 + b / 2 + carry = s / 2 := by dsimp [carry]; omega
      have halved := ih (s / 2) (by omega) (a / 2) (b / 2) carry carryBit split
      have low : s % 2 + carry ≤ a % 2 + b % 2 + c := by dsimp [carry]; omega
      have sa := population_step a
      have sb := population_step b
      have ss := population_step s
      omega

/-- Population is subadditive, including when addition propagates many carries. -/
theorem population_add_le (a b : Nat) :
    population (a+b) ≤ population a + population b := by
  simpa using weight_with_carry (a+b) a b 0 (by decide) (by simp)


/-- A higher isolated leading bit contributes one, including at width zero. -/
theorem population_leading (k n : Nat) (h : n < 2 ^ k) :
    population (2 ^ k + n) = population n + 1 := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    subst n
    simp [population_step 1]
  | succ k ih =>
    rw [Nat.pow_succ] at h ⊢
    have hd : (2 ^ k * 2 + n) / 2 = 2 ^ k + n / 2 := by omega
    have hm : (2 ^ k * 2 + n) % 2 = n % 2 := by omega
    conv => lhs; rw [population_step, hd, hm, ih (n / 2) (by omega)]
    conv => rhs; rw [population_step n]
    omega

/-- Clearing a dyadic denominator has no effect on population. -/
theorem population_scale (s n : Nat) :
    population (2 ^ s * n) = population n := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.pow_succ]
    have he : 2 ^ s * 2 * n = 2 * (2 ^ s * n) := by
      simp [Nat.mul_comm, Nat.mul_left_comm]
    rw [he, population_step]
    simpa using ih

/-- Terminal excess on a common integer lattice. `whole` is the scaled final
mass, `2^lead` its binade threshold, and `linkCap` is the scaled proper prefix
with its unshared free anchors stripped. The last displayed inequality in
the manuscript bounds the excess by `linkCap - 1`. -/
theorem terminal_population {whole lead E linkCap : Nat}
    (enters : 2 ^ lead ≤ whole) (sameBinade : whole < 2 ^ lead + 2 ^ lead)
    (excess : whole + 1 ≤ 2 ^ lead + linkCap)
    (proper : linkCap < 2 ^ E) :
    population whole ≤ E := by
  let tail := whole - 2 ^ lead
  have join : 2 ^ lead + tail = whole := by dsimp [tail]; omega
  have width : tail < 2 ^ lead := by dsimp [tail]; omega
  have strict : tail + 1 < 2 ^ E := by dsimp [tail]; omega
  have ht := (population_width E).2 tail strict
  have hb := population_leading lead tail width
  rw [join] at hb
  omega

/-- This form takes the actual two-branch estimates. `omitted` is the scaled
true branch omitting the last positive and may be smaller than the earlier
relaxed mass. `selected` already includes that positive's activity. -/
theorem terminal_branches {whole omitted selected lead E linkCap : Nat}
    (sum : whole = omitted + selected)
    (enters : 2 ^ lead ≤ whole) (sameBinade : whole < 2 ^ lead + 2 ^ lead)
    (deficit : omitted < 2 ^ lead) (link : selected ≤ linkCap)
    (proper : linkCap < 2 ^ E) :
    population whole ≤ E :=
  terminal_population enters sameBinade (by omega) proper

/-- The common-anchor last-pair bound with denominators cleared.
If the first shift exceeds the prefix exponent, `2*grid ≤ d*a`.
Here `d` is the common-anchor denominator, hence `d ≤ 4`. -/
private theorem pair_too_light {grid a b d : Nat}
    (gridPos : 0 < grid) (ordered : a ≤ b) (shared : d ≤ 4)
    (shift : 2 * grid ≤ d * a) :
    (grid - 1) * (a + b + 1) < d * a * b := by
  have hd := Nat.mul_le_mul_right a shared
  have hgrid : grid ≤ 2 * b := by omega
  have small := Nat.mul_le_mul_left (grid-1) (show a+b+1 ≤ 2*b+1 by omega)
  have large := Nat.mul_le_mul_right b shift
  have hg : grid - 1 + 1 = grid := by omega
  have expand : (grid-1) * (2*b) + 2*b = grid * (2*b) := by
    calc
      _ = (grid-1+1) * (2*b) := by simp [Nat.add_mul]
      _ = _ := by rw [hg]
  have rearrange : grid * (2*b) = 2*grid*b := by
    simp [Nat.mul_comm, Nat.mul_left_comm]
  have hs : (grid-1) * (2*b+1) = (grid-1) * (2*b) + (grid-1) := by
    rw [Nat.mul_add, Nat.mul_one]
  omega

/-- If the last pair can bridge the proper-prefix deficit, its earlier
shift is at most the prefix exponent E. These are the raw exponents plus
private anchor counts `a ≤ b` and the shared anchor count `d ≤ 2`. -/
theorem last_two_shift {E a b d : Nat} (order : a ≤ b) (shared : d ≤ 2)
    (reaches :
      2^E * (2^d * 2^a * 2^b) ≤
      (2^E - 1) * (2^d * 2^a * 2^b + (2^a + 2^b + 1))) :
    a + d ≤ E := by
  by_cases h : a + d ≤ E
  · exact h
  exfalso
  have hE : E+1 ≤ d+a := by omega
  have hshift := Nat.pow_le_pow_right (by decide : 0 < 2) hE
  rw [Nat.pow_succ, Nat.pow_add] at hshift
  have ord := Nat.pow_le_pow_right (by decide : 0 < 2) order
  have dsmall : 2^d ≤ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) shared
  have hp : 0 < 2 ^ E := Nat.pow_pos (by decide) 
  have tooSmall := pair_too_light hp ord dsmall (by omega)
  let base := 2^d * 2^a * 2^b
  have hg : 2^E - 1 + 1 = 2^E := by omega
  have expand : (2^E-1) * base + base = 2^E * base := by
    calc
      _ = (2^E-1+1) * base := by simp [Nat.add_mul]
      _ = _ := by rw [hg]
  change 2^E * base ≤ (2^E-1) * (base + _) at reaches
  rw [Nat.mul_add] at reaches
  change _ < base at tooSmall
  omega

/-- Multiplying the dyadic factors at exponents E, 2E, 4E, ... reduces to
this natural-number product with base K=2^E. -/
def geometricNumerator (K : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 => geometricNumerator K j * (K^(2^j) + 1)

/-- The strict unit of deficit remains after any finite geometric tail. -/
theorem geometric_deficit {K : Nat} (positive : 0 < K) (j : Nat) :
    (K-1) * geometricNumerator K j + 1 = K^(2^j) := by
  induction j with
  | zero => simp [geometricNumerator]; omega
  | succ j ih =>
    rw [geometricNumerator, ← Nat.mul_assoc, Nat.pow_succ 2 j, Nat.pow_mul]
    rw [← ih]
    simp [Nat.pow_succ, Nat.add_mul, Nat.mul_add]
    omega

/-- The final shift replaces the factor at E+1 by a factor at E. The
denominators are 2K and L; in the proof L≥4K and K≥1. -/
theorem final_factor_bound {K L : Nat} (enough : 2*K+1 ≤ L) :
    (2*K+1)*(L+1) ≤ 2*L*(K+1) := by
  have eq : 2*K*L = 2*L*K := by simp [Nat.mul_comm, Nat.mul_left_comm]
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
  omega

private theorem threshold_room {E : Nat} (start : 6 ≤ E) (n : Nat) :
    4*(n+2)+3 ≤ 2^(n+1)*E := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    have grow : 2^(n+1+1)*E = 2*(2^(n+1)*E) := by
      rw [Nat.pow_succ 2 (n+1)]
      simp [Nat.mul_comm, Nat.mul_left_comm]
    omega

/-- Numerical portion of the inversion argument, at position h=n+2.
If some h smallest shifts meet their threshold, replacing them by the first
h chronological shifts costs at most 2h. A strictly better later shift implies
that the next chronological shift is at most the current one plus four.
Under these two estimates an earlier prefix or the next prefix must work. -/
theorem displaced_prefix_step {E n prev current next : Nat} (start : 6 ≤ E)
    (previousFails : 2^(n+1)*E < E+prev)
    (displaced : E+prev+current ≤ 2^(n+2)*E + 2*(n+2))
    (nextBound : next ≤ current+4) :
    E+prev+current+next ≤ 2^(n+3)*E := by
  have room := threshold_room start n
  have double (j : Nat) : 2^(j+1)*E = 2*(2^j*E) := by
    rw [Nat.pow_succ]
    simp [Nat.mul_left_comm, Nat.mul_comm]
  have d1 := double (n+1)
  have d2 := double (n+2)
  rw [d1] at displaced
  rw [d2, d1]
  omega

/-- The h=1 endpoint in the same displacement argument. -/
theorem displaced_prefix_first {E first second : Nat} (start : 6 ≤ E)
    (short : first ≤ E+2) (nextBound : second ≤ first+2) :
    E+first+second ≤ 4*E := by omega


/-- Sum of the first n values of an infinite sequence, with 0-based indices. -/
def prefixSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => prefixSum f n + f n

private theorem sum_le_uniform {f : Nat → Nat} (n cap : Nat)
    (each : ∀ i, i < n → f i ≤ cap) : prefixSum f n ≤ n*cap := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    have before := ih (fun i hi => each i (by omega))
    have last := each n (by omega)
    simp only [prefixSum, Nat.succ_mul]
    omega

private theorem threshold_lower {E : Nat} (large : 6 ≤ E) (n : Nat) :
    E+(n+2)*(E+(n+2))+2*(n+1) ≤ 2^(n+2)*E := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    have powStep : 2^(n+2+1)*E = 2*(2^(n+2)*E) := by
      rw [Nat.pow_succ]; simp [Nat.mul_comm, Nat.mul_left_comm]
    have delta : E+(n+1+2)*(E+(n+1+2))+2*(n+1+1) =
        (E+(n+2)*(E+(n+2))+2*(n+1)) + E+2*n+7 := by grind
    have room : E+2*n+7 ≤ E+(n+2)*(E+(n+2))+2*(n+1) := by
      have hf := Nat.mul_le_mul (show 2 ≤ n+2 by omega) (show 6 ≤ E+(n+2) by omega)
      omega
    change E+(n+1+2)*(E+(n+1+2))+2*(n+1+1) ≤ 2^(n+2+1)*E
    rw [delta, powStep]
    omega

/-- The inversion bound from raw weights plus at most two fresh anchors.
A failure of every chronological advance forces the individual late shifts
up by at least one additional bit per index. No sorting is required. -/
private theorem later_shift_lower {E q : Nat} (s : Nat → Nat) (large : 6 ≤ E)
    (inversion : ∀ i j, i < j → j ≤ q → s i ≤ s j + 2)
    (fails : ∀ h, 0 < h → h ≤ q → 2^h * E < E + prefixSum s h)
    (n : Nat) (inside : n+2 ≤ q) :
    E+(n+2)+1 ≤ s (n+1) := by
  have pref := sum_le_uniform (f := s) (n+1) (s (n+1)+2)
    (fun i hi => inversion i (n+1) hi (by omega))
  have lo := threshold_lower large n
  have hi := fails (n+2) (by omega) inside
  change 2^(n+2)*E < E+(prefixSum s (n+1)+s (n+1)) at hi
  by_cases enough : E+(n+2)+1 ≤ s (n+1)
  · exact enough
  have weak : s (n+1) ≤ E + (n+2) := by omega
  have m := Nat.mul_le_mul_left (n+1) (show s (n+1)+2 ≤ E+(n+2)+2 by omega)
  have ident : (n+1)*(E+(n+2)+2) + (E+(n+2)) =
      (n+2)*(E+(n+2)) + 2*(n+1) := by grind
  omega

/-- Activity 2^-s on the common integer scale 2^B; use B≥s. -/
def units (B s : Nat) : Nat := 2^(B-s)

private theorem units_antitone {B i j : Nat} (h : i ≤ j) :
    units B j ≤ units B i :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

private theorem units_double {B i : Nat} (h : i < B) :
    units B i = 2 * units B (i+1) := by
  have eq : B-i = (B-(i+1))+1 := by omega
  simp [units, eq, Nat.pow_succ, Nat.mul_comm]

private theorem short_activity_sum {E B : Nat} (s : Nat → Nat) (n : Nat)
    (width : E+(n+1)+1 ≤ B) (first : E+1 ≤ s 0)
    (later : ∀ j, j < n → E+(j+2)+1 ≤ s (j+1)) :
    prefixSum (fun i => units B (s i)) (n+1) + units B (E+(n+1)+1) ≤
    units B (E+1) + units B (E+2) := by
  induction n with
  | zero =>
    simp only [prefixSum, Nat.zero_add]
    exact Nat.add_le_add_right (units_antitone first) _
  | succ n ih =>
    have before := ih (by omega) (fun j hj => later j (by omega))
    have part := units_antitone (B:=B) (later n (by omega))
    have half := units_double (B:=B) (i:=E+(n+1)+1) (by omega)
    have ix : E+(n+1)+1+1 = E+(n+2)+1 := by omega
    rw [ix] at half
    change prefixSum _ (n+1) + units B (s (n+1)) + units B (E+(n+2)+1) ≤ _
    omega

/-- If ≥3 positives remain, reaching the binade from a proper-prefix deficit
of 2^-E forces a chronological advance. There are q+1 remaining positions:
the first q are eligible advances, and the last one is reserved for the
terminal bound. `reaches` is the sum-of-activities budget on a common lattice. -/
theorem multi_shift_advance {E B q : Nat} (s : Nat → Nat) (large : 6 ≤ E)
    (many : 2 ≤ q) (width : E+q+1 ≤ B)
    (inversion : ∀ i j, i < j → j ≤ q → s i ≤ s j + 2)
    (reaches : units B E ≤ prefixSum (fun i => units B (s i)) (q+1)) :
    ∃ h, 0 < h ∧ h ≤ q ∧ E + prefixSum s h ≤ 2^h * E := by
  by_cases good : ∃ h, 0 < h ∧ h ≤ q ∧ E + prefixSum s h ≤ 2^h * E
  · exact good
  exfalso
  have fails (h : Nat) (pos : 0 < h) (end_ : h ≤ q) :
      2^h * E < E + prefixSum s h := by
    by_cases ok : E + prefixSum s h ≤ 2^h * E
    · exact False.elim (good ⟨h,pos,end_,ok⟩)
    omega
  have first := fails 1 (by decide) (by omega)
  simp [prefixSum] at first
  have lastLarge : E+2 ≤ s q := by
    have f := inversion 0 q (by omega) (by omega)
    have g := inversion 1 q (by omega) (by omega)
    have bad := fails 2 (by decide) many
    simp [prefixSum] at bad
    omega
  have lastCap := units_antitone (B:=B) lastLarge
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  have sum := short_activity_sum (E:=E) (B:=B) s n width (by omega)
    (fun j hj => later_shift_lower s large inversion fails j (by omega))
  have halfE := units_double (B:=B) (i:=E) (by omega)
  have quarter := units_double (B:=B) (i:=E+1) (by omega)
  change units B (E+1) = 2 * units B (E+2) at quarter
  change units B (s (n+1)) ≤ units B (E+2) at lastCap
  have spare : 0 < units B (E+(n+1)+1) := Nat.pow_pos (by decide)
  change units B E ≤ prefixSum _ (n+1) + units B (s (n+1)) at reaches
  omega


private theorem units_recover {B i : Nat} (h : i ≤ B) :
    units B i * 2^i = 2^B := by
  unfold units
  rw [← Nat.pow_add, show B-i+i = B by omega]

private theorem increment_cap {m next B w : Nat} (fits : w ≤ B)
    (below : m ≤ 2^B) (factor : next * 2^w ≤ m * (2^w+1)) :
    next ≤ m + units B w := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^w from Nat.pow_pos (by decide))
  rw [Nat.add_mul, units_recover fits]
  rw [Nat.mul_add, Nat.mul_one] at factor
  omega

private theorem total_increment (mass add : Nat → Nat) (n : Nat)
    (step : ∀ i, i < n → mass (i+1) ≤ mass i + add i) :
    mass n ≤ mass 0 + prefixSum add n := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    have prev := ih (fun i hi => step i (by omega))
    have top := step n (by omega)
    simp only [prefixSum]
    omega

/-- The proper-prefix lemma bounds every intermediate mass by the threshold.
Thus each one-step product estimate gives an absolute increment budget even
when the actual mass decreases, and summing gives the deficit inequality. -/
theorem multi_shift_from_prefix_masses {E B q : Nat} (s mass : Nat → Nat)
    (large : 6 ≤ E) (many : 2 ≤ q) (width : E+q+1 ≤ B)
    (fits : ∀ i, i ≤ q → s i ≤ B)
    (inversion : ∀ i j, i < j → j ≤ q → s i ≤ s j + 2)
    (deficit : mass 0 + units B E ≤ 2^B)
    (proper : ∀ i, i ≤ q → mass i ≤ 2^B)
    (step : ∀ i, i ≤ q → mass (i+1) * 2^(s i) ≤ mass i * (2^(s i)+1))
    (enters : 2^B ≤ mass (q+1)) :
    ∃ h, 0 < h ∧ h ≤ q ∧ E + prefixSum s h ≤ 2^h * E := by
  apply multi_shift_advance s large many width inversion
  have allSteps := total_increment mass (fun i => units B (s i)) (q+1)
    (fun i hi => increment_cap (fits i (by omega)) (proper i (by omega)) (step i (by omega)))
  omega

/-- Cancel the common dyadic scale from the final pair's joint estimate. -/
private theorem unscale_reaches {B E m whole base extra : Nat} (width : E ≤ B)
    (deficit : m + units B E ≤ 2^B) (enters : 2^B ≤ whole)
    (joint : whole*base ≤ m*(base+extra)) :
    2^E * base ≤ (2^E-1) * (base+extra) := by
  let unit := units B E
  have pos : 0 < unit := Nat.pow_pos (by decide)
  have expand : unit * 2^E = 2^B := units_recover width
  have gridPos : 0 < 2^E := Nat.pow_pos (by decide)
  have recover : unit*(2^E-1)+unit = 2^B := by
    calc
      _ = unit*(2^E-1+1) := by simp [Nat.mul_add]
      _ = _ := by rw [show 2^E-1+1 = 2^E by omega]; exact expand
  change m + unit ≤ 2^B at deficit
  have pay : m ≤ unit*(2^E-1) := by omega
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    unit*(2^E*base) = 2^B*base := by rw [← Nat.mul_assoc, expand]
    _ ≤ whole*base := Nat.mul_le_mul_right _ enters
    _ ≤ m*(base+extra) := joint
    _ ≤ (unit*(2^E-1))*(base+extra) := Nat.mul_le_mul_right _ pay
    _ = unit*((2^E-1)*(base+extra)) := Nat.mul_assoc _ _ _


/-- Iterate variable-length advances up to the penultimate prefix. The number
of heavy positions and the lengths of the individual advances are unrestricted. -/
theorem propagate_exponent (exp : Nat → Nat) (t last : Nat) (range : t ≤ last)
    (advance : ∀ i, t ≤ i → i < last → ∃ j, i < j ∧ j ≤ last ∧
      exp j ≤ 2^(j-i) * exp i) :
    exp last ≤ 2^(last-t) * exp t := by
  by_cases done_ : t = last
  · simp [done_]
  obtain ⟨j, forward, beforeLast, growth⟩ := advance t (by omega) (by omega)
  have rest := propagate_exponent exp j last beforeLast
    (fun i start finish => advance i (by omega) finish)
  calc
    exp last ≤ 2^(last-j) * exp j := rest
    _ ≤ 2^(last-j) * (2^(j-t) * exp t) := Nat.mul_le_mul_left _ growth
    _ = 2^(last-t) * exp t := by
      rw [← Nat.mul_assoc, ← Nat.pow_add, show last-j+(j-t) = last-t by omega]
termination_by last - t
decreasing_by omega

/-- The final step of the seed lemma, in integer units. `last` is the number
of positives before the final one. A seed at t has exponent at most
2^(t+1+r-C); multiplying through by 2^C also covers C>r.
The graph still has to supply the local advances and terminal branch bounds. -/
theorem seed_closes {exp : Nat → Nat} {t last C r : Nat} (range : t ≤ last)
    (seed : exp t * 2^C ≤ 2^(t+1+r))
    (advance : ∀ i, t ≤ i → i < last → ∃ j, i < j ∧ j ≤ last ∧
      exp j ≤ 2^(j-i) * exp i)
    {whole omitted selected lead linkCap : Nat}
    (sum : whole = omitted + selected)
    (enters : 2 ^ lead ≤ whole) (sameBinade : whole < 2 ^ lead + 2 ^ lead)
    (deficit : omitted < 2 ^ lead) (link : selected ≤ linkCap)
    (proper : linkCap < 2 ^ exp last) :
    population whole * 2^C ≤ 2^(last+1+r) := by
  have endBits := terminal_branches sum enters sameBinade deficit link proper
  have growth := propagate_exponent exp t last range advance
  calc
    population whole * 2^C ≤ exp last * 2^C := Nat.mul_le_mul_right _ endBits
    _ ≤ (2^(last-t)*exp t) * 2^C := Nat.mul_le_mul_right _ growth
    _ = 2^(last-t)*(exp t*2^C) := Nat.mul_assoc _ _ _
    _ ≤ 2^(last-t)*2^(t+1+r) := Nat.mul_le_mul_left _ seed
    _ = _ := by rw [← Nat.pow_add, show last-t+(t+1+r) = last+1+r by omega]


/-- Graph-facing Laplace sums on a common integer lattice. There are
`last+1` positive positions. The empty or nonempty seed prefix has length
`t ≤ last`. Prefix indices name the number already available. Raising B is
always permitted when scaling dyadic masses; the width assumptions document
the precision used in the comparisons. -/
structure SuffixBounds (t last : Nat) where
  B : Nat
  exp : Nat → Nat
  shift : Nat → Nat
  mass : Nat → Nat
  width : ∀ i, t ≤ i → i < last → exp i+(last-i)+1 ≤ B
  fits : ∀ i, t ≤ i → i ≤ last → shift i ≤ B
  exponentStep : ∀ i, t ≤ i → i < last → exp (i+1) = exp i + shift i
  inversion : ∀ i j, t ≤ i → i < j → j ≤ last → shift i ≤ shift j + 2
  deficit : ∀ i, t ≤ i → i ≤ last → mass i + units B (exp i) ≤ 2^B
  factor : ∀ i, t ≤ i → i ≤ last →
    mass (i+1) * 2^(shift i) ≤ mass i * (2^(shift i)+1)
  enters : 2^B ≤ mass (last+1)
  pair : ∀ i, t ≤ i → i+1 = last → ∃ a b d : Nat, a ≤ b ∧ d ≤ 2 ∧
    shift i = a+d ∧
    mass (last+1) * (2^d * 2^a * 2^b) ≤
      mass i * (2^d * 2^a * 2^b + (2^a + 2^b + 1))

private theorem exponent_window {t last : Nat} (g : SuffixBounds t last)
    (i h : Nat) (start : t ≤ i) (stop : i+h ≤ last) :
    g.exp (i+h) = g.exp i + prefixSum (fun j => g.shift (i+j)) h := by
  induction h with
  | zero => simp [prefixSum]
  | succ h ih =>
    change g.exp ((i+h)+1) = g.exp i + (prefixSum _ h + g.shift (i+h))
    rw [g.exponentStep (i+h) (by omega) (by omega), ih (by omega), Nat.add_assoc]

/-- All local advances for an arbitrary-length suffix, from the mathematical
graph bounds. Covers the final-pair case and the ≥3-position case. -/
theorem SuffixBounds.advance {t last : Nat} (g : SuffixBounds t last)
    (seedLarge : 6 ≤ g.exp t) (i : Nat) (start : t ≤ i) (stop : i < last) :
    ∃ j, i < j ∧ j ≤ last ∧ g.exp j ≤ 2^(j-i) * g.exp i := by
  have wide := g.width i start stop
  have deficit := g.deficit i start (by omega)
  have prev := exponent_window g t (i-t) (by omega) (by omega)
  rw [show t+(i-t)=i by omega] at prev
  have large : 6 ≤ g.exp i := by omega
  by_cases atPair : i+1 = last
  · obtain ⟨a,b,d,ordered,shared,first,joint⟩ := g.pair i start atPair
    have crosses := unscale_reaches (by omega : g.exp i ≤ g.B) deficit g.enters joint
    have jump := last_two_shift ordered shared crosses
    have next := g.exponentStep i start stop
    rw [first] at next
    refine ⟨i+1, by omega, by omega, ?_⟩
    rw [show i+1-i = 1 by omega, Nat.pow_one]
    omega
  · have many : 2 ≤ last-i := by omega
    have enters : 2^g.B ≤ g.mass (i+((last-i)+1)) := by
      simpa only [show i+((last-i)+1) = last+1 by omega] using g.enters
    have reached := multi_shift_from_prefix_masses (fun j => g.shift (i+j))
      (fun j => g.mass (i+j)) large many wide
      (fun j hj => g.fits (i+j) (by omega) (by omega))
      (fun j k hj hk => g.inversion (i+j) (i+k) (by omega) (by omega) (by omega))
      (by simpa using deficit)
      (fun j hj => Nat.le_trans (Nat.le_add_right _ _) (g.deficit (i+j) (by omega) (by omega)))
      (fun j hj => g.factor (i+j) (by omega) (by omega))
      enters
    obtain ⟨h,pos,bound,ok⟩ := reached
    refine ⟨i+h, by omega, by omega, ?_⟩
    rw [exponent_window g i h start (by omega), show i+h-i=h by omega]
    exact ok

/-- Complete arithmetic propagation (4), including the terminal population
bound. To apply it to interval graphs one must prove the fields of SuffixBounds
and the actual terminal deletion and link estimates on a common numerator. -/
theorem seed_closes_from_graph_bounds {t last C r : Nat} (g : SuffixBounds t last)
    (range : t ≤ last) (large : 6 ≤ g.exp t)
    (seed : g.exp t * 2^C ≤ 2^(t+1+r))
    {whole omitted selected lead linkCap : Nat}
    (sum : whole = omitted + selected)
    (enters : 2 ^ lead ≤ whole) (sameBinade : whole < 2 ^ lead + 2 ^ lead)
    (deficit : omitted < 2 ^ lead) (link : selected ≤ linkCap)
    (proper : linkCap < 2 ^ g.exp last) :
    population whole * 2^C ≤ 2^(last+1+r) :=
  seed_closes range seed (g.advance large) sum enters sameBinade deficit link proper


end KS.Propagation
