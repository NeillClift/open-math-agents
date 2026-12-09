import OMAReductions.R_oeis_a003313_R2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace KSStructural.Blocks
structure Fork where
  e : ℕ
  q : ℕ
  d : ℕ
  e_pos : 0 < e
  q_min : 2 ≤ q
  d_pos : 0 < d


end KSStructural.Blocks
/-! ## Propagation -/
section

namespace KSStructural.Propagation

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

theorem population_add_le (a b : Nat) :
    population (a+b) ≤ population a + population b := by
  simpa using weight_with_carry (a+b) a b 0 (by decide) (by simp)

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

def geometricNumerator (K : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 => geometricNumerator K j * (K^(2^j) + 1)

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

end KSStructural.Propagation

end

/-! ## Endpoint -/
section

namespace KSStructural.Endpoint

def SiteChain (n r : ℕ) (c : ℕ → ℕ) : Prop :=
  c 0 = 1 ∧ c r = n ∧ ∀ i, 1 ≤ i → i ≤ r → ∃ j < i, ∃ k < i, c i = c j + c k

def Target : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ (r : ℕ) (c : ℕ → ℕ), SiteChain n r c →
    Nat.log 2 n + Nat.clog 2 (Nat.digits 2 n).sum ≤ r

theorem digit_sum_eq_population (n : ℕ) :
    (Nat.digits 2 n).sum = Propagation.population n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, Nat.digits_zero]
    · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) hn, List.sum_cons,
          ih (n / 2) (Nat.div_lt_self (by omega) (by decide))]
      rw [Propagation.population_step n, Nat.add_comm]

theorem entry_bounds {n r : ℕ} {c : ℕ → ℕ} (hc : SiteChain n r c)
    (i : ℕ) (hi : i ≤ r) : 1 ≤ c i ∧ c i ≤ 2 ^ i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h0 : i = 0
    · simp [h0, hc.1]
    · obtain ⟨j, hj, k, hk, hsum⟩ := hc.2.2 i (by omega) hi
      obtain ⟨hjp, hjv⟩ := ih j hj (by omega)
      obtain ⟨hkp, hkv⟩ := ih k hk (by omega)
      have h1 : 2 ^ j ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ k ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 2 ^ i = 2 ^ (i - 1) * 2 := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega]
        rw [pow_succ]
      omega

theorem logarithmic_iff {n r : ℕ} {c : ℕ → ℕ} (hc : SiteChain n r c) :
    Nat.log 2 n + Nat.clog 2 (Nat.digits 2 n).sum ≤ r ↔
      Propagation.population n ≤ 2 ^ (r - n.log2) := by
  obtain ⟨hp, hu⟩ := entry_bounds hc r (le_refl r)
  rw [hc.2.1] at hp hu
  have hl : Nat.log 2 n ≤ r := by
    have hs : n < 2 ^ (r + 1) := by
      rw [pow_succ]
      have hpos : 0 < 2 ^ r := Nat.pow_pos (by decide)
      omega
    have := Nat.log_lt_of_lt_pow (by omega : n ≠ 0) hs
    omega
  rw [digit_sum_eq_population, Nat.log2_eq_log_two, ← Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  omega

def retained (n r : ℕ) (c : ℕ → ℕ) : Finset ℕ :=
  ((Finset.range (r + 1)).image c).filter (· ≤ n)

private theorem mem_retained {n r x : ℕ} {c : ℕ → ℕ} :
    x ∈ retained n r c ↔ x ≤ n ∧ ∃ i ≤ r, c i = x := by
  simp [retained, Nat.lt_succ_iff, and_comm]

private theorem retained_parents {n r : ℕ} {c : ℕ → ℕ} (hc : SiteChain n r c)
    {x : ℕ} (hx : x ∈ retained n r c) (hx1 : x ≠ 1) :
    ∃ a ∈ retained n r c, ∃ b ∈ retained n r c, a < x ∧ b < x ∧ x = a + b := by
  obtain ⟨hxn,i,hi,rfl⟩ := mem_retained.mp hx
  have hi1 : i ≠ 0 := fun e => hx1 (e ▸ hc.1)
  obtain ⟨j,hj,k,hk,h⟩ := hc.2.2 i (by omega) hi
  have hjp := (entry_bounds hc j (by omega)).1
  have hkp := (entry_bounds hc k (by omega)).1
  exact ⟨c j, mem_retained.mpr ⟨by omega,j,by omega,rfl⟩,
    c k, mem_retained.mpr ⟨by omega,k,by omega,rfl⟩, by omega, by omega, h⟩

structure Sorted (n length : ℕ) where
  val : Fin (length + 1) → ℕ
  increasing : StrictMono val
  start : val 0 = 1
  finish : val (Fin.last length) = n
  parents : ∀ i, i ≠ 0 → ∃ j < i, ∃ k < i, val i = val j + val k

theorem normalize {n r : ℕ} {c : ℕ → ℕ} (hc : SiteChain n r c) :
    ∃ d ≤ r, Nonempty (Sorted n d) := by
  classical
  let s := retained n r c
  have posn : 1 ≤ n := hc.2.1 ▸ (entry_bounds hc r le_rfl).1
  have first : 1 ∈ s := mem_retained.mpr ⟨posn,0,Nat.zero_le _,hc.1⟩
  have last : n ∈ s := mem_retained.mpr ⟨le_rfl,r,le_rfl,hc.2.1⟩
  have hcard : 0 < s.card := Finset.card_pos.mpr ⟨1,first⟩
  have small : s.card ≤ r + 1 := by
    calc s.card ≤ ((Finset.range (r + 1)).image c).card := Finset.card_filter_le ..
         _ ≤ (Finset.range (r + 1)).card := Finset.card_image_le
         _ = r + 1 := Finset.card_range _
  let d := s.card - 1
  have he : s.card = d + 1 := by dsimp [d]; omega
  let e := s.orderIsoOfFin he
  let v := s.orderEmbOfFin he
  have inv (x : ℕ) (hx : x ∈ s) : v (e.symm ⟨x,hx⟩) = x := by
    change ((e (e.symm ⟨x,hx⟩) : s) : ℕ) = x
    simp
  have hstart : v 0 = 1 := by
    have upper := v.monotone (Fin.zero_le (e.symm ⟨1,first⟩))
    rw [inv] at upper
    obtain ⟨_,i,hi,hv⟩ := mem_retained.mp (s.orderEmbOfFin_mem he 0)
    have hpos := (entry_bounds hc i hi).1
    change c i = v 0 at hv
    omega
  have hend : v (Fin.last d) = n := by
    have lower := v.monotone (Fin.le_last (e.symm ⟨n,last⟩))
    rw [inv] at lower
    have upper := (mem_retained.mp (s.orderEmbOfFin_mem he (Fin.last d))).1
    exact le_antisymm upper lower
  refine ⟨d, by omega, ⟨⟨v,v.strictMono,hstart,hend,?_⟩⟩⟩
  intro i hi
  have hn1 : v i ≠ 1 := fun h => hi (v.injective (h.trans hstart.symm))
  obtain ⟨a,ha,b,hb,hal,hbl,h⟩ := retained_parents hc (s.orderEmbOfFin_mem he i) hn1
  refine ⟨e.symm ⟨a,ha⟩, v.lt_iff_lt.mp ?_, e.symm ⟨b,hb⟩, v.lt_iff_lt.mp ?_, ?_⟩
  · rwa [inv]
  · rwa [inv]
  · rwa [inv,inv]

end KSStructural.Endpoint

end

/-! ## Crossings -/
section

namespace KSStructural.Crossings

abbrev Parents := (i : Nat) → Bool → Fin (i+1)

abbrev Edge := Nat × Bool

def source (p : Parents) (e : Edge) : Nat := p e.1 e.2

def crossing (p : Parents) (r : Nat) (e : Edge) : Prop :=
  source p e < r ∧ r ≤ e.1+1

def frontier (p : Parents) (r : Nat) : Nat → List Edge
  | 0 => []
  | i+1 => if i+1 < r then [] else
      (if (p i false).val < r then [(i,false)] else frontier p r (p i false).val) ++
      (if (p i true).val < r then [(i,true)] else frontier p r (p i true).val)
termination_by i => i
decreasing_by all_goals exact (p _ _).isLt

theorem frontier_crosses (p : Parents) (r i : Nat) {e : Edge}
    (h : e ∈ frontier p r i) : crossing p r e ∧ e.1+1 ≤ i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [frontier] at h
    | succ i =>
      rw [frontier] at h
      split at h
      · simp at h
      · rename_i ge
        have branch (b : Bool) (hb : e ∈ (if (p i b).val < r then [(i,b)] else frontier p r (p i b).val)) :
            crossing p r e ∧ e.1+1 ≤ i+1 := by
          split at hb
          · rename_i hc
            have he := List.mem_singleton.mp hb
            subst e
            exact ⟨⟨hc, by omega⟩, le_rfl⟩
          · obtain ⟨hc, hi⟩ := ih _ (p i b).isLt hb
            exact ⟨hc, hi.trans (Nat.le_of_lt (p i b).isLt)⟩
        rcases List.mem_append.mp h with hl | hr
        · exact branch false hl
        · exact branch true hr

def mass (p : Parents) (v : Nat → Nat) (edges : List Edge) :=
  (edges.map (fun e => v (source p e))).sum

theorem frontier_value (p : Parents) (v : Nat → Nat) (L : Nat)
    (r : Nat) (sums : ∀ i, r ≤ i+1 → i < L → v (i+1) = v (p i false) + v (p i true))
    (positive : 0 < r) (i : Nat) (above : r ≤ i) (upto : i ≤ L) :
    mass p v (frontier p r i) = v i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [frontier, if_neg (by omega)]
      have branch (b : Bool) :
          mass p v (if (p i b).val < r then [(i,b)] else frontier p r (p i b).val) = v (p i b) := by
        split
        · simp [mass,source]
        · exact ih _ (p i b).isLt (by omega) (by have := (p i b).isLt; omega)
      rw [sums i above (by omega)]
      have hsplit (a b : List Edge) : mass p v (a++b) = mass p v a + mass p v b := by
        simp [mass,List.sum_append]
      rw [hsplit,branch,branch]

def paths (p : Parents) (j : Nat) : Nat → Nat
  | 0 => if j = 0 then 1 else 0
  | i+1 => if j = i+1 then 1 else paths p j (p i false) + paths p j (p i true)
termination_by i => i
decreasing_by all_goals exact (p _ _).isLt

theorem paths_before (p : Parents) (j i : Nat) (before : i < j) : paths p j i = 0 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [paths, show j ≠ 0 by omega]
    | succ i =>
      rw [paths, if_neg (by omega)]
      have a := (p i false).isLt
      have b := (p i true).isLt
      rw [ih _ a (by omega), ih _ b (by omega)]

theorem occurrence_count (p : Parents) (r : Nat) (e : Edge) (he : crossing p r e)
    (i : Nat) : (frontier p r i).count e = paths p (e.1+1) i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [frontier,paths]
    | succ i =>
      rw [frontier]
      split
      · rename_i hi
        rw [paths_before _ _ _ (by have := he.2; omega)]
        rfl
      · by_cases headEq : e.1 = i
        · rcases e with ⟨j,b⟩
          simp only at headEq; subst j
          have before (b' : Bool) : (frontier p r (p i b')).count (i,b) = 0 := by
            rw [ih _ (p i b').isLt, paths_before _ _ _ (p i b').isLt]
          have hslot : (p i b).val < r := he.1
          cases b <;> by_cases h0 : (p i false).val < r <;> by_cases h1 : (p i true).val < r <;>
            simp_all [List.count_append, paths] <;>
            split <;> first | omega | simpa [ih _ (p i false).isLt] using before.1 |
                                       simpa [ih _ (p i true).isLt] using before.2
        · have branch (b : Bool) :
              (if (p i b).val < r then [(i,b)] else frontier p r (p i b).val).count e =
              paths p (e.1+1) (p i b) := by
            split
            · rename_i low
              rw [paths_before _ _ _ (by have := he.2; omega)]
              have neq : (i,b) ≠ e := fun h => headEq (congrArg Prod.fst h.symm)
              simp [neq]
            · exact ih _ (p i b).isLt
          rw [List.count_append,branch,branch,paths,if_neg (by omega)]

private theorem count_compat (ds : DecidableEq Edge) (e : Edge) (l : List Edge) :
    @List.count Edge (@instBEqOfDecidableEq Edge ds) e l = l.count e := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases he : a = e
    · subst a; simp [ih]
    · simp [he, ih]

theorem cut_equation_from (p : Parents) (v : Nat → Nat) (L r : Nat)
    (sums : ∀ i, r ≤ i+1 → i< L → v (i+1) = v (p i false)+v (p i true))
    (positive : 0 < r) (range : r ≤ L) :
    v L = ∑ e ∈ (frontier p r L).toFinset, paths p (e.1+1) L * v (source p e) := by
  rw [← frontier_value p v L r sums positive L range le_rfl]
  unfold mass
  rw [Finset.sum_list_map_count]
  apply Finset.sum_congr rfl
  intro e he
  have co := occurrence_count p r e (frontier_crosses p r L (List.mem_toFinset.mp he)).1 L
  rw [count_compat, co]
  simp [nsmul_eq_mul]

theorem cut_equation (p : Parents) (v : Nat → Nat) (L r : Nat)
    (sums : ∀ i < L, v (i+1) = v (p i false) + v (p i true))
    (positive : 0 < r) (range : r ≤ L) :
    v L = ∑ e ∈ (frontier p r L).toFinset, paths p (e.1+1) L * v (source p e) :=
  cut_equation_from p v L r (fun i _ => sums i) positive range

theorem site_cut_equations {n L : Nat} {v : Nat → Nat} (hc : Endpoint.SiteChain n L v) :
    ∃ p : Parents, (∀ i < L, v (i+1) = v (p i false) + v (p i true)) ∧
      ∀ r, 0 < r → r ≤ L →
        n = ∑ e ∈ (frontier p r L).toFinset, paths p (e.1+1) L * v (source p e) := by
  have pair (i : Nat) : ∃ j k : Fin (i+1), i < L → v (i+1) = v j + v k := by
    by_cases hi : i < L
    · obtain ⟨j, hj, k, hk, h⟩ := hc.2.2 (i+1) (by omega) (by omega)
      exact ⟨⟨j,hj⟩, ⟨k,hk⟩, fun _ => h⟩
    · exact ⟨0,0,fun h => False.elim (hi h)⟩
  choose left right hl using pair
  let p : Parents := fun i b => if b then right i else left i
  have rep (i : Nat) (hi : i < L) : v (i+1) = v (p i false) + v (p i true) := hl i hi
  refine ⟨p, rep, fun r pos hr => ?_⟩
  rw [← hc.2.1]
  exact cut_equation p v L r rep pos hr

end KSStructural.Crossings

end

namespace KSStructural.PhysicalPieces
open KSStructural.Blocks KSStructural.Endpoint
def Slice (a : Nat → Nat) (start n older : Nat) : Prop := ∀ j< n, ∃ s≤ start+j,
  a (start+(j+1))=a (start+j)+a s ∧ (start≤ s ∨ (j=0 ∧ s=older))

def CanMark (a : Nat → Nat) (start n : Nat) (mark : Bool) : Prop :=
  mark=true → ∃ i, n=i+1 ∧ a (start+n)≠2*a (start+i)

def back (start n : Nat) (mark b : Bool) :=
  start + (if b && mark then n-1 else n)

def exitIndex (s : Nat) (f : Fork) := (s+f.e+1+f.q+1)+f.d+1

def ForkAt (a : Nat → Nat) (s o : Nat) (f : Fork) : Prop :=
  let P := 2^f.e*a s
  let z := P+a o
  let X := 2^f.d*(2^f.q*P+z)
  a (exitIndex s f-1)=X ∧ a (exitIndex s f)=a (exitIndex s f-1)+z

inductive Cover (a : Nat → Nat) : Nat → Nat → Prop
  | first {n} (sl : Slice a 0 n 0) (b : Bool) (valid : CanMark a 0 n b) :
      Cover a n (back 0 n b true)
  | next {s o n} (prev : Cover a s o) (f : Fork) (fork_ok : ForkAt a s o f)
      (sl : Slice a (exitIndex s f) n (exitIndex s f-1)) (b : Bool)
      (valid : CanMark a (exitIndex s f) n b) :
      Cover a (exitIndex s f+n) (back (exitIndex s f) n b true)


def CoveredBound : Prop := ∀ n L a o, SiteChain n L a → Cover a L o →
    Nat.log 2 n + Nat.clog 2 (Nat.digits 2 n).sum ≤ L

theorem covered_chain [Fact CoveredBound] {n L a o} (hc : SiteChain n L a) (cv : Cover a L o) :
    Nat.log 2 n + Nat.clog 2 (Nat.digits 2 n).sum ≤ L :=
  Fact.out (p := CoveredBound) n L a o hc cv

end KSStructural.PhysicalPieces
/-! ## PhysicalCrossingBounds -/
section

namespace KSStructural.PhysicalCrossingBounds
open KSStructural.Crossings
open KSStructural.Propagation (population population_add_le)

def tally (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => tally f i + if f i then 1 else 0

def active (p : Parents) (t : Nat) (i : Nat) : Bool :=
  decide (0 < paths p t (p i false) ∧ 0 < paths p t (p i true))

def inner (p : Parents) (r i : Nat) : Bool :=
  decide (r ≤ (p i false).val ∧ r ≤ (p i true).val)

def missed (p : Parents) (r t i : Nat) : Bool :=
  inner p r i && !(active p t i)

private theorem in_old {a : Nat → Nat} {n L k : Nat} (chain : Endpoint.SiteChain n L a)
    (hk : k ≤ L) : Endpoint.SiteChain (a k) k a :=
  ⟨chain.1,rfl,fun i pos hi => chain.2.2 i pos (hi.trans hk)⟩

theorem extend {u : Nat → Nat} {k i j : Nat}
    (hu : Endpoint.SiteChain (u k) k u) (hi : i ≤ k) (hj : j ≤ k) :
    ∃ w, Endpoint.SiteChain (w (k+1)) (k+1) w ∧
      (∀ v ≤ k, w v = u v) ∧ w (k+1) = u i + u j := by
  let w (v : Nat) := if v ≤ k then u v else u i + u j
  have old (v : Nat) (hv : v ≤ k) : w v = u v := if_pos hv
  have en : w (k+1) = u i + u j := if_neg (by omega)
  refine ⟨w,⟨(old _ (by omega)).trans hu.1,rfl,?_⟩,old,en⟩
  intro v pos hv
  by_cases h : v ≤ k
  · obtain ⟨x,hx,y,hy,eq⟩ := hu.2.2 v pos h
    exact ⟨x,hx,y,hy,by rw [old _ h,old _ (by omega),old _ (by omega),eq]⟩
  · have eq : v=k+1 := by omega
    subst v
    exact ⟨i,by omega,j,by omega,by rw [old _ hi,old _ hj,en]⟩

private theorem store_replay (a : Nat → Nat) (p : Parents) {L l t : Nat}
    (chain : Endpoint.SiteChain (a L) L a) (hl : l ≤ L) (tpos : 0 < t) (i : Nat) :
    let k := l + tally (active p t) i
    ∃ u, Endpoint.SiteChain (u k) k u ∧ u l = a l ∧
      ∀ j ≤ i, 0 < paths p t j → ∃ q ≤ k, u q = a l * paths p t j := by
  induction i with
  | zero =>
    refine ⟨a, in_old chain hl, rfl,?_⟩
    intro j hj pos
    have z : paths p t j = 0 := paths_before p _ _ (by omega)
    omega
  | succ i ih =>
    obtain ⟨u,hu,base,store⟩ := ih
    let k := l + tally (active p t) i
    let x := (p i false).val
    let y := (p i true).val
    have lx : x ≤ i := Nat.le_of_lt_succ (p i false).isLt
    have ly : y ≤ i := Nat.le_of_lt_succ (p i true).isLt
    have lk : l ≤ k := Nat.le_add_right _ _
    by_cases both : 0 < paths p t x ∧ 0 < paths p t y
    · obtain ⟨qx,hx,ex⟩ := store x lx both.1
      obtain ⟨qy,hy,ey⟩ := store y ly both.2
      obtain ⟨w,hw,old,en⟩ := extend hu hx hy
      have act : active p t i = true := by simpa only [active,decide_eq_true_eq] using both
      have ck : l + tally (active p t) (i+1) = k+1 := by simp [tally,act,k,Nat.add_assoc]
      dsimp only; rw [ck]
      refine ⟨w,hw,(old _ lk).trans base,?_⟩
      intro j hj pos
      by_cases prev : j ≤ i
      · obtain ⟨q,hq,eq⟩ := store j prev pos
        exact ⟨q,by dsimp [k]; omega,(old _ hq).trans eq⟩
      · have ej : j=i+1 := by omega
        subst j
        have ne : t ≠ i+1 := by
          intro e; have := paths_before p t x (by omega); omega
        exact ⟨_,le_rfl,by rw [en,ex,ey,paths,if_neg ne,Nat.mul_add]⟩
    · have act : active p t i = false := by simpa only [active,decide_eq_false_iff_not] using both
      simp only [tally,act,Bool.false_eq_true,↓reduceIte,Nat.add_zero]
      refine ⟨u,hu,base,?_⟩
      intro j hj pos
      by_cases prev : j ≤ i
      · exact store j prev pos
      · have ej : j=i+1 := by omega
        subst j
        by_cases seed : t=i+1
        · exact ⟨l,lk,by simp [paths,seed,base]⟩
        · have eq : paths p t (i+1) = paths p t x + paths p t y := by rw [paths,if_neg seed]
          by_cases hx : 0 < paths p t x
          · have zy : paths p t y = 0 := by omega
            rw [eq,zy,Nat.add_zero]
            exact store x lx hx
          · have zx : paths p t x = 0 := by omega
            rw [eq,zx,Nat.zero_add]
            exact store y ly (by omega)

theorem term_construction (a : Nat → Nat) (p : Parents) {L l t : Nat}
    (chain : Endpoint.SiteChain (a L) L a) (hl : l ≤ L) (tpos : 0 < t)
    (live : 0 < paths p t L) :
    ∃ k ≤ l + tally (active p t) L, ∃ u,
      Endpoint.SiteChain (a l * paths p t L) k u := by
  obtain ⟨u,hu,_,store⟩ := store_replay a p chain hl tpos L
  obtain ⟨q,hq,eq⟩ := store L le_rfl live
  exact ⟨q,hq,u,eq ▸ in_old hu hq⟩

private theorem active_inner (p : Parents) {r t i : Nat} (hr : r ≤ t) (h : active p t i = true) :
    inner p r i = true := by
  simp only [active,decide_eq_true_eq] at h
  simp only [inner,decide_eq_true_eq]
  constructor
  · by_contra! e; have := paths_before p t (p i false) (by omega); omega
  · by_contra! e; have := paths_before p t (p i true) (by omega); omega

theorem tally_partition (p : Parents) {r t : Nat} (hr : r ≤ t) (L : Nat) :
    tally (active p t) L + tally (missed p r t) L = tally (inner p r) L := by
  induction L with
  | zero => rfl
  | succ i ih =>
    simp only [tally,missed]
    by_cases ha : active p t i = true
    · have hn := active_inner p hr ha
      simp [ha,hn]; omega
    · by_cases hn : inner p r i = true <;> simp [ha,hn] <;> omega

theorem compare_paths (p : Parents) {r t u : Nat} (_rt : r ≤ t) (ru : r ≤ u)
    (L : Nat) : ∀ j ≤ L, paths p u j ≤ 2^(tally (missed p r t) L) * max 1 (paths p t j) := by
  induction L with
  | zero =>
    intro j hj
    have e : j=0 := by omega
    rw [e]; simp [paths,tally]; split <;> simp
  | succ i ih =>
    let H := tally (missed p r t) i
    let x := (p i false).val
    let y := (p i true).val
    let f := 2^H
    have fpos : 1 ≤ f := Nat.two_pow_pos _
    have lx : x ≤ i := Nat.le_of_lt_succ (p i false).isLt
    have ly : y ≤ i := Nat.le_of_lt_succ (p i true).isLt
    have px : paths p u x ≤ f * max 1 (paths p t x) := ih x lx
    have py : paths p u y ≤ f * max 1 (paths p t y) := ih y ly
    have more : f ≤ 2^(tally (missed p r t) (i+1)) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
    intro j hj
    by_cases old : j≤ i
    · exact (ih j old).trans (Nat.mul_le_mul_right _ more)
    have e : j=i+1 := by omega
    subst j
    by_cases head : u=i+1
    · rw [paths,if_pos head]
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ (by decide)) (by omega))
    have vu : paths p u (i+1) = paths p u x + paths p u y := by rw [paths,if_neg head]
    have vt : paths p t x + paths p t y ≤ paths p t (i+1) := by
      by_cases e : t=i+1
      · have zx := paths_before p t x (by omega)
        have zy := paths_before p t y (by omega)
        rw [zx,zy]; omega
      · rw [paths,if_neg e]
    have mh (s : Nat) (h : paths p t s ≤ paths p t (i+1)) :
        f * max 1 (paths p t s) ≤ f * max 1 (paths p t (i+1)) :=
      Nat.mul_le_mul_left _ (max_le_max le_rfl h)
    by_cases hin : inner p r i = true
    · by_cases ha : active p t i = true
      · have h := ha
        simp only [active,decide_eq_true_eq] at h
        have hx : 1 ≤ paths p t x := h.1
        have hy : 1 ≤ paths p t y := h.2
        rw [max_eq_right hx] at px
        rw [max_eq_right hy] at py
        calc
          _ = _ := vu
          _ ≤ f * (paths p t x + paths p t y) := by rw [Nat.mul_add]; omega
          _ ≤ _ := Nat.mul_le_mul more (vt.trans (le_max_right _ _))
      · have hf : tally (missed p r t) (i+1) = H+1 := by simp [tally,missed,hin,ha,H]
        have bx := px.trans (mh x (by omega))
        have by' := py.trans (mh y (by omega))
        rw [vu,hf,pow_succ,Nat.mul_right_comm]
        change _ ≤ f * max 1 (paths p t (i+1)) * 2
        omega
    · have past : (p i false).val < r ∨ (p i true).val < r := by
        simp only [inner,decide_eq_true_eq] at hin; omega
      rw [vu]
      rcases past with h|h
      · have z : paths p u x = 0 := paths_before _ _ _ (by dsimp [x]; omega)
        rw [z,Nat.zero_add]
        exact (py.trans (mh y (by omega))).trans (Nat.mul_le_mul_right _ more)
      · have z : paths p u y = 0 := paths_before _ _ _ (by dsimp [y]; omega)
        rw [z,Nat.add_zero]
        exact (px.trans (mh x (by omega))).trans (Nat.mul_le_mul_right _ more)

theorem growth (a : Nat → Nat) {L : Nat} (p : Parents)
    (mono : ∀ j k, j ≤ k → k ≤ L → a j ≤ a k)
    (sums : ∀ i < L, a (i+1) = a (p i false) + a (p i true))
    (j k : Nat) (hj : j ≤ k) (hk : k ≤ L) : a k ≤ 2^(k-j) * a j := by
  induction k with
  | zero =>
    have eq : j = 0 := by omega
    simp [eq]
  | succ i ih =>
    by_cases e : j=i+1
    · simp [e]
    · have h := ih (by omega) (by omega)
      have l := mono _ i (Nat.le_of_lt_succ (p i false).isLt) (by omega)
      have r := mono _ i (Nat.le_of_lt_succ (p i true).isLt) (by omega)
      rw [sums i (by omega), show i+1-j=(i-j)+1 by omega, pow_succ,Nat.mul_right_comm]
      omega

def contribution (p : Parents) (a : Nat → Nat) (L : Nat) (e : Edge) : Nat :=
  a (source p e) * paths p (e.1+1) L

def cutSet (p : Parents) (r L : Nat) := (frontier p r L).toFinset

private theorem live (p : Parents) {r L : Nat} {e : Edge} (he : e ∈ cutSet p r L) :
    0 < paths p (e.1+1) L := by
  have ml : e ∈ frontier p r L := List.mem_toFinset.mp he
  rw [← occurrence_count p r e (frontier_crosses _ _ _ ml).1 L]
  exact List.count_pos_iff.mpr ml

theorem log_scaled {x y d : Nat} (pos : y ≠ 0) (h : x ≤ 2^d*y) :
    x.log2 ≤ d+y.log2 := by
  by_cases zx : x=0
  · simp [zx]
  · have small := (Nat.log2_lt pos).mp (Nat.lt_succ_self y.log2)
    have := h.trans_lt (Nat.mul_lt_mul_of_pos_left small (Nat.two_pow_pos d))
    rw [←Nat.pow_add] at this
    have := (Nat.log2_lt zx).mpr this
    omega

def Shorter (L : Nat) : Prop :=
  ∀ n k (u : Nat → Nat), k < L → Endpoint.SiteChain n k u →
    Nat.log 2 n + Nat.clog 2 (Nat.digits 2 n).sum ≤ k

theorem log_product_bound (a : Nat → Nat) (L : Nat)
    (hc : Endpoint.SiteChain (a L) L a) (bound : Nat.log 2 (a L) + Nat.clog 2 (Nat.digits 2 (a L)).sum ≤ L) :
    population (a L) * 2^(a L).log2 ≤ 2^L := by
  have pp := (Endpoint.logarithmic_iff hc).mp bound
  have val := Endpoint.entry_bounds hc L le_rfl
  have hl := log_scaled (d:=L) (x:=a L) (y:=1) (by decide) (by simpa using val.2)
  have hl' : (a L).log2 ≤ L := by simpa only [show Nat.log2 1 = 0 by decide,Nat.add_zero] using hl
  calc
    _ ≤ 2^(L-(a L).log2)*2^(a L).log2 := Nat.mul_le_mul_right _ pp
    _ = _ := by rw [←Nat.pow_add, Nat.sub_add_cancel hl']

theorem term_cap (a : Nat → Nat) (p : Parents) {L r : Nat}
    (chain : Endpoint.SiteChain (a L) L a) (shorter : Shorter L)
    (mono : ∀ j k, j ≤ k → k ≤ L → a j ≤ a k)
    (sums : ∀ i < L, a (i+1)=a (p i false)+a (p i true))
    (rpos : 0 < r) (cut : r ≤ L) (spare : r-1+tally (inner p r) L < L)
    {e m : Edge} (he : e ∈ cutSet p r L) (hm : m ∈ cutSet p r L) :
    population (contribution p a L e) * 2^(contribution p a L m).log2 ≤
      2^(r-1+tally (inner p r) L) := by
  let t := e.1+1
  let l := source p e
  let q := tally (active p t) L
  let H := tally (missed p r t) L
  let d := r-1-l+H
  let Y := contribution p a L e
  let M := contribution p a L m
  have ce := (frontier_crosses p r L (List.mem_toFinset.mp he)).1
  have cm := (frontier_crosses p r L (List.mem_toFinset.mp hm)).1
  have hr : r ≤ t := ce.2
  have hl : l < r := ce.1
  have partition : q+H=tally (inner p r) L := tally_partition p hr L
  have tpos : 0 < t := by omega
  have lv : 0 < paths p t L := live p he
  have apos := (Endpoint.entry_bounds chain l (by omega)).1
  have yp : Y ≠ 0 := Nat.mul_ne_zero (by omega : a l ≠ 0) (by omega : paths p t L≠0)
  obtain ⟨k,hk,u,hu⟩ := term_construction a p chain (by omega : l ≤ L) tpos lv
  have kL : k < L := by change k ≤ l+q at hk; omega
  have val : u k = Y := hu.2.1
  have hu' : Endpoint.SiteChain (u k) k u := by rw [val]; exact hu
  have result := shorter _ _ _ kL hu'
  have pop := log_product_bound u k hu' result
  rw [val] at pop
  have cg := compare_paths p (t:=t) (u:=m.1+1) hr cm.2 L L le_rfl
  rw [max_eq_right lv] at cg
  have va := mono (source p m) (r-1) (by have := cm.1; omega) (by omega)
  have vg := growth a p mono sums l (r-1) (by omega) (by omega)
  have cap : M ≤ 2^d * Y := by
    change a (source p m) * paths p (m.1+1) L ≤ 2^(r-1-l+H) * (a l * paths p t L)
    rw [Nat.pow_add]
    calc
      _ ≤ (2^(r-1-l) * a l) * (2^H * paths p t L) := Nat.mul_le_mul (va.trans vg) cg
      _ = _ := by ac_rfl
  have lg := log_scaled yp cap
  have budget : k+d ≤ r-1+tally (inner p r) L := by
    change k ≤ l+q at hk
    dsimp [d]; omega
  change population Y * 2^M.log2 ≤ _
  calc
    _ ≤ population Y * 2^(d+Y.log2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) lg)
    _ = (population Y*2^Y.log2)*2^d := by rw [Nat.pow_add]; ac_rfl
    _ ≤ 2^k*2^d := Nat.mul_le_mul_right _ pop
    _ ≤ _ := by rw [←Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) budget

theorem population_sum {α : Type} (s : Finset α) (f : α → Nat) :
    population (∑ x ∈ s, f x) ≤ ∑ x ∈ s, population (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx,Finset.sum_insert hx]
    exact (population_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem cut_bound (a : Nat → Nat) (p : Parents) {L r b : Nat}
    (chain : Endpoint.SiteChain (a L) L a) (shorter : Shorter L)
    (mono : ∀ j k, j ≤ k → k ≤ L → a j ≤ a k)
    (sums : ∀ i < L, a (i+1)=a (p i false)+a (p i true))
    (rpos : 0 < r) (cut : r ≤ L) (spare : r-1+tally (inner p r) L < L)
    (count : (cutSet p r L).card ≤ 2^b) (budget : r-1+tally (inner p r) L + 2*b ≤ L) :
    Nat.log 2 (a L) + Nat.clog 2 (Nat.digits 2 (a L)).sum ≤ L := by
  let S := cutSet p r L
  let Y := contribution p a L
  let h := r-1+tally (inner p r) L
  have eq : a L = ∑ e ∈ S, Y e := by
    simpa only [S,cutSet,Y,contribution,Nat.mul_comm] using cut_equation p a L r sums rpos cut
  have hp := (Endpoint.entry_bounds chain L le_rfl).1
  have nonempty : S.Nonempty := by
    by_contra! hem
    rw [hem,Finset.sum_empty] at eq
    omega
  obtain ⟨m,hm,top⟩ := Finset.exists_max_image S Y nonempty
  have mm := S.sum_le_card_nsmul Y (Y m) top
  rw [nsmul_eq_mul,←eq] at mm
  have my : Y m ≠ 0 := by
    intro z; rw [z,Nat.mul_zero] at mm; omega
  have bin := log_scaled my (mm.trans (Nat.mul_le_mul_right _ count))
  have sub := population_sum S Y
  rw [←eq] at sub
  have all (e : Edge) (he : e ∈ S) : population (Y e)*2^(Y m).log2 ≤ 2^h :=
    term_cap a p chain shorter mono sums rpos cut spare he hm
  have cap := S.sum_le_card_nsmul _ _ all
  rw [nsmul_eq_mul,←Finset.sum_mul] at cap
  have sc : population (a L)*2^(Y m).log2 ≤ 2^b*2^h :=
    ((Nat.mul_le_mul_right _ sub).trans cap).trans (Nat.mul_le_mul_right _ count)
  have final : population (a L)*2^(a L).log2 ≤ 2^L := calc
    _ ≤ population (a L)*2^(b+(Y m).log2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bin)
    _ = (population (a L)*2^(Y m).log2)*2^b := by rw [Nat.pow_add]; ac_rfl
    _ ≤ (2^b*2^h)*2^b := Nat.mul_le_mul_right _ sc
    _ ≤ _ := by rw [←Nat.pow_add,←Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by dsimp [h]; omega)
  have small := (Endpoint.entry_bounds chain L le_rfl).2
  have hl := log_scaled (d:=L) (x:=a L) (y:=1) (by decide) (by simpa using small)
  simp only [show Nat.log2 1=0 by decide,Nat.add_zero] at hl
  apply (Endpoint.logarithmic_iff chain).mpr
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (a L).log2)
  rwa [←Nat.pow_add,Nat.sub_add_cancel hl]

private theorem seven_cost (k : Nat) (large : 7 ≤ k) : k ≤ 2^((k-1)/2) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases tiny : k ≤ 8
    · have h : k=7 ∨ k=8 := by omega
      rcases h with rfl|rfl <;> decide
    · have prev := ih (k-2) (by omega) (by omega)
      have eq : (k-1)/2 = ((k-2-1)/2)+1 := by omega
      rw [eq,pow_succ]; omega

theorem seven_crossings_of_budget (a : Nat → Nat) (p : Parents) {L r : Nat}
    (chain : Endpoint.SiteChain (a L) L a) (shorter : Shorter L)
    (mono : ∀ j k, j ≤ k → k ≤ L → a j ≤ a k)
    (sums : ∀ i < L, a (i+1)=a (p i false)+a (p i true))
    (rpos : 0 < r) (cut : r ≤ L) (many : 7 ≤ (cutSet p r L).card)
    (budget : r-1+tally (inner p r) L + ((cutSet p r L).card-1) ≤ L) :
    Nat.log 2 (a L) + Nat.clog 2 (Nat.digits 2 (a L)).sum ≤ L :=
  cut_bound a p chain shorter mono sums rpos cut (by omega) (seven_cost _ many) (by omega)

private def slots (p : Parents) (r i : Nat) : List Edge :=
  (if (p i false).val < r ∧ r ≤ i+1 then [(i,false)] else []) ++
  (if (p i true).val < r ∧ r ≤ i+1 then [(i,true)] else [])

def allCross (p : Parents) (r : Nat) : Nat → List Edge
  | 0 => []
  | i+1 => allCross p r i ++ slots p r i

theorem in_allCross (p : Parents) {r L : Nat} {e : Edge}
    (cross : crossing p r e) (hi : e.1+1 ≤ L) : e ∈ allCross p r L := by
  induction L with
  | zero => omega
  | succ i ih =>
    simp only [allCross,List.mem_append]
    by_cases h : e.1 < i
    · exact Or.inl (ih (by omega))
    · right
      obtain ⟨j,b⟩ := e
      change j+1 ≤ i+1 at hi
      change ¬j < i at h
      have eq : j=i := by omega
      subst j
      cases b <;> simp_all [crossing,source,slots]

def OneInlet (p : Parents) (r L : Nat) : Prop :=
  ∀ i, r ≤ i → i < L → r ≤ (p i false).val ∨ r ≤ (p i true).val

theorem crossing_charge (p : Parents) {r L : Nat} (hr : 0 < r) (route : OneInlet p r L) :
    (allCross p r L).length + tally (inner p r) L + min (r-1) L ≤
      L + if r ≤ L then 1 else 0 := by
  induction L with
  | zero => simp [allCross,tally]
  | succ i ih =>
    have old := ih (fun j hj h => route j hj (by omega))
    have fl := (p i false).isLt
    have tr := (p i true).isLt
    simp only [allCross,List.length_append,tally,slots]
    by_cases before : i+1 < r
    · have n : ¬r ≤ i+1 := by omega
      rw [if_neg (show ¬r ≤ i by omega)] at old
      have ni : inner p r i = false := by simp [inner]; omega
      simp [n,ni]; omega
    · by_cases head : i+1=r
      · have x : (p i false).val < r := by omega
        rw [if_neg (show ¬r ≤ i by omega)] at old
        have y : (p i true).val < r := by omega
        have ni : inner p r i = false := by simp [inner]; omega
        simp [head,x,y,ni]; omega
      · have inside : r≤ i := by omega
        have after : r≤ i+1 := by omega
        have one := route i inside (by omega)
        rw [if_pos inside] at old
        by_cases x : (p i false).val < r <;> by_cases y : (p i true).val < r <;>
          simp [x,y,after,inner, Nat.le_iff_lt_or_eq] <;>
          (repeat' split) <;> omega

theorem seven_crossings (a : Nat → Nat) (p : Parents) {L r : Nat}
    (chain : Endpoint.SiteChain (a L) L a) (shorter : Shorter L)
    (mono : ∀ j k, j ≤ k → k ≤ L → a j ≤ a k)
    (sums : ∀ i < L, a (i+1)=a (p i false)+a (p i true))
    (rpos : 0 < r) (cut : r ≤ L) (many : 7 ≤ (cutSet p r L).card) (route : OneInlet p r L) :
    Nat.log 2 (a L) + Nat.clog 2 (Nat.digits 2 (a L)).sum ≤ L := by
  have charge := crossing_charge p rpos route
  have monoSet : cutSet p r L ⊆ (allCross p r L).toFinset := by
    intro e he
    obtain ⟨cr,hi⟩ := frontier_crosses p r L (List.mem_toFinset.mp he)
    exact List.mem_toFinset.mpr (in_allCross p cr hi)
  have card := (Finset.card_le_card monoSet).trans (List.toFinset_card_le _)
  apply seven_crossings_of_budget a p chain shorter mono sums rpos cut many
  simp [cut] at charge; omega

theorem grouped_cap (a : Nat → Nat) (p : Parents) {L i : Nat}
    (chain : Endpoint.SiteChain (a L) L a) (shorter : Shorter L)
    (mono : ∀ j k, j ≤ k → k ≤ L → a j ≤ a k)
    (sums : ∀ j < L, a (j+1)=a (p j false)+a (p j true))
    (cut : i < L) (skip : (p i false).val < i ∧ (p i true).val < i)
    (spare : i+tally (inner p (i+1)) L < L) (alive : 0 < paths p (i+1) L)
    {m : Edge} (hm : m ∈ cutSet p (i+1) L) :
    population (a (i+1)*paths p (i+1) L) * 2^(contribution p a L m).log2 ≤
      2^(i+tally (inner p (i+1)) L) := by
  let k := max (p i false).val (p i true).val
  have hk : k < i := max_lt skip.1 skip.2
  obtain ⟨w,hw,old,en⟩ := extend (in_old chain (by omega : k ≤ L))
    (le_max_left (p i false).val (p i true).val) (le_max_right (p i false).val (p i true).val)
  have base : w (k+1) = a (i+1) := en.trans (sums i cut).symm
  obtain ⟨z,hz,_,store⟩ := store_replay w p hw (le_refl _) (Nat.zero_lt_succ i) L
  obtain ⟨q,hq,eq⟩ := store L le_rfl alive
  change q ≤ k+1+tally (active p (i+1)) L at hq
  rw [base] at eq
  have part := tally_partition p (r:=i+1) (t:=i+1) le_rfl L
  have qr : q < L := by omega
  have sub := in_old hz hq
  have cap := log_product_bound z q sub (shorter _ _ _ qr sub)
  rw [eq] at cap
  have cm := (frontier_crosses p (i+1) L (List.mem_toFinset.mp hm)).1
  have cp := compare_paths p (t:=i+1) (u:=m.1+1) le_rfl cm.2 L L le_rfl
  rw [max_eq_right alive] at cp
  have sc := mono (source p m) (i+1) cm.1.le cut
  have dom : contribution p a L m ≤ 2^(tally (missed p (i+1) (i+1)) L) * (a (i+1)*paths p (i+1) L) := by
    calc
      _ ≤ a (i+1)*(2^(tally (missed p (i+1) (i+1)) L)*paths p (i+1) L) := Nat.mul_le_mul sc cp
      _ = _ := by ac_rfl
  have pos := (Endpoint.entry_bounds chain (i+1) cut).1
  have lg := log_scaled (Nat.mul_ne_zero (by omega) (Nat.ne_of_gt alive)) dom
  calc
    _ ≤ population _ * 2^(tally (missed p (i+1) (i+1)) L + (a (i+1)*paths p (i+1) L).log2) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) lg)
    _ = (population _ * 2^(a (i+1)*paths p (i+1) L).log2)*2^(tally (missed p (i+1) (i+1)) L) := by
      rw [Nat.pow_add]; ac_rfl
    _ ≤ 2^q * 2^(tally (missed p (i+1) (i+1)) L) := Nat.mul_le_mul_right _ cap
    _ ≤ _ := by rw [←Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem head_mem (p : Parents) {L i : Nat} (alive : 0 < paths p (i+1) L) (b : Bool) :
    (i,b) ∈ cutSet p (i+1) L := by
  have cross : crossing p (i+1) (i,b) := ⟨(p i b).isLt,le_rfl⟩
  have eq := occurrence_count p (i+1) (i,b) cross L
  exact List.mem_toFinset.mpr (List.count_pos_iff.mp (eq ▸ alive))

theorem grouped_population (a : Nat → Nat) (p : Parents) {L i : Nat}
    (chain : Endpoint.SiteChain (a L) L a) (shorter : Shorter L)
    (mono : ∀ j k, j ≤ k → k ≤ L → a j ≤ a k)
    (sums : ∀ j < L, a (j+1)=a (p j false)+a (p j true))
    (cut : i < L) (skip : (p i false).val < i ∧ (p i true).val < i)
    (spare : i+tally (inner p (i+1)) L < L) (alive : 0 < paths p (i+1) L)
    {m : Edge} (hm : m ∈ cutSet p (i+1) L) :
    population (a L) * 2^(contribution p a L m).log2 ≤
      ((cutSet p (i+1) L).card-1) * 2^(i+tally (inner p (i+1)) L) := by
  let S := cutSet p (i+1) L
  let x : Edge := (i,false)
  let y : Edge := (i,true)
  let R := (S.erase x).erase y
  let Y := contribution p a L
  let Z := a (i+1)*paths p (i+1) L
  let M := 2^(Y m).log2
  let D := 2^(i+tally (inner p (i+1)) L)
  have hx : x ∈ S := head_mem p alive false
  have hy : y ∈ S.erase x := Finset.mem_erase.mpr ⟨by simp [x,y],head_mem p alive true⟩
  have eq : a L = ∑ e ∈ S, Y e := by
    simpa only [S,cutSet,Y,contribution,Nat.mul_comm] using cut_equation p a L (i+1) sums (by omega) cut
  have totals : a L = Z + ∑ e ∈ R, Y e := by
    have ex := Finset.add_sum_erase S Y hx
    have ey := Finset.add_sum_erase (S.erase x) Y hy
    have join : Y x + Y y = Z := by
      simp only [Y,x,y,Z,contribution,source,← Nat.add_mul,sums i cut]
    rw [eq,←ex,←ey,←Nat.add_assoc,join]
  have gc : population Z * M ≤ D := grouped_cap a p chain shorter mono sums cut skip spare alive hm
  have ss (e : Edge) (he : e ∈ R) : population (Y e)*M ≤ D :=
    term_cap a p chain shorter mono sums (by omega) cut (by simpa using spare)
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he)) hm
  have rc := R.sum_le_card_nsmul _ _ ss
  rw [←Finset.sum_mul,nsmul_eq_mul] at rc
  have pc := (population_add_le Z _).trans (Nat.add_le_add_left (population_sum R Y) _)
  rw [←totals] at pc
  have card : R.card+1 = S.card-1 := by
    simp only [R,Finset.card_erase_of_mem hy,Finset.card_erase_of_mem hx]
    have pos := Finset.card_pos.mpr (show (S.erase x).Nonempty from ⟨y,hy⟩)
    rw [Finset.card_erase_of_mem hx] at pos
    omega
  calc
    _ ≤ (population Z+∑ e ∈ R, population (Y e))*M := Nat.mul_le_mul_right _ pc
    _ ≤ D+R.card*D := by rw [Nat.add_mul]; exact Nat.add_le_add gc rc
    _ = _ := by change _ = (S.card-1)*D; rw [←card,Nat.succ_mul]; omega

theorem grouped_binade (a : Nat → Nat) (p : Parents) {L i b g : Nat}
    (chain : Endpoint.SiteChain (a L) L a) (shorter : Shorter L)
    (mono : ∀ j k, j ≤ k → k ≤ L → a j ≤ a k)
    (sums : ∀ j < L, a (j+1)=a (p j false)+a (p j true))
    (cut : i < L) (skip : (p i false).val < i ∧ (p i true).val < i)
    (spare : i+tally (inner p (i+1)) L < L) (alive : 0 < paths p (i+1) L)
    {m : Edge} (hm : m ∈ cutSet p (i+1) L)
    (binade : (a L).log2 ≤ (contribution p a L m).log2+b)
    (caps : ((cutSet p (i+1) L).card-1)*2^b ≤ 2^g)
    (room : i+tally (inner p (i+1)) L+g ≤ L) :
    Nat.log 2 (a L) + Nat.clog 2 (Nat.digits 2 (a L)).sum ≤ L := by
  let M := contribution p a L m
  let h := i+tally (inner p (i+1)) L
  let k := (cutSet p (i+1) L).card
  have cap : population (a L)*2^M.log2 ≤ (k-1)*2^h :=
    grouped_population a p chain shorter mono sums cut skip spare alive hm
  have total : population (a L)*2^(a L).log2 ≤ 2^L := calc
    _ ≤ population (a L)*2^(M.log2+b) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) binade)
    _ = (population (a L)*2^M.log2)*2^b := by rw [Nat.pow_add,Nat.mul_assoc]
    _ ≤ ((k-1)*2^h)*2^b := Nat.mul_le_mul_right _ cap
    _ = ((k-1)*2^b)*2^h := by ac_rfl
    _ ≤ 2^g*2^h := Nat.mul_le_mul_right _ caps
    _ ≤ _ := by rw [←Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by dsimp [h]; omega)
  have val := (Endpoint.entry_bounds chain L le_rfl).2
  have hl := log_scaled (d:=L) (x:=a L) (y:=1) (by decide) (by simpa using val)
  simp only [show Nat.log2 1=0 by decide,Nat.add_zero] at hl
  apply (Endpoint.logarithmic_iff chain).mpr
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (a L).log2)
  rwa [←Nat.pow_add,Nat.sub_add_cancel hl]

theorem four_to_six (a : Nat → Nat) (p : Parents) {L i : Nat}
    (chain : Endpoint.SiteChain (a L) L a) (shorter : Shorter L)
    (mono : ∀ j k, j ≤ k → k ≤ L → a j ≤ a k)
    (sums : ∀ j < L, a (j+1)=a (p j false)+a (p j true))
    (cut : i < L) (skip : (p i false).val < i ∧ (p i true).val < i)
    (alive : 0 < paths p (i+1) L) (route : OneInlet p (i+1) L)
    (lo : 4 ≤ (cutSet p (i+1) L).card) (hi : (cutSet p (i+1) L).card ≤ 6)
    {m : Edge} (hm : m ∈ cutSet p (i+1) L)
    (low : a L < 2^((contribution p a L m).log2+
      (if (cutSet p (i+1) L).card=4 then 2 else 3))) :
    Nat.log 2 (a L) + Nat.clog 2 (Nat.digits 2 (a L)).sum ≤ L := by
  let k := (cutSet p (i+1) L).card
  let M := contribution p a L m
  let b := if k=4 then 1 else 2
  have t : k=4 ∨ k=5 ∨ k=6 := by dsimp [k]; omega
  have bin : (a L).log2 ≤ M.log2+b := by
    have ap := (Endpoint.entry_bounds chain L le_rfl).1
    have bound := (Nat.log2_lt (by omega : a L≠0)).mpr low
    change (a L).log2 < M.log2 + (if k=4 then 2 else 3) at bound
    by_cases e : k=4 <;> simp [b,e] at * <;> omega
  have caps : (k-1)*2^b ≤ 2^(k-1) := by
    rcases t with e|e|e <;> simp [b,e]
  have charge := crossing_charge p (Nat.zero_lt_succ i) route
  have sub : cutSet p (i+1) L ⊆ (allCross p (i+1) L).toFinset := by
    intro e he
    obtain ⟨cr,atL⟩ := frontier_crosses p (i+1) L (List.mem_toFinset.mp he)
    exact List.mem_toFinset.mpr (in_allCross p cr atL)
  have cc : k ≤ (allCross p (i+1) L).length :=
    (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  rw [if_pos (show i+1 ≤ L from cut)] at charge
  change (allCross p (i+1) L).length + tally (inner p (i+1)) L + min i L ≤ L+1 at charge
  rw [min_eq_left cut.le] at charge
  have room : i+tally (inner p (i+1)) L+(k-1) ≤ L := by omega
  exact grouped_binade a p chain shorter mono sums cut skip (by omega) alive hm bin caps room

theorem support_transfer (p : Parents) {s t : Nat} (_spos : 0< s) (tpos : 0< t)
    (reach : 0 < paths p s t) (j : Nat) (later : 0 < paths p t j) : 0 < paths p s j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simp [paths,show t≠0 by omega] at later
    | succ i =>
      by_cases et : t=i+1
      · exact et ▸ reach
      by_cases es : s=i+1
      · simp [paths,es]
      rw [paths,if_neg et] at later
      rw [paths,if_neg es]
      by_cases left : 0 < paths p t (p i false)
      · have := ih _ (p i false).isLt left; omega
      · have := ih _ (p i true).isLt (by omega); omega

private def shiftCost (p : Parents) (l s t i : Nat) :=
  l + tally (active p s) i + if t ≤ i then 1 else 0

private def pairValue (a : Nat → Nat) (p : Parents) (l m s t j : Nat) :=
  a l * paths p s j + a m * paths p t j

private theorem store_pair (a : Nat → Nat) (p : Parents) {L l m s t : Nat}
    (chain : Endpoint.SiteChain (a L) L a) (hl : l ≤ L) (hm : m ≤ l)
    (spos : 0 < s) (st : s < t) (reach : 0 < paths p s t)
    (inlet : active p s (t-1) = false) (i : Nat) :
    let k := shiftCost p l s t i
    ∃ u, Endpoint.SiteChain (u k) k u ∧ u l = a l ∧ u m = a m ∧
      ∀ j ≤ i, 0 < paths p s j → ∃ z ≤ k, u z = pairValue a p l m s t j := by
  let V := pairValue a p l m s t
  have zeroVal (j : Nat) (z : paths p s j = 0) : V j = 0 := by
    have e : paths p t j = 0 := by
      by_contra! ne
      have := support_transfer p spos (by omega) reach j (by omega); omega
    simp [V,pairValue,z,e]
  induction i with
  | zero =>
    simp only [shiftCost,tally,Nat.add_zero,if_neg (show ¬t ≤ 0 by omega)]
    refine ⟨a,in_old chain hl,rfl,rfl,?_⟩
    intro j hj h
    have z := paths_before p s j (by omega); omega
  | succ i ih =>
    let k := shiftCost p l s t i
    let j := i+1
    let x := (p i false).val
    let y := (p i true).val
    have ix : x ≤ i := Nat.le_of_lt_succ (p i false).isLt
    have iy : y ≤ i := Nat.le_of_lt_succ (p i true).isLt
    have lk : l ≤ k := by dsimp [k,shiftCost]; omega
    obtain ⟨u,hu,oldL,oldM,known⟩ := ih
    let A := (if active p s i then 1 else 0 : Nat)
    let B := (if t=i+1 then 1 else 0 : Nat)
    have next : shiftCost p l s t (i+1) = k+A+B := by
      dsimp [k,shiftCost,tally,A,B]
      by_cases e : t=i+1 <;> by_cases lt : t≤ i <;> by_cases le : t≤ i+1 <;> simp [e,lt,le] <;> omega
    have record (w : Nat → Nat) (b : Nat) (size : shiftCost p l s t (i+1)=b)
        (hw : Endpoint.SiteChain (w b) b w) (keep : ∀ z ≤ k, w z = u z) (inc : k≤ b)
        (newval : 0< paths p s j → ∃ z≤ b, w z=V j) :
        ∃ v, Endpoint.SiteChain (v (shiftCost p l s t (i+1))) (shiftCost p l s t (i+1)) v ∧
          v l=a l ∧ v m=a m ∧ ∀ z ≤ i+1, 0< paths p s z →
            ∃ q≤ shiftCost p l s t (i+1), v q=V z := by
      refine ⟨w, size ▸ hw,(keep _ lk).trans oldL,(keep _ (hm.trans lk)).trans oldM,?_⟩
      intro v hv hp
      rw [size]
      by_cases eq : v=j
      · exact eq ▸ newval (eq ▸ hp)
      · obtain ⟨z,hz,ez⟩ := known v (by dsimp [j] at eq; omega) hp
        exact ⟨z,hz.trans inc,(keep _ hz).trans ez⟩
    by_cases es : s=j
    · have et : t≠i+1 := by dsimp [j] at es; omega
      have z := paths_before p s x (by dsimp [j] at es; omega)
      have ha : active p s i = false := by simp [active,show paths p s (p i false)=0 from z]
      have size : shiftCost p l s t (i+1) = k := by simp [next,A,B,ha,et]
      apply record u k size hu (fun _ _ => rfl) le_rfl
      intro _
      have zz := paths_before p t j (by omega)
      have o : paths p s j = 1 := by dsimp [j] at *; rw [paths,if_pos es]
      exact ⟨l,lk,by simp [V,pairValue,zz,o,oldL]⟩
    have ps : paths p s j = paths p s x + paths p s y := by dsimp [j]; rw [paths,if_neg es]
    by_cases et : t=j
    · have ha : active p s i = false := by
        have e : t-1=i := by dsimp [j] at et; omega
        simpa only [e] using inlet
      have size : shiftCost p l s t (i+1) = k+1 := by
        rw [next]; simp [A,B,ha,show t=i+1 from et]
      have z1 : paths p t x=0 := paths_before p t x (by dsimp [j] at et; omega)
      have z2 : paths p t y=0 := paths_before p t y (by dsimp [j] at et; omega)
      have unit : paths p t j = 1 := by dsimp [j] at *; rw [paths,if_pos et]
      have value_eq : V j = V x+V y + a m := by simp [V,pairValue,z1,z2,unit,ps,Nat.mul_add]
      have some : 0 < paths p s x + paths p s y := by rw [←ps,←et]; exact reach
      have no : ¬ (0< paths p s x ∧ 0< paths p s y) := by simpa only [active,decide_eq_false_iff_not] using ha
      have pre : ∃ q ≤ k, u q = V x + V y := by
        by_cases hx : 0< paths p s x
        · rw [zeroVal y (by omega),Nat.add_zero]
          exact known x ix hx
        · rw [zeroVal x (by omega),Nat.zero_add]
          exact known y iy (by omega)
      obtain ⟨q,hq,eq⟩ := pre
      obtain ⟨w,hw,keep,en⟩ := extend hu hq (hm.trans lk)
      apply record w _ size hw keep (by omega)
      exact fun _ => ⟨_,le_rfl,by rw [en,eq,oldM,value_eq]⟩
    · have no : t≠i+1 := et
      have pt : paths p t j = paths p t x + paths p t y := by dsimp [j]; rw [paths,if_neg et]
      have value_eq : V j = V x+V y := by simp only [V,pairValue,ps,pt,Nat.mul_add]; omega
      by_cases both : active p s i = true
      · have size : shiftCost p l s t (i+1)=k+1 := by simp [next,A,B,both,no]
        have axy : 0< paths p s x ∧ 0< paths p s y := by simpa only [active,decide_eq_true_eq] using both
        obtain ⟨qx,hx,ex⟩ := known x ix axy.1
        obtain ⟨qy,hy,ey⟩ := known y iy axy.2
        obtain ⟨w,hw,keep,en⟩ := extend hu hx hy
        apply record w _ size hw keep (by omega)
        exact fun _ => ⟨_,le_rfl,by rw [en,ex,ey,value_eq]⟩
      · have size : shiftCost p l s t (i+1)=k := by simp [next,A,B,both,no]
        apply record u _ size hu (fun _ _ => rfl) le_rfl
        intro hpos
        have one : ¬(0< paths p s x ∧ 0< paths p s y) := by simpa only [active,decide_eq_true_eq] using both
        rw [value_eq]
        by_cases hx : 0< paths p s x
        · rw [zeroVal y (by omega),Nat.add_zero]
          exact known x ix hx
        · rw [zeroVal x (by omega),Nat.zero_add]
          exact known y iy (by omega)

theorem paired_construction (a : Nat → Nat) (p : Parents) {L l m s t : Nat}
    (chain : Endpoint.SiteChain (a L) L a) (hl : l ≤ L) (hm : m ≤ l)
    (spos : 0 < s) (st : s < t) (reach : 0 < paths p s t)
    (inlet : active p s (t-1) = false) (live : 0 < paths p s L) :
    ∃ k ≤ l+tally (active p s) L+1, ∃ u,
      Endpoint.SiteChain (a l * paths p s L + a m * paths p t L) k u := by
  obtain ⟨u,hu,_,_,stored⟩ := store_pair a p chain hl hm spos st reach inlet L
  obtain ⟨q,hq,eq⟩ := stored L le_rfl live
  refine ⟨q,?_,u,?_⟩
  · dsimp [shiftCost] at hq; split at hq <;> omega
  · change Endpoint.SiteChain (pairValue a p l m s t L) q u
    rw [←eq]; exact in_old hu hq

end KSStructural.PhysicalCrossingBounds

end

/-! ## PhysicalBypass -/
section

namespace KSStructural.PhysicalBypass
open KSStructural.Crossings

def holes (p : Parents) : Nat → Nat
  | 0 => 0
  | i+1 => holes p i + if (p i false).val=i ∨ (p i true).val=i then 0 else 1

theorem holes_mono (p : Parents) : Monotone (holes p) :=
  monotone_nat_of_le_succ (fun i => by simp only [holes]; omega)

inductive Built : Nat → Nat → List Nat → Prop
  | start : Built 0 1 []
  | add {h top old x y} (history : Built h top old)
      (hx : x∈top::old) (hy : y∈top::old) (increases : top< x+y) :
      Built (h + if x=top ∨ y=top then 0 else 1) (x+y) (top::old)

private theorem history_pos {h top old} (t : Built h top old) :
    ∀ x∈top::old, 0< x := by
  induction t with
  | start => simp
  | add t hx hy inc ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl|orig
    · have := ih _ hx; omega
    · exact ih a orig

theorem append_values {h top old} (t : Built h top old) (pieces : List Nat)
    (known : ∀ x∈pieces, x∈top::old) :
    ∃ more, Built h (top+pieces.sum) more ∧ more.length = old.length+pieces.length ∧
      ∀ x∈top::old, x∈(top+pieces.sum)::more := by
  induction pieces generalizing top old with
  | nil => exact ⟨old,by simpa using t,by simp,fun _ hx => by simpa using hx⟩
  | cons x xs ih =>
    have mem := known x (by simp)
    have xPos := history_pos t x mem
    have grow := Built.add t (List.Mem.head _) mem (show top< top+x by omega)
    simp only [true_or,if_true,Nat.add_zero] at grow
    have retain (s) (hs : s∈top::old) : s∈(top+x)::top::old := List.mem_cons_of_mem _ hs
    obtain ⟨more,tree,len,kept⟩ := ih grow (fun y hy => retain y (known y (by simp [hy])))
    refine ⟨more,by simpa only [List.sum_cons,←Nat.add_assoc] using tree,?_,?_⟩
    · simp at len ⊢; omega
    · intro y hy
      simpa only [List.sum_cons,←Nat.add_assoc] using kept y (retain y hy)

theorem expand_bypass (a : Nat → Nat) (p : Parents) (k j : Nat)
    (inc : StrictMono a) (below : a j < 2*a k)
    (gate : ∀ i< j, a (i+1)=a (p i false)+a (p i true)) :
    ∃ pieces : List Nat, pieces≠[] ∧ (∀ x∈pieces, ∃ t≤ k, a t=x) ∧
      pieces.length ≤ (j-k)+1 ∧ pieces.sum=a j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases pref : j≤ k
    · exact ⟨[a j],by simp,by simpa using ⟨j,pref,rfl⟩,by simp,by simp⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    let x := (p i false).val
    let y := (p i true).val
    have xt : x < i+1 := (p i false).isLt
    have yt : y < i+1 := (p i true).isLt
    have eq : a (i+1) = a x+a y := gate i (by omega)
    have one : x≤ k ∨ y≤ k := by
      by_contra! hh
      rw [eq] at below
      have hx := inc hh.1; have hy := inc hh.2; omega
    obtain ⟨earlier,later,he,hl,add⟩ : ∃ earlier later, earlier≤ k ∧ later< i+1 ∧
        a (i+1)=a earlier + a later := by
      rcases one with hx|hy
      · exact ⟨x,y,hx,yt,eq⟩
      · exact ⟨y,x,hy,xt,eq.trans (Nat.add_comm ..)⟩
    obtain ⟨ps,_,entries,sz,weight⟩ := ih later hl (lt_trans (inc hl) below)
      (fun q hq => gate q (by omega))
    refine ⟨a earlier::ps,by simp,?_,?_,by simp [weight,add]⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|tail
      · exact ⟨earlier,he,rfl⟩
      · exact entries u tail
    · simp only [List.length_cons]; omega

theorem prefix_built (a : Nat → Nat) (p : Parents) (L : Nat) (start : a 0=1)
    (inc : StrictMono a) (gate : ∀ i< L, a (i+1)=a (p i false)+a (p i true)) (s : Nat) (hs : s≤ L) :
    ∃ h old, Built h (a s) old ∧ h≤ holes p s ∧ old.length=s ∧
      ∀ j≤ s, a j∈a s::old := by
  induction s with
  | zero => exact ⟨0,[],by rw [start]; exact Built.start,by simp [holes],rfl,by simp⟩
  | succ i ih =>
    obtain ⟨h,old,hist,hole,len,known⟩ := ih (by omega)
    have eq := gate i (by omega)
    have hx := known _ (Nat.le_of_lt_succ (p i false).isLt)
    have hy := known _ (Nat.le_of_lt_succ (p i true).isLt)
    have hnew := Built.add hist hx hy (eq ▸ inc (Nat.lt_succ_self i))
    rw [←eq] at hnew
    refine ⟨_,_,hnew,?_,by simp [len],?_⟩
    · simpa only [holes,inc.injective.eq_iff] using Nat.add_le_add_right hole (if
          (p i false).val=i ∨ (p i true).val=i then 0 else 1)
    · intro j hj
      by_cases prev : j≤ i
      · exact List.mem_cons_of_mem _ (known j prev)
      · have : j=i+1 := by omega
        simp [this]

private def Good (a : Nat → Nat) (p : Parents) (k r t i : Nat) : Prop :=
  ∃ h old, Built h (a i) old ∧ h+1 ≤ holes p i ∧
    old.length ≤ (if i≤ t then i-(r-k) else i) ∧
    ∀ j≤ i, j≤ k ∨ r< j → a j∈a i::old

theorem single_exit (a : Nat → Nat) (p : Parents) {L k r t : Nat}
    (start : a 0=1) (inc : StrictMono a)
    (gate : ∀ i< L, a (i+1)=a (p i false)+a (p i true))
    (skip : k< r) (receive : r< t) (time : t< L)
    (major : (p r false).val=k) (minor : (p r true).val≤ k)
    (star : (p t false).val=t) (read : k<(p t true).val) (block : (p t true).val≤ r)
    (other : ∀ i, r< i → i< L → i≠t → ∀ b, (p i b).val≤ k ∨ r<(p i b).val) :
    ∃ h old, Built h (a L) old ∧ h< holes p L ∧ old.length≤ L := by
  let j := (p t true).val
  have cap : a j < 2*a k := by
    have s := gate r (by omega)
    rw [major] at s
    have l := inc.monotone minor
    have b := inc (show j< r+1 by dsimp [j]; omega)
    omega
  obtain ⟨pieces,_,seen,sz,val⟩ := expand_bypass a p k j inc cap (fun i hi => gate i (by dsimp [j] at hi; omega))
  have b0 : Good a p k r t (r+1) := by
    obtain ⟨h,old,hist,budget,len,known⟩ := prefix_built a p L start inc gate k (by omega)
    have eq := gate r (by omega)
    rw [major] at eq
    have b := Built.add hist (List.Mem.head _) (known _ minor) (eq ▸ inc (show k< r+1 by omega))
    simp only [true_or,if_true,Nat.add_zero] at b
    rw [←eq] at b
    refine ⟨_,_,b,?_,?_,?_⟩
    · have hx := holes_mono p skip.le
      have notStar : ¬((p r false).val=r ∨ (p r true).val=r) := by omega
      simp only [holes,if_neg notStar]; omega
    · simp only [if_pos (by omega : r+1≤ t),List.length_cons,len]; omega
    · intro q hq old'
      rcases old' with hk|hr
      · exact List.mem_cons_of_mem _ (known _ hk)
      · have e : q=r+1 := by omega
        simp [e]
  have walk : ∀ i, r+1≤ i → i≤ L → Good a p k r t i := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro hi hiL
      by_cases first : i=r
      · simpa [first] using b0
      obtain ⟨h,old,hist,budget,len,known⟩ := ih (by omega) (by omega)
      have eq := gate i (by omega)
      by_cases atUse : i=t
      · subst i
        have ready (u) (hu : u∈pieces) : u∈a t::old := by
          obtain ⟨q,hq,rfl⟩ := seen u hu
          exact known q (by omega) (.inl hq)
        obtain ⟨more,b,hsize,keep⟩ := append_values hist pieces ready
        have same : a t+pieces.sum=a (t+1) := by rw [val,eq,star]
        rw [same] at b keep
        refine ⟨h,more,b,budget.trans (holes_mono p (Nat.le_succ _)),?_,?_⟩
        · simp only [if_pos le_rfl] at len
          simp only [if_neg (by omega : ¬t+1≤ t)]
          dsimp [j] at sz
          omega
        · intro q hq in_
          by_cases earlier : q≤ t
          · exact keep _ (known _ earlier in_)
          · have : q=t+1 := by omega
            simp [this]
      · have mem (b) := known _ (Nat.le_of_lt_succ (p i b).isLt) (other i (by omega) (by omega) atUse b)
        have fresh := Built.add hist (mem false) (mem true) (eq ▸ inc (Nat.lt_succ_self _))
        rw [←eq] at fresh
        refine ⟨_,_,fresh,?_,?_,?_⟩
        · simp only [holes,inc.injective.eq_iff]
          split <;> omega
        · simp only [List.length_cons]
          split at len <;> split <;> omega
        · intro q hq in_
          by_cases earlier : q≤ i
          · exact List.mem_cons_of_mem _ (known _ earlier in_)
          · have : q=i+1 := by omega
            simp [this]
  obtain ⟨h,old,cert,budget,len,_⟩ := walk L (by omega) le_rfl
  exact ⟨h,old,cert,budget,by simpa only [if_neg (by omega : ¬L≤ t)] using len⟩

private theorem holes_congr {p q : Parents} (n : Nat)
    (eq : ∀ i< n, ∀ b, (p i b).val=(q i b).val) : holes p n=holes q n := by
  induction n with
  | zero => rfl
  | succ i ih => rw [holes,holes,ih (fun j hj => eq j (by omega)),eq i (by omega),eq i (by omega)]

theorem Built.realize {h top old} (build : Built h top old) : ∃ (a : Nat→Nat) (p : Parents),
    a 0=1 ∧ StrictMono a ∧ a old.length=top ∧
    (∀ i< old.length, a (i+1)=a (p i false)+a (p i true)) ∧
    holes p old.length=h ∧ ∀ x∈top::old, ∃ i≤ old.length, a i=x := by
  induction build with
  | start =>
    exact ⟨fun i => i+1,fun i _ => ⟨0,by omega⟩,rfl,by intro i j h; dsimp; omega,
      rfl,by simp,rfl,by simp⟩
  | @add h top old x y build hx hy grows ih =>
    obtain ⟨a,p,start,strict,last,gates,holesEq,known⟩ := ih
    let k := old.length
    obtain ⟨ix,ixk,ixv⟩ := known x hx
    obtain ⟨iy,iyk,iyv⟩ := known y hy
    let w := fun i => if i≤ k then a i else x+y+(i-(k+1))
    let q : Parents := fun i b => if eq : i=k then
        ⟨if b then iy else ix,by cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> dsimp [k] at eq ⊢ <;> omega⟩
      else p i b
    have before (i) (hi : i≤ k) : w i=a i := if_pos hi
    have next : w (k+1)=x+y := by simp [w]
    have prev (i) (hi : i< k) (b) : (q i b).val=(p i b).val := by simp [q,Nat.ne_of_lt hi]
    have newX : (q k false).val=ix := by simp [q]
    have newY : (q k true).val=iy := by simp [q]
    have st : StrictMono w := by
      apply strictMono_nat_of_lt_succ
      intro i
      by_cases less : i< k
      · rw [before i less.le,before _ (by omega)]
        exact strict (Nat.lt_succ_self _)
      · by_cases same : i=k
        · subst i; rw [before _ le_rfl,next]; exact last ▸ grows
        · simp only [w,if_neg (by omega : ¬i≤ k),if_neg (by omega : ¬i+1≤ k)]
          omega
    refine ⟨w,q,(before _ (by omega)).trans start,st,next,?_,?_,?_⟩
    · intro i hi
      change i< k+1 at hi
      by_cases less : i< k
      · rw [before _ (by omega),prev i less false,prev i less true,
            before _ ((Nat.le_of_lt_succ (p i false).isLt).trans less.le),
            before _ ((Nat.le_of_lt_succ (p i true).isLt).trans less.le),gates i less]
      · have eq : i=k := by omega
        subst i; rw [next,newX,newY,before _ ixk,before _ iyk,ixv,iyv]
    · have ex : ix=k ↔ x=top := by rw [←ixv,←last]; exact strict.injective.eq_iff.symm
      have ey : iy=k ↔ y=top := by rw [←iyv,←last]; exact strict.injective.eq_iff.symm
      change holes q (k+1) = _
      rw [holes,holes_congr k prev,holesEq,newX,newY]
      simp only [ex,ey]
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|mem
      · exact ⟨k+1,le_rfl,next⟩
      · obtain ⟨j,hj,eq⟩ := known z mem
        exact ⟨j,by simp; omega,(before j hj).trans eq⟩

theorem single_exit_rewrite (a : Nat → Nat) (p : Parents) {L k r t : Nat}
    (start : a 0=1) (inc : StrictMono a)
    (gate : ∀ i< L, a (i+1)=a (p i false)+a (p i true))
    (skip : k< r) (receive : r< t) (time : t< L)
    (major : (p r false).val=k) (minor : (p r true).val≤ k)
    (star : (p t false).val=t) (read : k<(p t true).val) (block : (p t true).val≤ r)
    (other : ∀ i, r< i → i< L → i≠t → ∀ b, (p i b).val≤ k ∨ r<(p i b).val) :
    ∃ (d : Nat) (x : Nat→Nat) (q : Parents), d≤ L ∧ holes q d< holes p L ∧ x 0=1 ∧
      StrictMono x ∧ x d=a L ∧ ∀ i< d, x (i+1)=x (q i false)+x (q i true) := by
  obtain ⟨h,old,cert,fewer,size⟩ := single_exit a p start inc gate skip receive time major minor star read block other
  obtain ⟨x,q,base,sorted,en,gates,eq,_⟩ := cert.realize
  exact ⟨old.length,x,q,size,eq ▸ fewer,base,sorted,en,gates⟩

end KSStructural.PhysicalBypass

end

/-! ## PhysicalThree -/
section

namespace KSStructural.PhysicalThree
open KSStructural.Crossings KSStructural.PhysicalBypass KSStructural.PhysicalCrossingBounds
noncomputable section
open Classical

def orient (p : Parents) : Parents := fun i b =>
  if (p i true).val ≤ (p i false).val then p i b else p i (!b)

theorem orient_sides (p : Parents) (i : Nat) :
    ((orient p i false = p i false) ∧ (orient p i true=p i true)) ∨
    ((orient p i false = p i true) ∧ (orient p i true=p i false)) := by
  by_cases h : (p i true).val ≤ (p i false).val <;> simp [orient,h]

theorem ordered (p : Parents) (i : Nat) :
    (orient p i true).val ≤ (orient p i false).val := by
  by_cases h : (p i true).val ≤ (p i false).val
  · simpa [orient,h] using h
  · simp [orient,h]; omega

theorem cnt (p : Parents) (L : Nat) : holes (orient p) L = holes p L := by
  induction L with
  | zero => rfl
  | succ i ih =>
    simp only [holes,ih]
    rcases orient_sides p i with ⟨x,y⟩|⟨x,y⟩ <;> simp only [x,y,or_comm]

theorem edge_mem (p : Parents) {r L : Nat} {e : Edge}
    (c : crossing p r e) (active : 0< paths p (e.1+1) L) : e∈cutSet p r L := by
  apply List.mem_toFinset.mpr
  exact List.count_pos_iff.mp (by rwa [occurrence_count p r e c L])

theorem four_cut_shape (p : Parents) {r L t u : Nat} (cut : r< L) (tL : t< L) (uL : u< L)
    (rt : r< t) (ru : r< u) (ne : t≠u) (b d : Bool) (tb : (p t b).val=r)
    (ub : (p u d).val≤ r) (live : ∀ j, 0< j → j≤ L → 0< paths p j L)
    (size : (cutSet p (r+1) L).card=4) :
    cutSet p (r+1) L = {(r,false),(r,true),(t,b),(u,d)} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro e h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> apply edge_mem p
    · exact ⟨(p r false).isLt,le_rfl⟩
    · exact live _ (by dsimp; omega) (by dsimp; omega)
    · exact ⟨(p r true).isLt,le_rfl⟩
    · exact live _ (by dsimp; omega) (by dsimp; omega)
    · exact ⟨by simp [source,tb],by dsimp; omega⟩
    · exact live _ (by dsimp; omega) (by dsimp; omega)
    · exact ⟨by simp [source]; omega,by dsimp; omega⟩
    · exact live _ (by dsimp; omega) (by dsimp; omega)
  · simp [size,ne,show r≠t by omega,show r≠u by omega]

end
end KSStructural.PhysicalThree

end

/-! ## PhysicalObstruction -/
section

namespace KSStructural.PhysicalObstruction
open KSStructural.Crossings KSStructural.Endpoint KSStructural.PhysicalCrossingBounds
noncomputable section
open Classical

abbrev score (n : Nat) := Nat.log 2 n + Nat.clog 2 (Nat.digits 2 n).sum

private theorem at_self (p : Parents) (i : Nat) : paths p i i=1 := by
  cases i <;> simp [paths]

theorem delete_unused (a : Nat→Nat) (p : Parents) {j L : Nat}
    (start : a 0=1) (gates : ∀ i< L, a (i+1)=a (p i false)+a (p i true))
    (pos : 0< j) (inside : j< L) (unused : ∀ i< L, ∀ b, (p i b).val ≠ j) :
    ∃ u, SiteChain (a L) (L-1) u := by
  let old (i : Nat) := if i< j then i else i+1
  have first : old 0=0 := if_pos pos
  have last : old (L-1)=L := by simp only [old,if_neg (show ¬L-1< j by omega)]; omega
  use fun i => a (old i)
  refine ⟨by simpa only [first] using start,congrArg a last,?_⟩
  intro i hi bound
  let k := old i-1
  have step : k+1=old i := by dsimp [k,old]; split <;> omega
  have small : k< L := by dsimp [k,old]; split <;> omega
  obtain lift : ∀ b, ∃ s< i, old s=(p k b).val := by
    intro b
    have diff := unused k small b
    have lt := (p k b).isLt
    by_cases h : (p k b).val< j
    · exact ⟨_,by dsimp [old] at step; split at step <;> omega,if_pos h⟩
    · refine ⟨(p k b).val-1,?_,?_⟩
      · dsimp [old] at step; split at step <;> omega
      · simp only [old,if_neg (show ¬ (p k b).val-1< j by omega)]; omega
  obtain ⟨x,hx,px⟩ := lift false
  obtain ⟨y,hy,py⟩ := lift true
  exact ⟨x,hx,y,hy,by change a (old i)=a (old x)+a (old y); rw [←step,px,py,gates k small]⟩

theorem paths_dominate (p : Parents) {j h : Nat} (positive : 0< paths p j h) (i : Nat) :
    paths p h i ≤ paths p j i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases eq : i=h
    · subst i; rw [at_self]; omega
    by_cases zero : i< j
    · have bound : j≤ h := by by_contra! lack; rw [paths_before p j h lack] at positive; omega
      simp [paths_before p h i (by omega)]
    by_cases eqj : i=j
    · subst i
      have bound : j≤ h := by by_contra! lack; rw [paths_before p j h lack] at positive; omega
      rw [paths_before p h j (by omega)]; omega
    cases i with
    | zero => omega
    | succ i =>
      rw [paths,if_neg (Ne.symm eq),paths,if_neg (Ne.symm eqj)]
      exact Nat.add_le_add (ih _ (p i false).isLt) (ih _ (p i true).isLt)

theorem has_read (a : Nat→Nat) (p : Parents) {L : Nat}
    (start : a 0=1) (gates : ∀ i< L, a (i+1)=a (p i false)+a (p i true))
    (shorter : Shorter L) (bad : L< score (a L)) (j : Nat) (pos : 0< j) (lt : j< L) :
    ∃ i< L, ∃ b, (p i b).val=j := by
  by_contra! no
  obtain ⟨u,chain⟩ := delete_unused a p start gates pos lt no
  have := shorter _ _ u (by omega) chain
  change score (a L) ≤ L-1 at this
  omega

theorem all_live (a : Nat→Nat) (p : Parents) {L : Nat}
    (start : a 0=1) (gates : ∀ i< L, a (i+1)=a (p i false)+a (p i true))
    (shorter : Shorter L) (bad : L< score (a L)) (j : Nat) (pos : 0< j) (hj : j≤ L) :
    0< paths p j L := by
  induction dist : L-j using Nat.strong_induction_on generalizing j with
  | h k ih =>
    by_cases eq : j=L
    · subst j; rw [at_self]; decide
    obtain ⟨i,hi,b,edge⟩ := has_read a p start gates shorter bad j pos (by omega)
    have before := (p i b).isLt
    have later := ih (L-(i+1)) (by omega) (i+1) (by omega) (by omega) rfl
    have reaches : 0< paths p j (i+1) := by
      rw [paths,if_neg (by omega)]
      have one := at_self p j
      cases b <;> simp_all
    exact Nat.lt_of_lt_of_le later (paths_dominate p reaches L)

def Hole (p : Parents) (i : Nat) : Prop := (p i false).val< i ∧ (p i true).val< i

structure Program (L h : Nat) where
  a : Nat→Nat
  p : Parents
  start : a 0=1
  increasing : StrictMono a
  gate : ∀ i< L, a (i+1)=a (p i false)+a (p i true)
  count : KSStructural.PhysicalBypass.holes p L=h
  bad : L< score (a L)

theorem labelled_site (a : Nat→Nat) (p : Parents) (L : Nat) (start : a 0=1)
    (gates : ∀ i< L, a (i+1)=a (p i false)+a (p i true)) : SiteChain (a L) L a := by
  refine ⟨start,rfl,?_⟩
  intro i low hi
  cases i with
  | zero => omega
  | succ i => exact ⟨_,(p i false).isLt,_,(p i true).isLt,gates i (by omega)⟩

private theorem sorted_form {n d : Nat} (s : Sorted n d) :
    ∃ a : Nat→Nat, a 0=1 ∧ a d=n ∧ StrictMono a ∧ SiteChain n d a := by
  let a (i : Nat) := if h : i≤ d then s.val ⟨i,by omega⟩ else n+(i-d)
  have agree (i : Fin (d+1)) : a i = s.val i := by simp [a,show i.val≤ d by omega]
  have start : a 0=1 := (agree (0 : Fin (d+1))).trans s.start
  have finish : a d=n := (agree (Fin.last d)).trans s.finish
  refine ⟨a,start,finish,strictMono_nat_of_lt_succ (fun i => ?_),start,finish,?_⟩
  · by_cases lt : i< d
    · exact (agree ⟨i,by omega⟩) ▸ (agree ⟨i+1,by omega⟩) ▸
        s.increasing (show (⟨i,by omega⟩ : Fin (d+1)) < ⟨i+1,by omega⟩ from Nat.lt_succ_self _)
    · by_cases eq : i=d
      · subst i; rw [finish]; simp [a]
      · simp [a,show ¬i≤ d by omega,show ¬i+1≤ d by omega]; omega
  · intro i lo hi
    let t : Fin (d+1) := ⟨i,by omega⟩
    obtain ⟨j,hj,k,hk,sum⟩ := s.parents t (by intro z; have := congrArg Fin.val z; change i=0 at this; omega)
    exact ⟨j,hj,k,hk,by rw [agree j,agree k]; exact (agree t).trans sum⟩

theorem least_program (failure : ¬Target) :
    ∃ L h, Shorter L ∧ (∀ k< h, ¬Nonempty (Program L k)) ∧ Nonempty (Program L h) := by
  let fails (k : Nat) := ∃ n a, SiteChain n k a ∧ k< score n
  have ex : ∃ l, fails l := by
    by_contra! no
    apply failure
    intro n _ k a chain
    by_contra! bad
    exact no k ⟨n,a,chain,bad⟩
  let L := Nat.find ex
  have minimal : ∀ k< L, ¬fails k := fun _ hk => Nat.find_min ex hk
  obtain ⟨n,a,chain,bad⟩ := Nat.find_spec ex
  change SiteChain n L a at chain
  change L< score n at bad
  have shorter : Shorter L := by
    intro m k v hk hc
    by_contra! wrong
    exact minimal k hk ⟨m,v,hc,wrong⟩
  obtain ⟨d,short,⟨s⟩⟩ := normalize chain
  obtain ⟨v,start,finish,strict,site⟩ := sorted_form s
  have eq : d=L := by
    by_contra! ne
    have := shorter n d v (by omega) site
    change score n≤ d at this
    omega
  subst d
  obtain ⟨p,gate,_⟩ := site_cut_equations site
  have witness : ∃ h, Nonempty (Program L h) :=
    ⟨_,⟨⟨v,p,start,strict,gate,rfl,finish ▸ bad⟩⟩⟩
  exact ⟨L,Nat.find witness,shorter,fun _ k => Nat.find_min witness k,Nat.find_spec witness⟩

theorem last_hole [Fact KSStructural.PhysicalPieces.CoveredBound] {L h : Nat} (b : Program L h) :
    ∃ i< L, Hole b.p i ∧ ∀ j, i< j → j< L → (b.p j false).val=j ∨ (b.p j true).val=j := by
  let missing := (Finset.range L).filter (Hole b.p)
  by_cases ne : missing.Nonempty
  · let i := missing.max' ne
    have m : i ∈ missing := Finset.max'_mem _ _
    obtain ⟨inside,hole⟩ := Finset.mem_filter.mp m
    refine ⟨i,Finset.mem_range.mp inside,hole,?_⟩
    intro j later limit
    by_contra! no
    have x := (b.p j false).isLt
    have y := (b.p j true).isLt
    have hm : j∈missing := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr limit,by constructor <;> omega⟩
    exact Nat.not_lt_of_ge (Finset.le_max' _ _ hm) later
  · have star : ∀ j, j< L → ∃ k≤ j, b.a (j+1)=b.a j+b.a k := by
      intro j hj
      have hh : ¬Hole b.p j := fun q => ne ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,q⟩⟩
      have x := (b.p j false).isLt
      have y := (b.p j true).isLt
      have sum := b.gate j hj
      by_cases f : (b.p j false).val=j
      · exact ⟨(b.p j true).val,by omega,by simpa only [f] using sum⟩
      · have t : (b.p j true).val=j := by unfold Hole at hh; omega
        exact ⟨(b.p j false).val,by omega,by simpa only [t,Nat.add_comm (b.a (b.p j false))] using sum⟩
    have sl : KSStructural.PhysicalPieces.Slice b.a 0 L 0 := by
      intro j hj
      obtain ⟨k, hk, gate⟩ := star j hj
      exact ⟨k, by simpa using hk, by simpa using gate, Or.inl (Nat.zero_le _)⟩
    have cover := KSStructural.PhysicalPieces.Cover.first sl false (by simp [KSStructural.PhysicalPieces.CanMark])
    exact False.elim (Nat.not_lt_of_ge (KSStructural.PhysicalPieces.covered_chain
      (labelled_site b.a b.p L b.start b.gate) cover) b.bad)

end
end KSStructural.PhysicalObstruction

end

/-! ## PhysicalPeeling -/
section

namespace KSStructural.PhysicalPeeling
open KSStructural.Blocks KSStructural.PhysicalPieces KSStructural.PhysicalObstruction KSStructural.Endpoint

inductive Tail (a : Nat → Nat) : Nat → Nat → Nat → Prop
  | empty (L o : Nat) : Tail a L o L
  | fork {s o n L} (f : Fork) (ok : ForkAt a s o f)
      (ordinary : Slice a (exitIndex s f) n (exitIndex s f-1)) (b : Bool)
      (mark : CanMark a (exitIndex s f) n b)
      (later : Tail a (exitIndex s f+n) (back (exitIndex s f) n b true) L) :
      Tail a s o L

theorem Tail.attach {a s o L} (t : Tail a s o L) (prefix_ : Cover a s o) :
    ∃ u, Cover a L u := by
  induction t with
  | empty => exact ⟨_,prefix_⟩
  | fork f ok sl b mark rest ih => exact ih (.next prefix_ f ok sl b mark)

def Boundary (a : Nat → Nat) (s o : Nat) := o=s ∨ (s=o+1 ∧ a s≠2*a o)

private theorem initial {L h} (q : Program L h) {s o : Nat} (sL : s≤ L) (ports : Boundary q.a s o)
    (chron : ∀ j< s, (q.p j false).val=j ∨ (q.p j true).val=j) : Cover q.a s o := by
  have sl : Slice q.a 0 s 0 := by
    intro j js
    obtain left|right := chron j js
    · refine ⟨(q.p j true).val,by simpa using Nat.le_of_lt_succ (q.p j true).isLt,?_,Or.inl (Nat.zero_le _)⟩
      simpa [left] using q.gate j (by omega)
    · refine ⟨(q.p j false).val,by simpa using Nat.le_of_lt_succ (q.p j false).isLt,?_,Or.inl (Nat.zero_le _)⟩
      rw [Nat.zero_add,Nat.zero_add,q.gate j (by omega),right,Nat.add_comm]
  rcases ports with e|⟨e,nd⟩
  · subst o
    simpa [back] using Cover.first sl false (by simp [CanMark])
  · have valid : CanMark q.a 0 s true := fun _ => ⟨o,e,by simpa using nd⟩
    simpa [back,e] using Cover.first sl true valid

theorem unprocessed_hole [Fact KSStructural.PhysicalPieces.CoveredBound] {L h s o} (q : Program L h) (sL : s≤ L) (ports : Boundary q.a s o)
    (t : Tail q.a s o L) : ∃ j< s, Hole q.p j := by
  by_contra! none
  have chron (j : Nat) (js : j< s) : (q.p j false).val=j ∨ (q.p j true).val=j := by
    have small := none j js
    have f := (q.p j false).isLt
    have tt := (q.p j true).isLt
    unfold Hole at small; omega
  obtain ⟨u,cover⟩ := t.attach (initial q sL ports chron)
  exact Nat.not_lt_of_ge (covered_chain (labelled_site q.a q.p L q.start q.gate) cover) q.bad

end KSStructural.PhysicalPeeling

end

/-! ## PhysicalSix -/
section

namespace KSStructural.PhysicalSix
open KSStructural.Crossings KSStructural.PhysicalCrossingBounds
open KSStructural.Propagation (population population_add_le)

private theorem weighted_bound {n k : Nat} {u : Nat → Nat}
    (hu : KSStructural.Endpoint.SiteChain n k u)
    (hl : Nat.log 2 n + Nat.clog 2 (Nat.digits 2 n).sum ≤ k) :
    population n * 2^n.log2 ≤ 2^k := by
  have v := KSStructural.Endpoint.entry_bounds hu k le_rfl
  rw [hu.2.1] at v
  have hl' : n.log2 ≤ k := by
    have strict : n < 2^(k+1) := by rw [pow_succ]; have := Nat.two_pow_pos k; omega
    have := (Nat.log2_lt (by omega : n ≠ 0)).mpr strict; omega
  have := Nat.mul_le_mul_right (2^n.log2) ((KSStructural.Endpoint.logarithmic_iff hu).mp hl)
  rwa [←Nat.pow_add,Nat.sub_add_cancel hl'] at this

theorem half_of_replay {n k M h : Nat} {u : Nat → Nat} {L : Nat}
    (hu : KSStructural.Endpoint.SiteChain n k u) (shorter : Shorter L) (hk : k< L)
    (margin : k+1+M.log2 ≤ h+n.log2) :
    2*(population n*2^M.log2) ≤ 2^h := by
  have cap := weighted_bound hu (shorter _ _ _ hk hu)
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos n.log2)
  calc
    _ = (population n*2^n.log2)*(2^M.log2*2) := by
      simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    _ ≤ 2^k*(2^M.log2*2) := Nat.mul_le_mul_right _ cap
    _ = 2^(k+M.log2+1) := by rw [pow_succ,Nat.pow_add,Nat.mul_assoc]
    _ ≤ _ := by rw [←Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

theorem grouped_length (a : Nat → Nat) (p : Parents) {i L : Nat}
    (chain : KSStructural.Endpoint.SiteChain (a L) L a)
    (sums : ∀ j< L, a (j+1)=a (p j false)+a (p j true))
    (hi : i< L) (skip : (p i false).val< i ∧ (p i true).val< i)
    (alive : 0< paths p (i+1) L) :
    ∃ k ≤ i+tally (active p (i+1)) L, ∃ u,
       KSStructural.Endpoint.SiteChain (a (i+1)*paths p (i+1) L) k u := by
  let w (j : Nat) := if j< i then a j else 2^(j-i)*a (i+1)
  have old (j : Nat) (h : j< i) : w j=a j := if_pos h
  have wi : w i = a (i+1) := by simp [w]
  have zero : 0< i := by omega
  have hw : KSStructural.Endpoint.SiteChain (w L) L w := by
    refine ⟨(old 0 zero).trans chain.1,rfl,?_⟩
    intro j pos jL
    by_cases lt : j< i
    · obtain ⟨x,hx,y,hy,e⟩ := chain.2.2 j pos jL
      exact ⟨x,hx,y,hy,by rw [old _ lt,old _ (by omega),old _ (by omega),e]⟩
    · by_cases e : j=i
      · subst j
        exact ⟨_,skip.1,_,skip.2,by rw [wi,old _ skip.1,old _ skip.2,sums i hi]⟩
      · refine ⟨j-1,by omega,j-1,by omega,?_⟩
        have h : j-i=(j-1-i)+1 := by omega
        simp only [w,if_neg lt,if_neg (show ¬j-1< i by omega),h,pow_succ]
        rw [Nat.mul_right_comm]; omega
  simpa only [wi] using term_construction w p hw hi.le (Nat.zero_lt_succ i) alive

private theorem six_count {K D G a b c d g A B C E : Nat}
    (size : 8*K≤ G+a+b+c+d) (cg : G<4*K)
    (ca : a<2*K) (cb : b<2*K) (cc : c<2*K) (cd : d<2*K)
    (gc : g≤ D) (ac : A≤ D) (bc : B≤ D) (ck : C≤ D) (dc : E≤ D)
    (gh : 2*K≤ G → 2*g≤ D) (ah : K≤ a → 2*A≤ D) (bh : K≤ b → 2*B≤ D)
    (ch : K≤ c → 2*C≤ D) (dh : K≤ d → 2*E≤ D) :
    g+A+B+C+E ≤ 4*D := by
  by_cases hg : 2*K≤ G <;> by_cases ha : K≤ a <;> by_cases hb : K≤ b <;>
    by_cases hc : K≤ c <;> by_cases hd : K≤ d <;> omega

def Full (p : Parents) (i L : Nat) (e : Edge) : Prop :=
  source p e=i ∧ tally (missed p (i+1) (e.1+1)) L=0

theorem six_or_full (a : Nat → Nat) (p : Parents) {i L : Nat}
    (chain : KSStructural.Endpoint.SiteChain (a L) L a) (shorter : Shorter L)
    (mono : ∀ j k, j≤ k → k≤ L → a j≤ a k)
    (sums : ∀ j< L, a (j+1)=a (p j false)+a (p j true))
    (cut : i< L) (skip : (p i false).val< i ∧ (p i true).val< i)
    (alive : 0< paths p (i+1) L) (route : OneInlet p (i+1) L)
    (six : (cutSet p (i+1) L).card=6) :
    (Nat.log 2 (a L)+Nat.clog 2 (Nat.digits 2 (a L)).sum ≤ L) ∨
      ∃ e ∈ cutSet p (i+1) L, i< e.1 ∧ Full p i L e := by
  classical
  by_cases existsFull : ∃ e ∈ cutSet p (i+1) L, i< e.1 ∧ Full p i L e
  · exact Or.inr existsFull
  left
  let S := cutSet p (i+1) L
  let Y := contribution p a L
  let G := a (i+1)*paths p (i+1) L
  let h := i+tally (inner p (i+1)) L
  let D := 2^h
  let x : Edge := (i,false)
  let y : Edge := (i,true)
  let R := (S.erase x).erase y
  have hm' : S.Nonempty := Finset.card_pos.mp (by change 0<(cutSet p (i+1) L).card; omega)
  obtain ⟨m,hm,top⟩ := Finset.exists_max_image S Y hm'
  let M := Y m
  let K := 2^M.log2
  have apos := (KSStructural.Endpoint.entry_bounds chain L le_rfl).1
  have eq : a L=∑ e ∈ S, Y e := by
    simpa only [S,cutSet,Y,contribution,Nat.mul_comm] using cut_equation p a L (i+1) sums (by omega) cut
  have tensor := S.sum_le_card_nsmul Y M top
  rw [←eq,nsmul_eq_mul,show S.card=6 from six] at tensor
  have mp : M≠0 := by intro z; rw [z,Nat.mul_zero] at tensor; omega
  have mb : M<2*K := by have v := (Nat.log2_lt mp).mp (Nat.lt_succ_self _); rw [pow_succ] at v; dsimp [K]; omega
  have small (e : Edge) (he : e∈S) : Y e<2*K := (top e he).trans_lt mb
  by_cases low : a L < 8*K
  · apply four_to_six a p chain shorter mono sums cut skip alive route (by omega) (by omega) hm
    rw [six]; change a L<2^(M.log2+3)
    rw [Nat.pow_add]; change a L< K*8; omega
  have hx (b : Bool) : (i,b)∈S := by
    apply List.mem_toFinset.mpr
    apply List.count_pos_iff.mp
    rw [occurrence_count p (i+1) (i,b) ⟨(p i b).isLt,le_rfl⟩ L]
    exact alive
  have hy : y∈S.erase x := Finset.mem_erase.mpr ⟨by simp [x,y],hx _⟩
  have rcard : R.card=4 := by
    simp only [R,Finset.card_erase_of_mem hy,Finset.card_erase_of_mem (hx false),x,show S.card=6 from six]
  have join : Y x+Y y=G := by simp only [Y,x,y,G,contribution,source,←Nat.add_mul,sums i cut]
  have sumR : a L=G+∑ e∈R,Y e := by
    rw [eq,←Finset.add_sum_erase S Y (hx false),←Finset.add_sum_erase (S.erase x) Y hy,
      ←Nat.add_assoc,join]
  have valid (e : Edge) (he : e∈R) : e∈S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he)
  have later (e : Edge) (he : e∈R) : i< e.1 := by
    have before := (frontier_crosses p (i+1) L (List.mem_toFinset.mp (valid e he))).1.2
    by_contra! notLater
    have e1 : e.1=i := by omega
    obtain ⟨u,b⟩ := e
    change u=i at e1; subst u
    cases b with
    | false => exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase he)).1 rfl
    | true => exact (Finset.mem_erase.mp he).1 rfl
  have closeGate : h+5 ≤ L := by

    have charge := crossing_charge p (Nat.zero_lt_succ i) route
    rw [if_pos (show i+1 ≤ L from cut)] at charge
    change (allCross p (i+1) L).length + tally (inner p (i+1)) L + min i L ≤ L+1 at charge
    rw [min_eq_left cut.le] at charge
    have subSet : S ⊆ (allCross p (i+1) L).toFinset := by
      intro e he
      obtain ⟨cr,toL⟩ := frontier_crosses p (i+1) L (List.mem_toFinset.mp he)
      exact List.mem_toFinset.mpr (in_allCross p cr toL)
    have cl := (Finset.card_le_card subSet).trans (List.toFinset_card_le _)
    change S.card=6 at six
    dsimp [h]; omega
  have spare : i+tally (inner p (i+1)) L< L := by change h< L; omega
  have baseCap : population G*K≤ D := grouped_cap a p chain shorter mono sums cut skip spare alive hm
  have shift (n : Nat) (ge : K≤ n) : M.log2 ≤ n.log2 := by
    have kp : 0< K := Nat.two_pow_pos _
    exact (Nat.le_log2 (by omega)).mpr ge
  have doubleShift (ge : 2*K≤ G) : M.log2+1≤ G.log2 := by
    have kp : 0< K := Nat.two_pow_pos _
    apply (Nat.le_log2 (by omega)).mpr
    rw [pow_succ]; dsimp [K] at ge; omega
  have headHalf (ge : 2*K≤ G) : 2*(population G*K)≤ D := by
    obtain ⟨k,hk,w,hw⟩ := grouped_length a p chain sums cut skip alive
    have part := tally_partition p (r:=i+1) (t:=i+1) le_rfl L
    have bin := doubleShift ge
    exact half_of_replay hw shorter (by omega) (by dsimp [h]; omega)
  have maxCap (e : Edge) (he : e∈R) : population (Y e)*K≤ D :=
    term_cap a p chain shorter mono sums (by omega) cut (by simpa using spare) (valid e he) hm
  have linkHalf (e : Edge) (he : e∈R) (ge : K≤ Y e) : 2*(population (Y e)*K)≤ D := by
    have cross := frontier_crosses p (i+1) L (List.mem_toFinset.mp (valid e he))
    have ec := cross.1.1
    have et := cross.1.2
    have ev : 0< paths p (e.1+1) L := by
      rw [←occurrence_count p (i+1) e cross.1 L]
      exact List.count_pos_iff.mpr (List.mem_toFinset.mp (valid e he))
    have part := tally_partition p et L
    have no : ¬Full p i L e := fun hf => existsFull ⟨e,valid e he,later e he,hf⟩
    simp only [Full,not_and_or] at no
    obtain ⟨k,hk,w,hw⟩ := term_construction a p chain (by omega : source p e≤ L)
      (Nat.zero_lt_succ e.1) ev
    change k≤ source p e+tally (active p (e.1+1)) L at hk
    have less : k< h := by dsimp [h]; omega
    have bin := shift _ ge
    exact half_of_replay hw shorter (by omega) (by omega)
  obtain ⟨a₁,a₂,a₃,a₄,n12,n13,n14,n23,n24,n34,R_eq⟩ := Finset.card_eq_four.mp rcard
  have h1 : a₁∈R := by simp [R_eq]
  have h2 : a₂∈R := by simp [R_eq]
  have h3 : a₃∈R := by simp [R_eq]
  have h4 : a₄∈R := by simp [R_eq]
  have terms : a L = G+Y a₁+Y a₂+Y a₃+Y a₄ := by
    rw [sumR]; simp [R_eq,n12,n13,n14,n23,n24,n34,Nat.add_assoc]
  have Glt : G<4*K := by have u:=small _ (hx false); have v:=small _ (hx true); change Y x<2*K at u; change Y y<2*K at v; omega
  have fit := six_count (K:=K) (D:=D) (G:=G) (a:=Y a₁) (b:=Y a₂) (c:=Y a₃) (d:=Y a₄)
    (by omega) Glt (small _ (valid _ h1)) (small _ (valid _ h2)) (small _ (valid _ h3)) (small _ (valid _ h4))
    baseCap (maxCap _ h1) (maxCap _ h2) (maxCap _ h3) (maxCap _ h4)
    headHalf (linkHalf _ h1) (linkHalf _ h2) (linkHalf _ h3) (linkHalf _ h4)
  have pop : population (a L) ≤ population G + population (Y a₁)+ population (Y a₂)+
        population (Y a₃)+population (Y a₄) := by
    rw [terms]
    repeat' apply (population_add_le _ _).trans (Nat.add_le_add_right _ _)
    exact le_rfl
  have four : population (a L)*K ≤ 4*D := by
    have pp := Nat.mul_le_mul_right K pop
    simp only [Nat.add_mul] at pp; omega
  have nHigh : (a L).log2≤ M.log2+3 := by
    have lt : a L < 2^(M.log2+4) := by rw [Nat.pow_add]; change a L< K*16; omega
    have := (Nat.log2_lt (by omega : a L≠0)).mpr lt; omega
  have total : population (a L)*2^(a L).log2 ≤ 2^L := calc
    _ ≤ population (a L)*2^(M.log2+3) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) nHigh)
    _ = (population (a L)*K)*8 := by rw [Nat.pow_add]; exact (Nat.mul_assoc _ _ _).symm
    _ ≤ (4*D)*8 := Nat.mul_le_mul_right _ four
    _ = 2^(h+5) := by rw [Nat.pow_add]; change 4*2^h*8=2^h*32; omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) closeGate
  apply (KSStructural.Endpoint.logarithmic_iff chain).mpr
  have sz := (KSStructural.Endpoint.entry_bounds chain L le_rfl).2
  have hi : (a L).log2≤ L := by
    have lt : a L<2^(L+1) := by rw [pow_succ]; have:=Nat.two_pow_pos L; omega
    have := (Nat.log2_lt (by omega : a L≠0)).mpr lt; omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (a L).log2)
  rwa [←Nat.pow_add,Nat.sub_add_cancel hi]

end KSStructural.PhysicalSix

end

/-! ## PhysicalSurplus -/
section

namespace KSStructural.PhysicalSurplus
open KSStructural.Crossings KSStructural.PhysicalCrossingBounds KSStructural.PhysicalBypass KSStructural.PhysicalSix

private theorem absent {f : Nat → Bool} {L : Nat} (zero : tally f L=0) (j : Nat) (hj : j< L) :
    f j=false := by
  induction L with
  | zero => omega
  | succ i ih =>
    simp only [tally] at zero
    by_cases same : j=i
    · subst j; cases h : f i <;> simp_all
    · exact ih (by omega) (by omega)

private def Chron (p : Parents) (i L : Nat) : Prop :=
  ∀ j, i< j → j< L → (p j false).val=j ∨ (p j true).val=j

private theorem other_operand (a : Nat → Nat) (p : Parents) {i L j : Nat}
    (gates : ∀ v< L, a (v+1)=a (p v false)+a (p v true))
    (chron : Chron p i L) (later : i< j) (end_ : j< L) :
    ∃ b : Bool, a (j+1)=a j+a (p j b) ∧ (p j (!b)).val=j := by
  rcases chron j later end_ with h|h
  · exact ⟨true,by simpa [h] using gates j end_,h⟩
  · exact ⟨false,by simpa [h,Nat.add_comm (a (p j false))] using gates j end_,h⟩

theorem surplus_keeps (a : Nat → Nat) (p : Parents) {L i t : Nat} (b : Bool)
    (start : a 0=1) (inc : StrictMono a)
    (gates : ∀ j< L, a (j+1)=a (p j false)+a (p j true))
    (skip : (p i false).val< i ∧ (p i true).val< i)
    (later : i< t) (last_ : t< L)
    (chron : ∀ j, i< j → j< L → (p j false).val=j ∨ (p j true).val=j)
    (full : Full p i L (t,b)) :
    ∃ h old, Built h (a L) old ∧ h< holes p L ∧ old.length=L ∧
      ∀ j≤ L, j≤ i ∨ t< j → a j∈a L::old := by
  have read : (p t b).val=i := full.1
  have none : ∀ j< L, missed p (i+1) (t+1) j=false := absent full.2
  have ignored (j : Nat) (end_ : j< L) (inside : inner p (i+1) j=true) :
      0< paths p (t+1) (p j false) ∧ 0< paths p (t+1) (p j true) := by
    have no := none j end_
    simpa only [missed,inside,Bool.true_and,Bool.not_eq_false',active,decide_eq_true_eq] using no
  have switch : a (t+1)=a t+a i := by
    have eq := gates t last_
    rcases chron t later last_ with h|h <;> cases b <;> simp_all [Nat.add_comm]
  have before (j : Nat) (ij : i< j) (jt : j< t) :
      ∃ v≤ i, a (j+1)=a j+a v := by
    obtain ⟨d,eq,top⟩ := other_operand a p gates chron ij (by omega : j< L)
    refine ⟨(p j d).val,?_,eq⟩
    by_contra! hi
    have inside : inner p (i+1) j=true := by
      apply decide_eq_true
      cases d <;> simp_all <;> omega
    have act := ignored j (by omega) inside
    have z := paths_before p (t+1) (p j false).val (by have := (p j false).isLt; omega)
    omega
  have safe (j : Nat) (tj : t< j) (jl : j< L) :
      ∃ v≤ j, (v≤ i ∨ t< v) ∧ a (j+1)=a j+a v := by
    obtain ⟨d,eq,top⟩ := other_operand a p gates chron (by omega) jl
    refine ⟨(p j d).val,Nat.le_of_lt_succ (p j d).isLt,?_,eq⟩
    by_cases saved : (p j d).val ≤ i
    · exact Or.inl saved
    right
    have inside : inner p (i+1) j=true := by
      apply decide_eq_true
      cases d <;> simp_all <;> omega
    have act := ignored j jl inside
    by_contra! ht
    have z := paths_before p (t+1) (p j d).val (by omega)
    cases d <;> omega
  obtain ⟨h,old,base,budget,len,known⟩ := prefix_built a p L start inc gates i (by omega)
  have hstep : holes p i + 1=holes p (i+1) := by
    rw [holes,if_neg (show ¬((p i false).val=i ∨ (p i true).val=i) by omega)]
  have hm : Monotone (holes p) :=
    monotone_nat_of_le_succ (fun j => by simp only [holes]; omega)
  have better : h< holes p L := by have := hm (show i+1 ≤ L by omega); omega
  let pieces := [a (p i false),a (p i true)]
  obtain ⟨shifted,first,newLen,keep⟩ := append_values base pieces (by
    intro x hx
    simp only [pieces,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact known _ skip.1.le
    · exact known _ skip.2.le)
  have firstVal : a i+pieces.sum=a (i+1)+a i := by
    simp [pieces,gates i (by omega),Nat.add_comm]
  rw [firstVal] at first keep
  have shiftedRun : ∀ j, i< j → j≤ t →
    ∃ old', Built h (a j+a i) old' ∧ old'.length=j+1 ∧
      ∀ v≤ i, a v∈(a j+a i)::old' := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro ij jt
      by_cases init : j=i
      · subst j
        refine ⟨shifted,first,?_,fun v hv => keep _ (known v hv)⟩
        simp only [pieces,List.length_cons,List.length_nil] at newLen; omega
      · obtain ⟨old',prev,olen,mem⟩ := ih (by omega) (by omega)
        obtain ⟨v,vi,eq⟩ := before j (by omega) (by omega)
        obtain ⟨next,cert,nlen,held⟩ := append_values prev [a v] (by simpa using mem v vi)
        have ne : a j+a i+[a v].sum=a (j+1)+a i := by rw [eq]; simp [Nat.add_right_comm]
        rw [ne] at cert held
        exact ⟨next,cert,by simp at nlen; omega,fun q hq => held _ (mem q hq)⟩
  obtain ⟨old',prev,olen,mem⟩ := shiftedRun t later le_rfl
  rw [←switch] at prev mem
  have tail : ∀ j, t< j → j≤ L →
    ∃ more, Built h (a j) more ∧ more.length=j ∧
      ∀ v≤ j, v≤ i ∨ t< v → a v∈a j::more := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro tj jl
      by_cases init : j=t
      · subst j
        refine ⟨old',prev,olen,?_⟩
        intro v hv ok
        rcases ok with vi|tv
        · exact mem v vi
        · have eq : v=t+1 := by omega
          simp [eq]
      · obtain ⟨more,tree,ml,seen⟩ := ih (by omega) (by omega)
        obtain ⟨v,vj,ok,eq⟩ := safe j (by omega) (by omega)
        obtain ⟨next,cert,nlen,held⟩ := append_values tree [a v] (by simpa using seen v vj ok)
        have ne : a j+[a v].sum=a (j+1) := by simp [eq]
        rw [ne] at cert held
        refine ⟨next,cert,by simp at nlen; omega,?_⟩
        intro s sj os
        by_cases prev' : s≤ j
        · exact held _ (seen s prev' os)
        · have eq' : s=j+1 := by omega
          simp [eq']
  obtain ⟨more,cert,fin,history⟩ := tail L last_ le_rfl
  exact ⟨h,more,cert,better,fin,history⟩

end KSStructural.PhysicalSurplus

end

/-! ## PhysicalFive -/
section

namespace KSStructural.PhysicalFive
open KSStructural.Crossings KSStructural.PhysicalCrossingBounds KSStructural.PhysicalObstruction KSStructural.PhysicalSix KSStructural.Propagation
noncomputable section
open Classical

theorem reaches_through {L h i u} {q : Program L h}
    (chron : ∀ j, i< j → j< u → (q.p j false).val=j ∨ (q.p j true).val=j)
    {s : Nat} (late : i< s) (j : Nat) (after : s≤ j) (end_ : j≤ u) : 0< paths q.p s j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases eq : s=j+1
    · simp [paths,eq]
    · have earlier := ih (by omega) (by omega)
      rw [paths,if_neg eq]
      rcases chron j (by omega) (by omega) with f|t
      · rw [f]; omega
      · rw [t]; omega

structure FiveInputs {L h} (q : Program L h) (i : Nat) : Prop where
  atGate : i< L
  skip : Hole q.p i
  shorter : Shorter L
  live : ∀ j, 0< j → j≤ L → 0< paths q.p j L
  high : ∀ m∈cutSet q.p (i+1) L, 2^((contribution q.p q.a L m).log2+3)≤ q.a L
  route : OneInlet q.p (i+1) L
  noFull : ∀ e∈cutSet q.p (i+1) L, i< e.1 → ¬Full q.p i L e
  reaches : ∀ e∈cutSet q.p (i+1) L, ∀ f∈cutSet q.p (i+1) L,
    i< e.1 → e.1< f.1 → 0< paths q.p (e.1+1) (f.1+1)

theorem increasing_sources_of_cut {L h i} {q : Program L h} (ob : FiveInputs q i)
    (card : (cutSet q.p (i+1) L).card=5) {e f : Edge}
    (he : e∈cutSet q.p (i+1) L) (hf : f∈cutSet q.p (i+1) L) (late : i< e.1)
    (order : e.1< f.1) : source q.p e < source q.p f := by
  by_contra! nested
  let S := cutSet q.p (i+1) L
  let Y := contribution q.p q.a L
  let G := q.a (i+1)*paths q.p (i+1) L
  let H := i+tally (inner q.p (i+1)) L
  let D := 2^H
  let x : Edge := (i,false)
  let y : Edge := (i,true)
  have hx (b : Bool) : (i,b)∈S := by
    apply List.mem_toFinset.mpr
    apply List.count_pos_iff.mp
    rw [occurrence_count q.p (i+1) (i,b) ⟨(q.p i b).isLt,le_rfl⟩ L]
    exact ob.live _ (Nat.zero_lt_succ _) ob.atGate
  have hy : y∈S.erase x := Finset.mem_erase.mpr ⟨by simp [x,y],hx _⟩
  obtain ⟨m,hm,top⟩ := Finset.exists_max_image S Y ⟨_,hx false⟩
  let M := Y m
  let K := 2^M.log2
  have ml : M<2*K := by
    by_cases z : M=0
    · simp [K,z]
    · have v := (Nat.log2_lt z).mp (Nat.lt_succ_self _); rw [pow_succ] at v; dsimp [K]; omega
  have small (b : Edge) (mem : b∈S) : Y b<2*K := (top b mem).trans_lt ml
  have size : 8*K≤ q.a L := by
    have z := ob.high m hm
    simpa [K,M,Y,Nat.pow_add,Nat.mul_comm] using z
  let R := (S.erase x).erase y
  have er {b : Edge} (l : i< b.1) (s : b∈S) : b∈R := by
    apply Finset.mem_erase.mpr; refine ⟨fun eq => ?_,?_⟩
    · subst b; exact (Nat.lt_irrefl _ l)
    · exact Finset.mem_erase.mpr ⟨fun eq => by subst b; exact Nat.lt_irrefl _ l,s⟩
  have em := er late he
  have fm : f∈R.erase e := Finset.mem_erase.mpr ⟨fun eq => by subst f; omega,er (late.trans order) hf⟩
  have one : ((R.erase e).erase f).card=1 := by
    rw [Finset.card_erase_of_mem fm,Finset.card_erase_of_mem em]
    simp [R,Finset.card_erase_of_mem hy,Finset.card_erase_of_mem (hx false),x,show S.card=5 from card]
  obtain ⟨z,zonly⟩ := Finset.card_eq_one.mp one
  have zr : z∈R := by
    have m' : z∈(R.erase e).erase f := by simp [zonly]
    exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase m')
  have zs : z∈S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase zr)
  have zl : i< z.1 := by
    have lb := (frontier_crosses q.p (i+1) L (List.mem_toFinset.mp zs)).1.2
    by_contra! notLater
    obtain ⟨t,b⟩ := z
    have eq : t=i := by change i+1≤ t+1 at lb; change t≤ i at notLater; omega
    subst t
    cases b with
    | false => exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase zr)).1 rfl
    | true => exact (Finset.mem_erase.mp zr).1 rfl
  have site := labelled_site q.a q.p L q.start q.gate
  have qeq := cut_equation q.p q.a L (i+1) q.gate (Nat.zero_lt_succ _) ob.atGate
  have eq : q.a L=∑ b∈S,Y b := by simpa only [S,cutSet,Y,contribution,Nat.mul_comm] using qeq
  have joined : Y x+Y y=G := by simp only [Y,x,y,G,contribution,source,←Nat.add_mul,q.gate i ob.atGate]
  have total : q.a L=G+(Y e+Y f)+Y z := by
    have a := Finset.add_sum_erase S Y (hx false)
    have b := Finset.add_sum_erase (S.erase x) Y hy
    have c := Finset.add_sum_erase R Y em
    have d := Finset.add_sum_erase (R.erase e) Y fm
    rw [zonly,Finset.sum_singleton] at d
    rw [eq,←a,←b,←Nat.add_assoc,joined,←c,←d]; omega
  have room : H+4≤ L := by
    have charge := crossing_charge q.p (Nat.zero_lt_succ i) ob.route
    rw [if_pos (show i+1≤ L from ob.atGate)] at charge
    change (allCross q.p (i+1) L).length+tally (inner q.p (i+1)) L+min i L≤ L+1 at charge
    rw [min_eq_left ob.atGate.le] at charge
    have within : S ⊆ (allCross q.p (i+1) L).toFinset := by
      intro g hg
      obtain ⟨cr,toL⟩ := frontier_crosses q.p (i+1) L (List.mem_toFinset.mp hg)
      exact List.mem_toFinset.mpr (in_allCross q.p cr toL)
    have c := (Finset.card_le_card within).trans (List.toFinset_card_le _)
    change S.card=5 at card
    dsimp [H]; omega
  have relative (b : Edge) (mem : b∈S) (past : i< b.1) : source q.p b+tally (active q.p (b.1+1)) L< H := by
    have cr := (frontier_crosses q.p (i+1) L (List.mem_toFinset.mp mem)).1
    have part := tally_partition q.p cr.2 L
    have no := ob.noFull _ mem past
    simp only [Full,not_and_or] at no
    have before := cr.1; dsimp [H]; omega
  have shift (n : Nat) (ge : K≤ n) : M.log2≤ n.log2 :=
    (Nat.le_log2 (by have := Nat.two_pow_pos M.log2; dsimp [K] at ge; omega)).mpr ge
  have shift2 (n : Nat) (ge : 2*K≤ n) : M.log2+1≤ n.log2 := by
    apply (Nat.le_log2 (by have := Nat.two_pow_pos M.log2; dsimp [K] at ge; omega)).mpr
    rw [pow_succ]; dsimp [K] at ge; omega
  have es := small _ he; have fs := small _ hf; have zz := small _ zs
  have gl : G<4*K := by have v := small _ (hx false); have u := small _ (hx true); change Y x<2*K at v; change Y y<2*K at u; omega
  have headHalf : 2*(population G*K)≤ D := by
    obtain ⟨k,hk,v,ok⟩ := grouped_length q.a q.p site q.gate ob.atGate ob.skip (ob.live _ (by omega) ob.atGate)
    have part := tally_partition q.p (r:=i+1) (t:=i+1) le_rfl L
    have gain := shift2 G (by omega)
    exact half_of_replay ok ob.shorter (by dsimp [H] at room; omega) (by dsimp [H]; omega)
  have zcap : population (Y z)*K≤ D := term_cap q.a q.p site ob.shorter
    (fun j k le _ => q.increasing.monotone le) q.gate (by omega) ob.atGate (by change H< L; omega) zs hm
  have zzHalf (large : K≤ Y z) : 2*(population (Y z)*K)≤ D := by
    have cr := frontier_crosses q.p (i+1) L (List.mem_toFinset.mp zs)
    obtain ⟨k,hk,v,ok⟩ := term_construction q.a q.p site (cr.1.1.le.trans (cr.1.2.trans cr.2))
      (Nat.zero_lt_succ z.1) (ob.live _ (by omega) cr.2)
    have gain := shift _ large
    change k≤ source q.p z+tally (active q.p (z.1+1)) L at hk
    change KSStructural.Endpoint.SiteChain (Y z) k v at ok
    have cost := relative z zs zl
    exact half_of_replay ok ob.shorter (by omega) (by omega)
  have ec := frontier_crosses q.p (i+1) L (List.mem_toFinset.mp he)
  have fc := frontier_crosses q.p (i+1) L (List.mem_toFinset.mp hf)
  have zero := paths_before q.p (e.1+1) (source q.p f) (by have z := fc.1.1; omega)
  have inact : active q.p (e.1+1) f.1=false := by
    rcases f with ⟨t,b⟩
    cases b <;> simp only [source] at zero <;> simp [active,zero]
  obtain ⟨k,hk,v,ok⟩ := paired_construction q.a q.p site (ec.1.1.le.trans (ec.1.2.trans ec.2))
    nested (Nat.zero_lt_succ e.1) (Nat.succ_lt_succ order) (ob.reaches e he f hf late order)
    inact (ob.live _ (by omega) ec.2)
  let pair := Y e+Y f
  change KSStructural.Endpoint.SiteChain pair k v at ok
  change k≤ source q.p e+tally (active q.p (e.1+1)) L+1 at hk
  have less := relative e he late
  have bh : k≤ H := by omega
  have bins : K≤ pair := by dsimp [pair]; omega
  have pc : population pair*K≤ D := by
    have gain := shift _ bins
    have c := half_of_replay (h:=H+1) ok ob.shorter (by omega) (by omega : k+1+M.log2≤ H+1+pair.log2)
    rw [pow_succ] at c; change 2*(population pair*K)≤ D*2 at c; omega
  have pcHalf (ge : 2*K≤ pair) : 2*(population pair*K)≤ D := by
    have gain := shift2 _ ge
    exact half_of_replay ok ob.shorter (by omega) (by omega)
  have capped : population (q.a L)*K≤2*D := by
    have pop : population (q.a L) ≤ population G+population pair+population (Y z) := by
      rw [total]; exact (population_add_le _ _).trans (Nat.add_le_add_right (population_add_le _ _) _)
    have pp := Nat.mul_le_mul_right K pop
    simp only [Nat.add_mul] at pp
    by_cases highZ : K≤ Y z
    · have := zzHalf highZ; omega
    · have large : 2*K≤ pair := by dsimp [pair]; omega
      have := pcHalf large; omega
  have caplog : (q.a L).log2≤ M.log2+3 := by
    have lt : q.a L<2^(M.log2+4) := by rw [Nat.pow_add]; change q.a L< K*16; omega
    have := (Nat.log2_lt (by have := (KSStructural.Endpoint.entry_bounds site L le_rfl).1; omega : q.a L≠0)).mpr lt; omega
  have fin : population (q.a L)*2^(q.a L).log2≤2^L := calc
    _ ≤ population (q.a L)*2^(M.log2+3) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) caplog)
    _ = (population (q.a L)*K)*8 := by rw [Nat.pow_add]; exact (Nat.mul_assoc _ _ _).symm
    _ ≤ (2*D)*8 := Nat.mul_le_mul_right _ capped
    _ = 2^(H+4) := by rw [Nat.pow_add]; change 2*2^H*8=2^H*16; omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) room
  have logL : (q.a L).log2≤ L := by
    have sz := (KSStructural.Endpoint.entry_bounds site L le_rfl).2
    have lt : q.a L<2^(L+1) := by rw [pow_succ]; have := Nat.two_pow_pos L; omega
    have := (Nat.log2_lt (by have := (KSStructural.Endpoint.entry_bounds site L le_rfl).1; omega : q.a L≠0)).mpr lt; omega
  apply Nat.not_lt_of_ge _ q.bad
  apply (KSStructural.Endpoint.logarithmic_iff site).mpr
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (q.a L).log2)
  rwa [←Nat.pow_add,Nat.sub_add_cancel logL]

end
end KSStructural.PhysicalFive

end

/-! ## PhysicalTopSplit -/
section

namespace KSStructural.PhysicalTopSplit
open KSStructural.Crossings KSStructural.PhysicalBypass KSStructural.PhysicalObstruction

private def reindex (d t j : Nat) : Nat := if j≤ d then j else if j≤ t then j-1 else j

private def values (a : Nat → Nat) (z d t j : Nat) : Nat :=
  if j≤ d then a j else if j< t then a (j+1) else if j=t then a t+a z else a j

private theorem recover (a : Nat → Nat) (z d t j : Nat) (_time : d+1< t) (ne : j≠d+1) :
    values a z d t (reindex d t j) = a j := by
  by_cases first : j≤ d
  · simp [values,reindex,first]
  by_cases second : j≤ t
  · simp only [reindex,if_neg first,if_pos second,values,if_neg (show ¬j-1≤ d by omega),
      if_pos (show j-1< t by omega),show j-1+1=j by omega]
  · simp [reindex,values,first,second,show ¬j< t by omega,show j≠t by omega]

theorem split_with_map (a : Nat → Nat) (p : Parents) {d t L : Nat} (seed : a 0=1) (inc : StrictMono a)
    (gates : ∀ j< L, a (j+1)=a (p j false)+a (p j true))
    (hole : Hole p (d+1)) (time : d+1< t) (finish : t< L)
    (chron : ∀ j, d+1< j → j< L → (p j false).val=j ∨ (p j true).val=j)
    (used : ∃ b, (p t b).val=d+1)
    (only : ∀ j b, d+1< j → j< L → (p j b).val=d+1 → j=t) :
    ∃ v q, v 0=1 ∧ StrictMono v ∧ v L=a L ∧
      (∀ j< L, v (j+1)=v (q j false)+v (q j true)) ∧
      holes q L ≤ holes p L ∧
      (∀ j, d< j → j< L → (q j false).val=j) ∧
      (∀ j≤ L, j≠d+1 → ∃ k≤ L, v k=a j) := by
  let z := (p d false).val
  let w := (p d true).val
  let v := values a z d t
  have zOld : z≤ d := Nat.le_of_lt_succ (p d false).isLt
  have wOld : w≤ d := Nat.le_of_lt_succ (p d true).isLt
  have zsum : a (d+1)=a z+a w := gates d (by omega)
  have atUse : a (t+1)=a t+a (d+1) := by
    obtain ⟨b,eq⟩ := used
    have val := gates t finish
    rcases chron t time finish with h|h
    · cases b
      · omega
      · rwa [h,eq] at val
    · cases b
      · rw [eq,h] at val
        exact val.trans (Nat.add_comm _ _)
      · omega
  have first (j : Nat) (hj : j≤ d) : v j=a j := if_pos hj
  have middle (j : Nat) (dj : d< j) (jt : j< t) : v j=a (j+1) := by
    simp [v,values,Nat.not_le.mpr dj,jt]
  have bridge : v t=a t+a z := by simp [v,values,show ¬t≤ d by omega]
  have last (j : Nat) (tj : t< j) : v j=a j := by
    simp [v,values,show ¬j≤ d by omega,show ¬j< t by omega,show j≠t by omega]
  have pos (j : Nat) : 0< a j := by have := inc.monotone (Nat.zero_le j); omega
  have vMono : StrictMono v := by
    apply strictMono_nat_of_lt_succ
    intro j
    by_cases old : j< d
    · rw [first _ old.le,first _ (by omega)]; exact inc (Nat.lt_succ_self _)
    by_cases endOld : j=d
    · subst j; rw [first _ le_rfl,middle _ (by omega) time]; exact inc (by omega)
    by_cases before : j+1< t
    · rw [middle _ (by omega) (by omega),middle _ (by omega) before]; exact inc (by omega)
    by_cases toT : j+1=t
    · rw [middle _ (by omega) (by omega),toT,bridge]; have := pos z; omega
    by_cases atT : j=t
    · subst j; rw [bridge,last _ (by omega),atUse,zsum]; have := pos w; omega
    rw [last _ (by omega),last _ (by omega)]; exact inc (by omega)
  have minor (j : Nat) (dj : d+1< j) (jl : j< L) :
      ∃ b, a (j+1)=a j+a (p j b) := by
    rcases chron j dj jl with e|e
    · exact ⟨true,by simpa [e] using gates j jl⟩
    · exact ⟨false,by simpa [e,Nat.add_comm (a (p j false))] using gates j jl⟩
  have steps (j : Nat) : ∃ l r : Fin (j+1),
      (j< d → l=p j false ∧ r=p j true) ∧ (j< L → v (j+1)=v l+v r) ∧
      (d< j → j< L → l.val=j) := by
    by_cases old : j< d
    · refine ⟨p j false,p j true,fun _ => ⟨rfl,rfl⟩,?_,fun dj _ => by omega⟩
      intro jl
      rw [first _ (by omega),first _ (by have := (p j false).isLt; omega),
          first _ (by have := (p j true).isLt; omega),gates j jl]
    by_cases cut : j=d
    · subst j
      have x : (p (d+1) false).val≤ d := by have := hole.1; omega
      have y : (p (d+1) true).val≤ d := by have := hole.2; omega
      refine ⟨⟨_,Nat.lt_succ_of_le x⟩,⟨_,Nat.lt_succ_of_le y⟩,by omega,?_,by omega⟩
      intro _
      change v (d+1)=v (p (d+1) false) + v (p (d+1) true)
      rw [middle _ (by omega) time,first _ x,first _ y,gates (d+1) (by omega)]
    by_cases jl : j< L
    · suffices ∃ x≤ j, v (j+1)=v j+v x by
        obtain ⟨x,hx,ex⟩ := this
        exact ⟨⟨j,by omega⟩,⟨x,by omega⟩,by omega,fun _ => ex,fun _ _ => rfl⟩
      by_cases before : j+1< t
      · obtain ⟨b,eq⟩ := minor (j+1) (by omega) (by omega)
        let x := (p (j+1) b).val
        have xj := Nat.le_of_lt_succ (p (j+1) b).isLt
        have ne : x≠d+1 := fun e => (Nat.ne_of_lt before) (only _ b (by omega) (by omega) e)
        refine ⟨reindex d t x,?_,?_⟩
        · dsimp [reindex,x]; split <;> (try split) <;> omega
        · rw [middle _ (by omega) before,middle _ (by omega) (by omega)]
          exact eq.trans (congrArg (a (j+1) + ·) (recover a z d t x time ne).symm)
      by_cases atT : j+1=t
      · refine ⟨z,by omega,?_⟩
        rw [atT,bridge,middle _ (by omega) (by omega),atT,first _ zOld]
      by_cases isT : j=t
      · subst j
        refine ⟨w,by omega,?_⟩
        rw [last _ (by omega),atUse,zsum,bridge,first _ wOld,Nat.add_assoc]
      · obtain ⟨b,eq⟩ := minor j (by omega) jl
        let x := (p j b).val
        have xj := Nat.le_of_lt_succ (p j b).isLt
        have ne : x≠d+1 := fun e => isT (only _ b (by omega) jl e)
        refine ⟨reindex d t x,?_,?_⟩
        · dsimp [reindex,x]; split <;> (try split) <;> omega
        · rw [last _ (by omega),last _ (by omega)]
          exact eq.trans (congrArg (a j + ·) (recover a z d t x time ne).symm)
    · exact ⟨0,0,by omega,by omega,by omega⟩
  choose lp rp agreed gl major using steps
  let q : Parents := fun j b => if b then rp j else lp j
  have same : ∀ j≤ d, holes q j=holes p j := by
    intro j
    induction j with
    | zero => simp [holes]
    | succ j ih =>
      intro hi; obtain ⟨l,r⟩ := agreed j (by omega)
      simp only [holes,q,Bool.false_eq_true,↓reduceIte,l,r,ih (by omega)]
  have aft : ∀ j, d< j → j≤ L → holes q j=holes q (d+1) := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro dj jl
      by_cases e : j=d
      · rw [e]
      · have yes : (q j false).val=j ∨ (q j true).val=j := Or.inl (major j (by omega) (by omega))
        rw [holes,if_pos yes,Nat.add_zero,ih (by omega) (by omega)]
  have hm : Monotone (holes p) := monotone_nat_of_le_succ (fun j => by simp only [holes]; omega)
  have posHole : holes p (d+2)=holes p (d+1)+1 := by
    rw [holes,if_neg (show ¬((p (d+1) false).val=d+1 ∨ (p (d+1) true).val=d+1) by have := hole.1; have := hole.2; omega)]
  refine ⟨v,q,(first _ (by omega)).trans seed,vMono,last _ finish,gl,?_,major,?_⟩
  swap
  · intro j hj ne
    refine ⟨reindex d t j,?_,recover a z d t j time ne⟩
    dsimp [reindex]; split <;> (try split) <;> omega
  rw [aft L (by omega) le_rfl,holes,same d le_rfl]
  have p1 := hm (show d≤ d+1 by omega)
  have p2 := hm (show d+2≤ L by omega)
  split <;> omega

end KSStructural.PhysicalTopSplit

end

/-! ## PhysicalAttach -/
section

namespace KSStructural.PhysicalAttach
open KSStructural.Crossings KSStructural.PhysicalBypass KSStructural.PhysicalObstruction

def Read (p : Parents) (t L j : Nat) : Prop :=
  j≤ t ∧ ∃ g, t≤ g ∧ g< L ∧ ∃ b, (p g b).val=j

structure Splice (a u : Nat → Nat) (p q : Parents) (t k L : Nat) where
  val : Nat → Nat
  parents : Parents
  index : Nat → Nat
  inc : StrictMono val
  prefVal : ∀ j≤ k, val j=u j
  prefParents : ∀ j< k, ∀ b, parents j b=q j b
  prefixRead : ∀ j, Read p t L j → index j≤ k ∧ val (index j)=a j
  joins : index t=k
  suffixIndex : ∀ s, index (t+s)=k+s
  suffixVal : ∀ s, val (k+s)=a (t+s)
  suffixSlot : ∀ s, t+s< L → ∀ b, (parents (k+s) b).val=index (p (t+s) b)
  suffixStar : ∀ s, t+s< L → ∀ b, (parents (k+s) b).val=k+s ↔ (p (t+s) b).val=t+s
  gate : ∀ j< k+(L-t), val (j+1)=val (parents j false)+val (parents j true)
  count : ∀ s, t+s≤ L → holes parents (k+s)+holes p t=holes q k+holes p (t+s)

theorem reattach (a u : Nat → Nat) (p q : Parents) {t k L : Nat}
    (whole : t≤ L) (inc : StrictMono a) (newInc : StrictMono u)
    (eq : u k=a t) (oldGate : ∀ j< L, a (j+1)=a (p j false)+a (p j true))
    (newGate : ∀ j< k, u (j+1)=u (q j false)+u (q j true))
    (available : ∀ j, Read p t L j → ∃ x≤ k, u x=a j) :
    Nonempty (Splice a u p q t k L) := by
  classical
  let v (j : Nat) := if j≤ k then u j else a (t+(j-k))
  have pref (j : Nat) (h : j≤ k) : v j=u j := if_pos h
  have suff (s : Nat) : v (k+s)=a (t+s) := by
    cases s with
    | zero => simpa using (pref k le_rfl).trans eq
    | succ s => simp [v]
  have newMono : StrictMono v := by
    apply strictMono_nat_of_lt_succ
    intro j
    by_cases pre : j< k
    · rw [pref _ pre.le,pref _ (by omega)]; exact newInc (Nat.lt_succ_self _)
    · obtain ⟨s,es⟩ : ∃ s, j=k+s := ⟨j-k,by omega⟩
      rw [es,suff,show k+s+1=k+(s+1) by omega,suff]; exact inc (by omega)
  let idx (j : Nat) := if t≤ j then k+(j-t) else
    if h : Read p t L j then (available j h).choose else 0
  have after (s : Nat) : idx (t+s)=k+s := by simp [idx]
  have join : idx t=k := by simpa using after 0
  have covered (j : Nat) (h : Read p t L j) : idx j≤ k ∧ v (idx j)=a j := by
    by_cases atJoin : j=t
    · subst j; exact ⟨join.le,by rw [join,pref k le_rfl,eq]⟩
    have no : ¬t≤ j := by have := h.1; omega
    simp only [idx,if_neg no,dif_pos h]
    obtain ⟨bound,val⟩ := (available j h).choose_spec
    exact ⟨bound,(pref _ bound).trans val⟩
  have readSlot (s : Nat) (end_ : t+s< L) (b : Bool) : idx (p (t+s) b) ≤ k+s ∧
      v (idx (p (t+s) b))=a (p (t+s) b) := by
    let j := (p (t+s) b).val
    have ord : j≤ t+s := Nat.le_of_lt_succ (p (t+s) b).isLt
    by_cases old : j≤ t
    · obtain ⟨l,h⟩ := covered j ⟨old,t+s,by omega,end_,b,rfl⟩
      exact ⟨by change idx j ≤ k+s; omega,h⟩
    · let z := j-t
      have ej : j=t+z := by dsimp [z]; omega
      change idx j≤ k+s ∧ v (idx j)=a j
      rw [ej,after,suff]; exact ⟨by omega,rfl⟩
  let P : Parents := fun j b => if before : j< k then q j b else
    if e : t+(j-k)< L then
      ⟨idx (p (t+(j-k)) b),by
        have h := (readSlot (j-k) e b).1
        omega⟩
    else 0
  have oldSlots (j : Nat) (h : j< k) (b : Bool) : P j b=q j b := by simp [P,h]
  have newSlots (s : Nat) (end_ : t+s< L) (b : Bool) :
      (P (k+s) b).val=idx (p (t+s) b) := by
    simp [P,end_]
    exact congrArg (fun j => idx (p (t+j) b)) (show k+s-k=s by omega)
  have sameStar (s : Nat) (end_ : t+s< L) (b : Bool) :
      (P (k+s) b).val=k+s ↔ (p (t+s) b).val=t+s := by
    rw [newSlots s end_ b]
    have e := (readSlot s end_ b).2
    constructor
    · intro hi
      rw [hi,suff] at e
      exact inc.injective e.symm
    · intro hi
      rw [hi,after]
  have gate (j : Nat) (end_ : j< k+(L-t)) : v (j+1)=v (P j false)+v (P j true) := by
    by_cases pre : j< k
    · rw [oldSlots _ pre,oldSlots _ pre,pref _ (by omega),
        pref _ (by have := (q j false).isLt; omega),pref _ (by have := (q j true).isLt; omega),newGate j pre]
    · let s := j-k
      have ej : j=k+s := by dsimp [s]; omega
      have st : t+s< L := by dsimp [s]; omega
      rw [ej,newSlots s st false,newSlots s st true,(readSlot s st false).2,(readSlot s st true).2,
        show k+s+1=k+(s+1) by omega,suff]
      exact oldGate _ st
  have countPref (j : Nat) (hj : j≤ k) : holes P j=holes q j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [holes,holes,oldSlots j (by omega),oldSlots j (by omega),ih (by omega)]
  have count (s : Nat) (end_ : t+s≤ L) : holes P (k+s)+holes p t=holes q k+holes p (t+s) := by
    induction s with
    | zero => simp [countPref]
    | succ s ih =>
      change holes P ((k+s)+1)+holes p t=holes q k+holes p ((t+s)+1)
      simp only [holes,sameStar s (by omega) false,sameStar s (by omega) true]
      have h := ih (by omega)
      split <;> omega
  exact ⟨⟨v,P,idx,newMono,pref,oldSlots,covered,join,after,suff,newSlots,sameStar,gate,count⟩⟩

theorem top_under_suffix (a : Nat → Nat) (p : Parents) {d t L : Nat}
    (start : a 0=1) (inc : StrictMono a)
    (gate : ∀ j< L, a (j+1)=a (p j false)+a (p j true))
    (hole : Hole p (d+1)) (time : d+1< t) (finish : t< L)
    (chron : ∀ j, d+1< j → j≤ t → (p j false).val=j ∨ (p j true).val=j)
    (used : ∃ b, (p t b).val=d+1)
    (only : ∀ j b, d+1< j → j< L → (p j b).val=d+1 → j=t) :
    ∃ u q, u 0=1 ∧ (∀ j, d< j → j≤ t → (q j false).val=j) ∧
      ∃ S : Splice a u p q (t+1) (t+1) L, holes S.parents L≤ holes p L := by
  obtain ⟨u,q,one,up,eq,nGate,fewer,star,kept⟩ := KSStructural.PhysicalTopSplit.split_with_map a p
    start inc (L:=t+1) (fun j jl => gate j (by omega)) hole time (by omega)
    (fun j dj jt => chron j dj (by omega)) used (fun j b dj jt => only j b dj (by omega))
  have avail (j : Nat) (hj : Read p (t+1) L j) : ∃ k≤ t+1, u k=a j := by
    apply kept j hj.1
    obtain ⟨v,tv,vl,b,read⟩ := hj.2
    intro eq
    have := only v b (by omega) vl (read.trans eq)
    omega
  obtain ⟨S⟩ := reattach a u p q finish inc up eq gate nGate avail
  have budget := S.count (L-(t+1)) (by omega)
  rw [show t+1+(L-(t+1))=L by omega] at budget
  simp only [Nat.succ_eq_add_one] at budget fewer
  exact ⟨u,q,one,fun j dj jt => star j dj (by omega),S,by omega⟩

private theorem absent {f : Nat → Bool} {L : Nat} (h : KSStructural.PhysicalCrossingBounds.tally f L=0) :
    ∀ j< L, f j=false := by
  induction L with
  | zero => omega
  | succ i ih =>
    intro j hj
    simp only [KSStructural.PhysicalCrossingBounds.tally] at h
    by_cases e : j=i
    · subst j; cases z : f i <;> simp_all
    · exact ih (by omega) j (by omega)

private theorem tally_zero {f : Nat → Bool} (k : Nat) (h : ∀ j< k, f j=false) :
    KSStructural.PhysicalCrossingBounds.tally f k=0 := by
  induction k with
  | zero => rfl
  | succ j ih =>
    simp [KSStructural.PhysicalCrossingBounds.tally,h j (by omega),ih (fun n hn => h n (by omega))]

private theorem disjoint_seed (p : Parents) {r s u L : Nat} (rs : r≤ s) (su : s< u) (_sp : 0< s)
    (uz : paths p s u=0) (all : ∀ j< L, KSStructural.PhysicalCrossingBounds.inner p r j=true →
      KSStructural.PhysicalCrossingBounds.active p s j=true) :
    ∀ j≤ L, 0< paths p u j → paths p s j=0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro jb reach
    by_cases e : j=u
    · simpa only [e] using uz
    by_cases before : j< u
    · have := paths_before p u j before; omega
    cases j with
    | zero => omega
    | succ j =>
      have u_ne : u≠j+1 := by omega
      have s_ne : s≠j+1 := by omega
      rw [paths,if_neg u_ne] at reach
      rw [paths,if_neg s_ne]
      have branch (b : Bool) (bpos : 0< paths p u (p j b)) : paths p s (p j (!b))=0 := by
        have z := ih _ (p j b).isLt ((p j b).isLt.le.trans jb) bpos
        by_contra! hp
        have pastU : u≤(p j b).val := by
          by_contra! low; have := paths_before p u (p j b).val low; omega
        have pastS : s≤(p j (!b)).val := by
          by_contra! low; have := paths_before p s (p j (!b)).val low; omega
        have inner : KSStructural.PhysicalCrossingBounds.inner p r j=true := by
          apply decide_eq_true
          cases b <;> simp_all <;> omega
        have act := all j (by omega) inner
        simp only [KSStructural.PhysicalCrossingBounds.active,decide_eq_true_eq] at act
        cases b <;> omega
      by_cases hp : 0< paths p u (p j false)
      · have z := ih _ (p j false).isLt ((p j false).isLt.le.trans jb) hp
        have w := branch false hp
        change paths p s (p j true)=0 at w
        omega
      · have tp : 0< paths p u (p j true) := by omega
        have z := ih _ (p j true).isLt ((p j true).isLt.le.trans jb) tp
        have w := branch true tp
        change paths p s (p j false)=0 at w
        omega

theorem full_protects_reads (p : Parents) {i t L : Nat} {b : Bool} (later : i< t) (time : t< L)
    (full : KSStructural.PhysicalSix.Full p i L (t,b))
    (live : ∀ j, t< j → j≤ L → 0< paths p j L) :
    ∀ x, Read p (t+1) L x → x≤ i ∨ t< x := by
  have none := absent full.2
  have act (j : Nat) (end_ : j< L) (ins : KSStructural.PhysicalCrossingBounds.inner p (i+1) j=true) :
      KSStructural.PhysicalCrossingBounds.active p (t+1) j=true := by
    have e := none j end_
    simpa only [KSStructural.PhysicalCrossingBounds.missed,ins,Bool.true_and,Bool.not_eq_false'] using e
  have positive (j : Nat) (tj : t< j) (end_ : j≤ L) : 0< paths p (t+1) j := by
    by_contra! z
    by_cases eq : t+1=j
    · subst j; simp [paths] at z
    · have disj := disjoint_seed p (r:=i+1) (s:=t+1) (u:=j) (by omega) (by omega) (by omega)
          (by omega) act L le_rfl (live _ tj end_)
      have := live (t+1) (by omega) time
      omega
  intro x h
  obtain ⟨j,tj,jl,d,read⟩ := h.2
  by_contra! fail
  have zp : paths p (t+1) (p j d)=0 := paths_before _ _ _ (by rw [read]; omega)
  have jp := positive (j+1) (by omega) jl
  rw [paths,if_neg (show t+1≠j+1 by omega)] at jp
  have other : 0< paths p (t+1) (p j (!d)) := by cases d <;> simp_all
  have after : t+1≤(p j (!d)).val := by
    by_contra! lo; have := paths_before p (t+1) (p j (!d)).val lo; omega
  have ins : KSStructural.PhysicalCrossingBounds.inner p (i+1) j=true := by
    apply decide_eq_true; cases d <;> simp_all <;> omega
  have good := act j jl ins
  simp only [KSStructural.PhysicalCrossingBounds.active,decide_eq_true_eq] at good
  cases d <;> omega

theorem surplus_under_suffix (a : Nat → Nat) (p : Parents) {L i t : Nat} (b : Bool)
    (start : a 0=1) (inc : StrictMono a)
    (gates : ∀ j< L, a (j+1)=a (p j false)+a (p j true))
    (skip : (p i false).val< i ∧ (p i true).val< i) (later : i< t) (time : t< L)
    (chron : ∀ j, i< j → j≤ t → (p j false).val=j ∨ (p j true).val=j)
    (full : KSStructural.PhysicalSix.Full p i L (t,b))
    (live : ∀ j, t< j → j≤ L → 0< paths p j L) :
    ∃ u q, u 0=1 ∧
      ∃ S : Splice a u p q (t+1) (t+1) L, holes S.parents L< holes p L := by
  have none := absent full.2
  have localFull : KSStructural.PhysicalSix.Full p i (t+1) (t,b) :=
    ⟨full.1,tally_zero _ (fun j hj => none j (by omega))⟩
  obtain ⟨h,old,tree,less,sz,known⟩ := KSStructural.PhysicalSurplus.surplus_keeps a p b start inc
    (L:=t+1) (fun j jl => gates j (by omega)) skip later (by omega) (fun j ij jt => chron j ij (by omega))
    localFull
  obtain ⟨u,q,one,up,en,eq,holesEq,memory⟩ := tree.realize
  rw [sz] at en eq holesEq memory
  have avail (j : Nat) (hj : Read p (t+1) L j) : ∃ z≤ t+1, u z=a j :=
    memory _ (known j hj.1 (full_protects_reads p later time full live j hj))
  obtain ⟨S⟩ := reattach a u p q time inc up en gates eq avail
  have budget := S.count (L-(t+1)) (by omega)
  rw [show t+1+(L-(t+1))=L by omega] at budget
  simp only [Nat.succ_eq_add_one] at budget less holesEq
  exact ⟨u,q,one,S,by omega⟩

theorem accessible_at_most_five {L h i : Nat} (w : Program L h) (shorter : KSStructural.PhysicalCrossingBounds.Shorter L)
    (fewer : ∀ k< h, ¬Nonempty (Program L k))
    (cut : i< L) (skip : Hole w.p i)
    (route : KSStructural.PhysicalCrossingBounds.OneInlet w.p (i+1) L)
    (through : ∀ g b, i< g → g< L → (w.p g b).val=i → ∀ j, i< j → j≤ g →
      (w.p j false).val=j ∨ (w.p j true).val=j) :
    (KSStructural.PhysicalCrossingBounds.cutSet w.p (i+1) L).card≤5 := by
  by_contra! big
  have site := labelled_site w.a w.p L w.start w.gate
  have mono : ∀ j k, j≤ k → k≤ L → w.a j≤ w.a k := fun _ _ hj _ => w.increasing.monotone hj
  have live := all_live w.a w.p w.start w.gate shorter w.bad
  by_cases high : 7≤(KSStructural.PhysicalCrossingBounds.cutSet w.p (i+1) L).card
  · exact (Nat.not_lt_of_ge (KSStructural.PhysicalCrossingBounds.seven_crossings w.a w.p site shorter mono
        w.gate (Nat.zero_lt_succ i) cut high route)) w.bad
  have six : (KSStructural.PhysicalCrossingBounds.cutSet w.p (i+1) L).card=6 := by omega
  rcases KSStructural.PhysicalSix.six_or_full w.a w.p site shorter mono w.gate cut skip
    (live _ (Nat.zero_lt_succ _) cut) route six with solved|ex
  · exact (Nat.not_lt_of_ge solved) w.bad
  obtain ⟨⟨t,b⟩,ht,time,full⟩ := ex
  have tl := (frontier_crosses w.p (i+1) L (List.mem_toFinset.mp ht)).2
  change t+1≤ L at tl
  have read : (w.p t b).val=i := full.1
  obtain ⟨u,q,one,S,less⟩ := surplus_under_suffix w.a w.p b w.start w.increasing w.gate skip
    time tl (through t b time tl read) full (fun j tj jl => live j (by omega) jl)
  have end_ := S.suffixVal (L-(t+1))
  have size : t+1+(L-(t+1))=L := by omega
  rw [size] at end_
  have gate := S.gate
  rw [size] at gate
  have start : S.val 0=1 := (S.prefVal 0 (by omega)).trans one
  have bad : L< score (S.val L) := by rw [end_]; exact w.bad
  exact fewer _ (less.trans_le w.count.le) ⟨⟨S.val,S.parents,start,S.inc,gate,rfl,bad⟩⟩

theorem sealed_at_most_five {L h i u : Nat} (w : Program L h) (shorter : KSStructural.PhysicalCrossingBounds.Shorter L)
    (fewer : ∀ k< h, ¬Nonempty (Program L k)) (cut : i< L) (skip : Hole w.p i)
    (chron : ∀ j, i< j → j≤ u → j< L →
      (w.p j false).val=j ∨ (w.p j true).val=j)
    (sealed : ∀ j, i< j → u< j → j< L → ∀ b, i<(w.p j b).val) :
    (KSStructural.PhysicalCrossingBounds.cutSet w.p (i+1) L).card≤5 := by
  apply accessible_at_most_five w shorter fewer cut skip
  · intro j ij jl
    by_cases old : j≤ u
    · rcases chron j ij old jl with a|a
      · exact Or.inl (by rw [a]; exact ij)
      · exact Or.inr (by rw [a]; exact ij)
    · exact Or.inl (sealed j ij (by omega) jl false)
  · intro g b ig gl read j ij jg
    have ug : g≤ u := by
      by_contra! e
      have := sealed g ig e gl b; omega
    exact chron j ij (by omega) (by omega)

end KSStructural.PhysicalAttach

end

/-! ## PhysicalFiveSealed -/
section

namespace KSStructural.PhysicalFiveSealed
open KSStructural.Crossings KSStructural.PhysicalObstruction KSStructural.PhysicalSix KSStructural.PhysicalFive KSStructural.PhysicalAttach
open KSStructural.PhysicalCrossingBounds

def Chron (p : Parents) (i u L : Nat) : Prop :=
  ∀ j, i< j → j≤ u → j< L → (p j false).val=j ∨ (p j true).val=j

def Sealed (p : Parents) (i u L : Nat) : Prop :=
  ∀ j, i< j → u< j → j< L → ∀ b, i<(p j b).val

theorem before_boundary {L i u} {p : Parents} (sealed : Sealed p i u L)
    {e : Edge} (he : e∈cutSet p (i+1) L) (after : i< e.1) : e.1≤ u := by
  obtain ⟨cr,tl⟩ := frontier_crosses p (i+1) L (List.mem_toFinset.mp he)
  by_contra! beyond
  have low := cr.1
  have hi := sealed e.1 after beyond tl e.2
  change (p e.1 e.2).val< i+1 at low
  omega

theorem one_inlet {p : Parents} {i u L} (chron : Chron p i u L) (sealed : Sealed p i u L) :
    OneInlet p (i+1) L := by
  intro j ij jl
  by_cases old : j≤ u
  · rcases chron j ij old jl with a|a
    · exact Or.inl (by rw [a]; exact ij)
    · exact Or.inr (by rw [a]; exact ij)
  · exact Or.inl (sealed j ij (by omega) jl false)

theorem no_full {L h i u : Nat} (w : Program L h) (shorter : Shorter L)
    (fewer : ∀ k< h, ¬Nonempty (Program L k)) (skip : Hole w.p i)
    (chron : Chron w.p i u L) (sealed : Sealed w.p i u L)
    {e : Edge} (mem : e∈cutSet w.p (i+1) L) (after : i< e.1) : ¬Full w.p i L e := by
  rcases e with ⟨t,b⟩
  intro full
  have tl := (frontier_crosses w.p (i+1) L (List.mem_toFinset.mp mem)).2
  change t+1≤ L at tl
  have boundary : t≤ u := before_boundary sealed mem after
  have live := all_live w.a w.p w.start w.gate shorter w.bad
  obtain ⟨v,q,one,S,less⟩ := surplus_under_suffix w.a w.p b w.start w.increasing w.gate skip
    after tl (fun j ij jt => chron j ij (jt.trans boundary) (by omega)) full
    (fun j tj jl => live j (by omega) jl)
  have size : t+1+(L-(t+1))=L := by omega
  have end_ := S.suffixVal (L-(t+1))
  have gate := S.gate
  rw [size] at end_ gate
  exact fewer _ (less.trans_le w.count.le) ⟨⟨S.val,S.parents,(S.prefVal 0 (by omega)).trans one,
    S.inc,gate,rfl,end_ ▸ w.bad⟩⟩

theorem sealed_increasing_sources {L h i u} (w : Program L h) (shorter : Shorter L)
    (fewer : ∀ k< h, ¬Nonempty (Program L k)) (cut : i< L) (skip : Hole w.p i)
    (chron : Chron w.p i u L) (sealed : Sealed w.p i u L)
    (card : (cutSet w.p (i+1) L).card=5) {e f : Edge}
    (he : e∈cutSet w.p (i+1) L) (hf : f∈cutSet w.p (i+1) L) (late : i< e.1)
    (order : e.1< f.1) : source w.p e < source w.p f := by
  have live := all_live w.a w.p w.start w.gate shorter w.bad
  have route := one_inlet chron sealed
  apply increasing_sources_of_cut (q:=w) (i:=i) ?_ card he hf late order
  refine ⟨cut,skip,shorter,live,?_,route,fun _ h l => no_full w shorter fewer skip chron sealed h l,?_⟩
  · intro m hm
    by_contra! low
    have v := four_to_six w.a w.p (labelled_site w.a w.p L w.start w.gate) shorter
      (fun _ _ le _ => w.increasing.monotone le) w.gate cut skip (live _ (by omega) cut) route
      (by omega) (by omega) hm (by simpa [card] using low)
    exact Nat.not_lt_of_ge v w.bad
  · intro e _ f mf ie ef
    have end_ := (frontier_crosses w.p (i+1) L (List.mem_toFinset.mp mf)).2
    have bound := before_boundary sealed mf (ie.trans ef)
    exact reaches_through (q:=w) (u:=f.1+1) (fun j ij jf => chron j ij (by omega) (by omega))
      (by omega) _ (by omega) le_rfl

end KSStructural.PhysicalFiveSealed

end

/-! ## PhysicalHoleProfile -/
section

namespace KSStructural.PhysicalHoleProfile
open KSStructural.Crossings KSStructural.PhysicalObstruction KSStructural.PhysicalCrossingBounds KSStructural.PhysicalAttach
open KSStructural.PhysicalFiveSealed KSStructural.Endpoint KSStructural.PhysicalBypass
noncomputable section
open Classical

def profile (p : Parents) : Nat → Nat
  | 0 => 0
  | j+1 => profile p j + if Hole p j then 2^j else 0

theorem profile_lt (p : Parents) (k : Nat) : profile p k < 2^k := by
  induction k with
  | zero => simp [profile]
  | succ k ih => rw [profile,pow_succ]; split <;> omega

theorem monotone_profile (p : Parents) : Monotone (profile p) := by
  apply monotone_nat_of_le_succ
  intro i; rw [profile]; omega

theorem no_holes_from {p : Parents} {i n : Nat} (lo : i≤ n)
    (none : ∀ j, i≤ j → j< n → ¬Hole p j) : profile p n=profile p i := by
  induction n with
  | zero => have := Nat.le_zero.mp lo; subst i; rfl
  | succ n ih =>
    by_cases eq : i=n+1
    · rw [eq]
    · rw [profile,if_neg (none n (by omega) (by omega)),Nat.add_zero]
      exact ih (by omega) (fun j ij jn => none j ij (by omega))

theorem suffix_order {p q : Parents} {i L} (cut : i≤ L) (less : profile q i< profile p i)
    (same : ∀ j, i≤ j → j< L → (Hole q j ↔ Hole p j)) : profile q L< profile p L := by
  induction L with
  | zero => have := Nat.le_zero.mp cut; subst i; exact less
  | succ L ih =>
    by_cases eq : i=L+1
    · rwa [eq] at less
    · have prev := ih (by omega) (fun j ij jl => same j ij (by omega))
      rw [profile,profile,same L (by omega) (by omega)]
      omega

structure Minimal {L h} (w : Program L h) : Prop where
  shorter : Shorter L
  fewer : ∀ k< h, ¬Nonempty (Program L k)
  least : ∀ c : Program L h, profile w.p L≤ profile c.p L

theorem target_iff : Target ↔ ¬∃ (L h : Nat) (w : Program L h), Minimal w := by
  constructor
  · intro ks ⟨L,h,w,_⟩
    exact Nat.not_lt_of_ge (ks _ (by have := (entry_bounds (labelled_site w.a w.p L w.start w.gate) L le_rfl).1; omega)
      L w.a (labelled_site w.a w.p L w.start w.gate)) w.bad
  · intro none
    by_contra fail
    obtain ⟨L,h,shorter,fewer,⟨w⟩⟩ := least_program fail
    let attained (k : Nat) := ∃ v : Program L h, profile v.p L=k
    have ex : ∃ k, attained k := ⟨_,w,rfl⟩
    obtain ⟨v,eq⟩ := Nat.find_spec ex
    exact none ⟨L,h,v,shorter,fewer,fun d => eq ▸ Nat.find_min' ex ⟨d,rfl⟩⟩

theorem twice {L h i u} {w : Program L h} (m : Minimal w) (cut : i< L) (skip : Hole w.p i)
    (chron : Chron w.p i u L) (sealed : Sealed w.p i u L) :
    ∃ t< L, ∃ v< L, i< t ∧ t< v ∧ ∃ b d : Bool, (w.p t b).val=i ∧ (w.p v d).val=i := by
  obtain ⟨t,tL,b,read⟩ := has_read w.a w.p w.start w.gate m.shorter w.bad i
    (Nat.zero_lt_of_lt skip.1) cut
  have later (j : Nat) (c : Bool) (eq : (w.p j c).val=i) : i< j := by
    have sz := (w.p j c).isLt
    have non : i≠j := by intro z; subst j; cases c <;> obtain ⟨a,b⟩ := skip <;> omega
    omega
  have it := later t b read
  have within : t≤ u := by by_contra! tu; have := sealed t it tu tL b; omega
  by_cases other : ∃ v< L, v≠t ∧ ∃ d, (w.p v d).val=i
  · obtain ⟨v,vL,ne,d,eq⟩ := other
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact ⟨v,vL,t,tL,later _ _ eq,lt,d,b,eq,read⟩
    · exact ⟨t,tL,v,vL,it,gt,b,d,read,eq⟩
  · cases i with
    | zero => exact False.elim (Nat.not_lt_zero _ skip.1)
    | succ i =>
      have only (j : Nat) (c : Bool) (_ : i+1< j) (end_ : j< L) (eq : (w.p j c).val=i+1) : j=t := by
        by_contra ne; exact other ⟨j,end_,ne,c,eq⟩
      obtain ⟨v,p,one,star,S,le⟩ := top_under_suffix w.a w.p w.start w.increasing w.gate skip it tL
        (fun j ij jt => chron j ij (jt.trans within) (by omega)) ⟨b,read⟩ only
      have size : t+1+(L-(t+1))=L := by omega
      have fin := S.suffixVal (L-(t+1))
      have eq := S.gate
      rw [size] at fin eq
      let c : Program L (holes S.parents L) := ⟨S.val,S.parents,(S.prefVal 0 (by omega)).trans one,
        S.inc,eq,rfl,fin ▸ w.bad⟩
      have newEq : profile S.parents (t+1)=profile S.parents (i+1) := by
        apply no_holes_from (by omega)
        intro j ji jt ⟨f,_⟩
        have l := S.prefParents j jt false
        rw [l,star j ji (by omega)] at f
        omega
      have own : 2^(i+1)≤ profile w.p (i+1+1) := by rw [profile,if_pos skip]; omega
      have orig := monotone_profile w.p (show i+1+1≤ t+1 by omega)
      have lo := profile_lt S.parents (i+1)
      have decrease := suffix_order (p:=w.p) (q:=S.parents) (i:=t+1) (L:=L) tL (by omega) (by
        intro j tj jL
        have jt : t+1+(j-(t+1))=j := by omega
        have same (b : Bool) : (S.parents j b).val=j ↔ (w.p j b).val=j := by
          exact Eq.mp (congrArg (fun k => (S.parents k b).val=k ↔ (w.p k b).val=k) jt)
            (S.suffixStar (j-(t+1)) (by omega) b)
        have cutF := (w.p j false).isLt; have cutT := (w.p j true).isLt
        have newF := (S.parents j false).isLt; have newT := (S.parents j true).isLt
        have f := same false; have v := same true
        unfold Hole; omega)
      rw [w.count] at le
      rcases lt_or_eq_of_le le with low|same
      · exact False.elim (m.fewer _ low ⟨c⟩)
      · exact False.elim (Nat.not_le.mpr decrease (m.least
          ⟨S.val,S.parents,c.start,c.increasing,c.gate,same,c.bad⟩))

theorem four {L h i u} {w : Program L h} (m : Minimal w) (cut : i< L) (skip : Hole w.p i)
    (chron : Chron w.p i u L) (sealed : Sealed w.p i u L) :
    (cutSet w.p (i+1) L).card=4 ∧
    ∃ t< L, ∃ v< L, i< t ∧ t< v ∧ ∃ b d : Bool, (w.p t b).val=i ∧ (w.p v d).val=i ∧
      cutSet w.p (i+1) L={(i,false),(i,true),(t,b),(v,d)} := by
  obtain ⟨t,tL,v,vL,it,tv,b,d,xt,xv⟩ := twice m cut skip chron sealed
  have live := all_live w.a w.p w.start w.gate m.shorter w.bad
  have member (g : Nat) (z : Bool) (ig : i≤ g) (gl : g< L) (src : (w.p g z).val≤ i) :
      (g,z)∈cutSet w.p (i+1) L :=
    KSStructural.PhysicalThree.edge_mem _ ⟨by change (w.p g z).val< i+1; omega,by dsimp; omega⟩
      (live _ (by dsimp; omega) (by dsimp; omega))
  have x := member i false le_rfl cut skip.1.le
  have y := member i true le_rfl cut skip.2.le
  have z := member t b it.le tL xt.le
  have s := member v d (it.trans tv).le vL xv.le
  let S : Finset Edge := {(i,false),(i,true),(t,b),(v,d)}
  have card : S.card=4 := by simp [S,it.ne,tv.ne,(it.trans tv).ne]
  have subset : S⊆cutSet w.p (i+1) L := by
    intro e he
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl
    · exact x
    · exact y
    · exact z
    · exact s
  have lower := Finset.card_le_card subset
  have upper := sealed_at_most_five w m.shorter m.fewer cut skip chron sealed
  have four : (cutSet w.p (i+1) L).card=4 := by
    by_contra neq
    have five : (cutSet w.p (i+1) L).card=5 := by omega
    have contra := sealed_increasing_sources w m.shorter m.fewer cut skip chron sealed five z s it tv
    change (w.p t b).val<(w.p v d).val at contra
    omega
  exact ⟨four,t,tL,v,vL,it,tv,b,d,xt,xv,
    KSStructural.PhysicalThree.four_cut_shape _ cut tL vL it (it.trans tv) tv.ne b d xt xv.le live four⟩

end
end KSStructural.PhysicalHoleProfile

end

/-! ## PhysicalLayers -/
section

namespace KSStructural.PhysicalLayers
open KSStructural.Crossings KSStructural.PhysicalCrossingBounds
open KSStructural.Propagation (population population_add_le)
noncomputable section
open Classical

def big (p : Parents) (i : Nat) := max (p i false).val (p i true).val
def side (p : Parents) (i : Nat) := min (p i false).val (p i true).val

theorem bounds (p : Parents) (i : Nat) : side p i ≤ big p i ∧ big p i ≤ i := by
  have x := (p i false).isLt
  have y := (p i true).isLt
  simp only [side,big]; omega

theorem split_pair (p : Parents) (i : Nat) (f : Nat→Nat) :
    f (big p i)+f (side p i) = f (p i false)+f (p i true) := by
  unfold big side
  by_cases le : (p i true).val≤(p i false).val
  · rw [max_eq_left le,min_eq_right le]
  · have lt : (p i false).val≤(p i true).val := by omega
    rw [max_eq_right lt,min_eq_left lt,Nat.add_comm]

def base (p : Parents) (k r : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => if k≤ i ∧ i< r then base p k r (big p i)
    else base p k r (p i false) + base p k r (p i true)
termination_by i => i
decreasing_by all_goals first | exact Nat.lt_succ_of_le (bounds p _).2 | exact (p _ _).isLt

private theorem same_prefix (a : Nat→Nat) (p : Parents) {k r L : Nat} (start : a 0=1)
    (gates : ∀ i< L, a (i+1)=a (p i false)+a (p i true)) (kL : k≤ L) :
    ∀ j≤ k, base p k r j = a j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => intro _; simpa [base] using start.symm
    | succ i =>
      intro h
      rw [base,if_neg (by omega),gates i (by omega),
        ih _ (p i false).isLt (by have := (p i false).isLt; omega),
        ih _ (p i true).isLt (by have := (p i true).isLt; omega)]

theorem sides_in_prefix (a : Nat→Nat) (p : Parents) {k r L : Nat} (cut : r< L) (inc : StrictMono a)
    (gates : ∀ i< L, a (i+1)=a (p i false)+a (p i true)) (major : big p r=k) :
    ∀ i< r, side p i ≤ k := by
  have head : a (r+1) ≤ a k+a k := by
    rw [gates r cut,←split_pair p r a,major]
    exact Nat.add_le_add_left (inc.monotone (major ▸ (bounds p r).1)) _
  intro i ir
  have strict := inc (show i+1< r+1 by omega)
  rw [gates i (by omega),←split_pair p i a] at strict
  have s := inc.monotone (bounds p i).1
  by_contra! no
  have t := inc no; omega

theorem base_large (a : Nat→Nat) (p : Parents) {k r L : Nat} (cut : r< L) (kr : k< r)
    (start : a 0=1) (inc : StrictMono a)
    (gates : ∀ i< L, a (i+1)=a (p i false)+a (p i true)) :
    ∀ x, k< x → x≤ r → a k < 2*base p k r x := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    cases x with
    | zero => omega
    | succ i =>
      intro low hi
      rw [base,if_pos (by omega)]
      have old := (bounds p i).2
      by_cases first : big p i≤ k
      · rw [same_prefix a p start gates (by omega) _ first]
        have lt := inc low
        rw [gates i (by omega),←split_pair p i a] at lt
        have t := inc.monotone (bounds p i).1
        omega
      · exact ih _ (by omega) (by omega) (by omega)

theorem base_factor (a : Nat→Nat) (p : Parents) {k r L : Nat} (cut : r< L) (kr : k< r)
    (start : a 0=1) (inc : StrictMono a)
    (gates : ∀ i< L, a (i+1)=a (p i false)+a (p i true)) (major : big p r=k) :
    ∀ x≤ L, a x ≤ 4*base p k r x := by
  have head : a (r+1) ≤ a k+a k := by
    rw [gates r cut,←split_pair p r a,major]
    exact Nat.add_le_add_left (inc.monotone (major ▸ (bounds p r).1)) _
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro within
    by_cases pref : x≤ k
    · rw [same_prefix a p start gates (by omega) _ pref]; omega
    by_cases bypass : x≤ r
    · have large := base_large a p cut kr start inc gates x (by omega) bypass
      have small := inc (show x< r+1 by omega)
      omega
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x≠0)
    rw [base,if_neg (by omega),gates i (by omega)]
    have l := ih _ (p i false).isLt (by have := (p i false).isLt; omega)
    have u := ih _ (p i true).isLt (by have := (p i true).isLt; omega)
    omega

theorem layers_identity (a : Nat→Nat) (p : Parents) {k r L : Nat} (cut : r< L)
    (kr : k< r) (start : a 0=1) (inc : StrictMono a)
    (gates : ∀ i< L, a (i+1)=a (p i false)+a (p i true)) (major : big p r=k) :
    ∀ x≤ L, a x = base p k r x + ∑ i∈Finset.Ico k r, a (side p i)*paths p (i+1) x := by
  let m := Finset.Ico k r
  let fee := fun i => a (side p i)
  have unfoldAt (i j) : paths p (i+1) (j+1) =
      (if i=j then 1 else 0) + paths p (i+1) (p j false) + paths p (i+1) (p j true) := by
    by_cases e : i=j
    · subst j
      simp [paths,paths_before p _ _ (p i false).isLt,paths_before p _ _ (p i true).isLt]
    · simp [paths,e]
  have step (j) : (∑ i∈m, fee i*paths p (i+1) (j+1)) =
    (if j∈m then fee j else 0) + (∑ i∈m, fee i*paths p (i+1) (p j false)) +
      (∑ i∈m, fee i*paths p (i+1) (p j true)) := by
    simp only [unfoldAt,Nat.mul_add,Finset.sum_add_distrib,mul_ite,Nat.mul_one,Nat.mul_zero]
    rw [Finset.sum_ite_eq']
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro within
    cases x with
    | zero =>
      simp [base,paths,start]
    | succ i =>
      change a (i+1)=base p k r (i+1)+(∑ j∈m, fee j*paths p (j+1) (i+1))
      rw [step,base,gates i (by omega)]
      have l := ih _ (p i false).isLt (by have := (p i false).isLt; omega)
      have u := ih _ (p i true).isLt (by have := (p i true).isLt; omega)
      change a _=base p k r _+(∑ j∈m, fee j*paths p (j+1) (p i false)) at l
      change a _=base p k r _+(∑ j∈m, fee j*paths p (j+1) (p i true)) at u
      by_cases erased : k≤ i ∧ i< r
      · have member : i∈m := Finset.mem_Ico.mpr erased
        rw [if_pos erased,if_pos member]
        have same := same_prefix a p start gates (r:=r) (by omega : k≤ L) _ (sides_in_prefix a p cut inc gates major i erased.2)
        have pair := split_pair p i (base p k r)
        rw [same] at pair
        dsimp [fee] at *
        omega
      · rw [if_neg erased,if_neg (show i∉m from fun h => erased (Finset.mem_Ico.mp h))]
        omega

private def used (k r i : Nat) := i-(min i r-k)

private theorem base_program (p : Parents) (k r i : Nat) :
    ∃ u : Nat→Nat, KSStructural.Endpoint.SiteChain (u (used k r i)) (used k r i) u ∧
      ∀ j≤ i, ∃ z≤ used k r i, u z=base p k r j := by
  induction i with
  | zero => exact ⟨fun _ => 1,⟨rfl,rfl,by intro i low hi; simp [used] at hi; omega⟩,by simp [used,base]⟩
  | succ i ih =>
    obtain ⟨u,chain,store⟩ := ih
    by_cases er : k≤ i ∧ i< r
    · have eq : used k r (i+1)=used k r i := by dsimp [used]; omega
      rw [eq]
      refine ⟨u,chain,?_⟩
      intro j hj
      by_cases prev : j≤ i
      · exact store j prev
      · have atGate : j=i+1 := by omega
        rw [atGate,base,if_pos er]
        exact store _ (bounds p i).2
    · have eq : used k r (i+1)=used k r i+1 := by dsimp [used]; omega
      rw [eq]
      obtain ⟨x,hx,ex⟩ := store _ (Nat.le_of_lt_succ (p i false).isLt)
      obtain ⟨y,hy,ey⟩ := store _ (Nat.le_of_lt_succ (p i true).isLt)
      obtain ⟨v,chain',agree,out⟩ := KSStructural.PhysicalCrossingBounds.extend chain hx hy
      refine ⟨v,chain',?_⟩
      intro j hj
      by_cases prev : j≤ i
      · obtain ⟨z,hz,id⟩ := store j prev
        exact ⟨z,by omega,(agree z hz).trans id⟩
      · have atGate : j=i+1 := by omega
        exact ⟨_,le_rfl,by rw [atGate,base,if_neg er,out,ex,ey]⟩

theorem base_construct (p : Parents) {k r L : Nat} (cut : r≤ L) :
    ∃ d≤ L-(r-k), ∃ u, KSStructural.Endpoint.SiteChain (base p k r L) d u := by
  obtain ⟨v,h,known⟩ := base_program p k r L
  obtain ⟨d,hd,e⟩ := known L le_rfl
  refine ⟨d,by simpa [used,Nat.min_eq_right cut] using hd,v,h.1,e,?_⟩
  exact fun i hi lim => h.2.2 i hi (lim.trans hd)

private theorem initial_zero (p : Parents) {k r s : Nat} (lo : k< s) (major : big p r=k)
    (sideBound : ∀ i< r, side p i≤ k) {i : Nat} (hi : i≤ r) :
    active p s i=false := by
  have small : side p i≤ k := by
    by_cases same : i=r
    · subst i; exact major ▸ (bounds p r).1
    · exact sideBound _ (by omega)
  have born := paths_before p s (side p i) (by omega)
  simp only [active,decide_eq_false_iff_not]
  by_cases h : (p i false).val≤(p i true).val
  · simp only [side,min_eq_left h] at born; omega
  · simp only [side,min_eq_right (by omega : (p i true).val≤(p i false).val)] at born; omega

private theorem tally_mono (f : Nat→Bool) : Monotone (tally f) :=
  monotone_nat_of_le_succ (fun i => by simp only [tally]; omega)

private def stalled (p : Parents) (r s i : Nat) : Bool := decide (r< i) && !active p s i

private theorem split_cost (p : Parents) {k r s : Nat} (lo : k< s) (major : big p r=k)
    (sideBound : ∀ i< r, side p i≤ k) (i : Nat) :
    tally (active p s) i + tally (stalled p r s) i = i-(r+1) := by
  induction i with
  | zero => simp [tally]
  | succ i ih =>
    simp only [tally,stalled]
    by_cases low : i≤ r
    · simp [initial_zero p lo major sideBound low,show ¬r< i by omega]; omega
    · by_cases h : active p s i = true <;> simp [h,show r< i by omega] <;> omega

private theorem compare_actual (a : Nat→Nat) (p : Parents) {k r L s : Nat}
    (cut : r< L) (inc : StrictMono a) (gates : ∀ i< L, a (i+1)=a (p i false)+a (p i true))
    (major : big p r=k) (i : Nat) (within : i≤ L) :
    a i ≤ (2*a k)*2^(tally (stalled p r s) i) * max 1 (paths p s i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have head : a (r+1) ≤ 2*a k := by
      rw [gates r cut,←split_pair p r a,major]
      have z := inc.monotone (major ▸ (bounds p r).1); omega
    by_cases early : i≤ r+1
    · have small := (inc.monotone early).trans head
      have pos : 1≤2^(tally (stalled p r s) i) := Nat.two_pow_pos _
      have m : 1≤ max 1 (paths p s i) := le_max_left ..
      exact small.trans ((Nat.le_mul_of_pos_right _ pos).trans (Nat.le_mul_of_pos_right _ m))
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
    let x := (p j false).val
    let y := (p j true).val
    have xj : x≤ j := Nat.le_of_lt_succ (p j false).isLt
    have yj : y≤ j := Nat.le_of_lt_succ (p j true).isLt
    let M := 2*a k*2^(tally (stalled p r s) j)
    have atParent (v : Nat) (hj : v≤ j) : a v ≤ M*max 1 (paths p s v) := by
      exact (ih v (by omega) (by omega)).trans <| Nat.mul_le_mul_right _ <| Nat.mul_le_mul_left _ <|
        Nat.pow_le_pow_right (by decide) (tally_mono _ hj)
    have hx := atParent x xj
    have hy := atParent y yj
    by_cases born : s=j+1
    · subst s
      have zx := paths_before p (j+1) x (by omega)
      have zy := paths_before p (j+1) y (by omega)
      have nx : active p (j+1) j=false := by
        apply decide_eq_false
        intro h
        change 0< paths p (j+1) x ∧ 0< paths p (j+1) y at h
        omega
      have st : stalled p r (j+1) j=true := by simp [stalled,nx,show r< j by omega]
      simp only [zx,zy,Nat.max_eq_left (Nat.zero_le _),Nat.mul_one] at hx hy
      rw [gates j (by omega),tally,if_pos st,Nat.pow_succ]
      have same : paths p (j+1) (j+1)=1 := by simp [paths]
      rw [same,Nat.max_self,Nat.mul_one,←Nat.mul_assoc]
      change a x+a y≤ M*2
      omega
    have eq : paths p s (j+1)=paths p s x+paths p s y := by rw [paths,if_neg born]
    rw [gates j (by omega),eq,tally]
    by_cases act : active p s j=true
    · have h : 0< paths p s x ∧ 0< paths p s y := of_decide_eq_true act
      simp only [Nat.max_eq_right h.1,Nat.max_eq_right h.2] at hx hy
      have st : stalled p r s j=false := by simp [stalled,act]
      simp only [st,Bool.false_eq_true,if_false,Nat.add_zero,Nat.max_eq_right (by omega : 1≤ paths p s x+paths p s y),Nat.mul_add]
      exact Nat.add_le_add hx hy
    · have st : stalled p r s j=true := by simp [stalled,show r< j by omega,Bool.eq_false_iff.mpr act]
      rw [if_pos st,Nat.pow_succ,←Nat.mul_assoc]
      change a x+a y ≤ (M*2)*max 1 (paths p s x+paths p s y)
      have left := Nat.mul_le_mul_left M (max_le_max_left 1 (Nat.le_add_right (paths p s x) (paths p s y)))
      have right := Nat.mul_le_mul_left M (max_le_max_left 1 (Nat.le_add_left (paths p s y) (paths p s x)))
      rw [Nat.mul_two,Nat.add_mul]
      exact Nat.add_le_add (hx.trans left) (hy.trans right)

private theorem transported (n value d h : Nat) (a : Nat → Nat)
    (chain : KSStructural.Endpoint.SiteChain value d a) (short : Shorter h) (earlier : d< h)
    {z : Nat} (ratio : n≤2^z*value) :
    population value * 2^n.log2 ≤ 2^(d+z) := by
  have en := chain.2.1
  have real : KSStructural.Endpoint.SiteChain (a d) d a := by rwa [en]
  have good := log_product_bound a d real (short _ d a earlier real)
  rw [en] at good
  have pos := (KSStructural.Endpoint.entry_bounds chain d le_rfl).1
  rw [en] at pos
  have bin := log_scaled (by omega : value≠0) ratio
  calc _ ≤ population value*2^(z+value.log2) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bin)
       _ = population value*2^value.log2*2^z := by rw [Nat.pow_add]; ac_rfl
       _ ≤ 2^d*2^z := Nat.mul_le_mul_right _ good
       _ = _ := (Nat.pow_add ..).symm

private theorem layer_cap (a : Nat→Nat) (p : Parents) {k r L i : Nat} (cut : r< L)
    (chain : KSStructural.Endpoint.SiteChain (a L) L a) (short : Shorter L) (inc : StrictMono a)
    (gates : ∀ i< L, a (i+1)=a (p i false)+a (p i true)) (major : big p r=k)
    (ki : k≤ i) (ir : i< r) :
    population (a (side p i)*paths p (i+1) L)*2^(a L).log2 ≤ 2^(L-(r-k)) := by
  let l := side p i
  let t := i+1
  let H := tally (stalled p r t) L
  let q := tally (active p t) L
  have sideBound := sides_in_prefix a p cut inc gates major
  have oldIndex : l≤ k := sideBound _ ir
  have costs : q+H=L-(r+1) := split_cost p (by dsimp [t]; omega : k< t) major sideBound L
  by_cases alive : 0 < paths p t L
  · obtain ⟨d,size,u,program⟩ := term_construction a p chain (by omega : l≤ L) (by dsimp [t]; omega : 0< t) alive
    change d≤ l+q at size
    have baseSize := growth a (L:=L) p (fun x y xy _ => inc.monotone xy) gates l k oldIndex (by omega)
    have lookup := compare_actual a p (s:=t) cut inc gates major L le_rfl
    rw [Nat.max_eq_right alive] at lookup
    have ratio : a L≤2^(1+(k-l)+H)*(a l*paths p t L) := calc
      _ ≤ (2*a k)*2^H*paths p t L := lookup
      _ ≤ (2*(2^(k-l)*a l))*2^H*paths p t L :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ baseSize))
      _ = _ := by rw [Nat.pow_add,Nat.pow_add,Nat.pow_one]; ac_rfl
    exact (transported (a L) _ d L u program short (by omega) ratio).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  · have zero : paths p (i+1) L=0 := by dsimp [t] at alive; omega
    simp [zero]

theorem collapse_bound (a : Nat→Nat) (p : Parents) {k r L e : Nat} (cut : r< L) (kr : k< r)
    (chain : KSStructural.Endpoint.SiteChain (a L) L a) (short : Shorter L) (inc : StrictMono a)
    (gates : ∀ i< L, a (i+1)=a (p i false)+a (p i true)) (major : big p r=k)
    (ratio : a L≤2^e*base p k r L) (budget : 2^e+(r-k)≤2^(r-k)) :
    Nat.log 2 (a L)+Nat.clog 2 (Nat.digits 2 (a L)).sum ≤ L := by
  let b := r-k
  let C := 2^(a L).log2
  let unit := 2^(L-b)
  let ys := Finset.Ico k r
  let f := fun i => a (side p i)*paths p (i+1) L
  obtain ⟨d,len,u,real⟩ := base_construct p (k:=k) cut.le
  have bp := transported (a L) _ d L u real short (by omega) ratio
  have bp' : population (base p k r L)*C ≤ 2^e*unit := by
    apply bp.trans
    rw [Nat.mul_comm,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [b]; omega)
  have all (i) (hi : i∈ys) : population (f i)*C ≤ unit :=
    layer_cap a p cut chain short inc gates major (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2
  have caps := ys.sum_le_card_nsmul _ _ all
  rw [nsmul_eq_mul,←Finset.sum_mul] at caps
  have size : ys.card=b := Nat.card_Ico _ _
  rw [size] at caps
  have split := population_add_le (base p k r L) (∑ i∈ys,f i)
  rw [←layers_identity a p cut kr chain.1 inc gates major L le_rfl] at split
  have count := Nat.mul_le_mul_right C (split.trans (Nat.add_le_add_left (population_sum ys f) _))
  rw [Nat.add_mul] at count
  have final := count.trans (Nat.add_le_add bp' caps)
  rw [←Nat.add_mul] at final
  have last : population (a L)*C≤2^L := calc
    _ ≤ (2^e+b)*unit := final
    _ ≤ 2^b*unit := Nat.mul_le_mul_right _ budget
    _ = 2^L := by rw [show unit=2^(L-b) from rfl,←Nat.pow_add]; congr 1; dsimp [b]; omega
  have lg := log_scaled (d:=L) (x:=a L) (y:=1) (by decide)
    (by simpa using (KSStructural.Endpoint.entry_bounds chain L le_rfl).2)
  simp only [show Nat.log2 1=0 by decide,Nat.add_zero] at lg
  apply (KSStructural.Endpoint.logarithmic_iff chain).mpr
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (a L).log2)
  rwa [←Nat.pow_add,Nat.sub_add_cancel lg]

private theorem space (b : Nat) (large : 3≤ b) : 4+b≤2^b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hb : 3≤ b
    · have := ih hb; rw [Nat.pow_succ]; omega
    · have e : b=2 := by omega
      subst b; decide

theorem skip_three (a : Nat→Nat) (p : Parents) {r L : Nat} (cut : r< L)
    (chain : KSStructural.Endpoint.SiteChain (a L) L a) (short : Shorter L) (inc : StrictMono a)
    (gates : ∀ i< L, a (i+1)=a (p i false)+a (p i true))
    (width : 3≤ r-big p r) :
    Nat.log 2 (a L)+Nat.clog 2 (Nat.digits 2 (a L)).sum ≤ L :=
  collapse_bound a p (e:=2) cut (by omega) chain short inc gates rfl
    (base_factor a p cut (by omega) chain.1 inc gates rfl _ le_rfl)
    (space _ width)

theorem four_factor_of_dominance (a : Nat→Nat) (p : Parents) {k r L : Nat} (cut : r< L) (kr : k< r)
    (chain : KSStructural.Endpoint.SiteChain (a L) L a) (inc : StrictMono a)
    (gates : ∀ i< L, a (i+1)=a (p i false)+a (p i true)) (major : big p r=k)
    (headLive : 0< paths p (r+1) L)
    (dominates : ∀ e∈cutSet p (r+1) L, paths p (e.1+1) L≤ paths p (r+1) L)
    (four : (cutSet p (r+1) L).card≤4) :
    a L≤2*base p k r L := by
  let A := fun e : Edge => paths p (e.1+1) L * a (source p e)
  let B := fun e : Edge => paths p (e.1+1) L * base p k r (source p e)
  let S := cutSet p (r+1) L
  let rest := (S.erase (r,false)).erase (r,true)
  let C := paths p (r+1) L
  let H := C*a (r+1)
  have inS (b : Bool) : (r,b)∈S := by
    apply List.mem_toFinset.mpr
    apply List.count_pos_iff.mp
    rwa [occurrence_count p (r+1) (r,b) ⟨(p r b).isLt,le_rfl⟩ L]
  have dif : (r,true)≠(r,false) := by simp
  have intr : (r,true)∈S.erase (r,false) := Finset.mem_erase.mpr ⟨dif,inS true⟩
  have card : rest.card≤2 := by
    have one := Finset.card_erase_add_one (inS false)
    have two := Finset.card_erase_add_one intr
    change S.card≤4 at four
    dsimp [rest]; omega
  have detach (f : Edge→Nat) : ∑ e∈S,f e = f (r,false)+f (r,true)+∑ e∈rest,f e := by
    have one := Finset.sum_erase_add S f (inS false)
    have two := Finset.sum_erase_add _ f intr
    dsimp [rest]
    omega
  have AA := cut_equation p a L (r+1) gates (by omega) (by omega)
  change a L = ∑ e∈S,A e at AA
  have BB := cut_equation_from p (base p k r) L (r+1) (by
    intro i hi end_
    rw [base,if_neg (by omega)]) (by omega) (by omega)
  change base p k r L = ∑ e∈S,B e at BB
  have orig : A (r,false)+A (r,true) = H := by
    dsimp [A,H,C,source]; rw [←Nat.mul_add,gates r cut]
  have bk (b : Bool) : B (r,b)=A (r,b) := by
    have le : (p r b).val≤ k := by cases b <;> simp only [big] at major <;> omega
    dsimp [B,A,source]
    rw [same_prefix a p chain.1 gates (by omega) _ le]
  rw [detach,orig] at AA
  rw [detach,bk,bk,orig] at BB
  have row (e : Edge) (he : e∈rest) : 2*A e ≤ 4*B e+H := by
    have edge := frontier_crosses p (r+1) L (List.mem_toFinset.mp
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he)))
    have before : source p e≤ r := by have h := edge.1.1; omega
    have bigg := base_factor a p cut kr chain.1 inc gates major (source p e) (by omega)
    have pay := inc (show source p e< r+1 by omega)
    have left : 2*a (source p e)≤4*base p k r (source p e)+a (r+1) := by omega
    have coeff : paths p (e.1+1) L ≤ C := dominates e (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he))
    have row' := Nat.mul_le_mul_left (paths p (e.1+1) L) left
    rw [Nat.mul_add] at row'
    have head := Nat.mul_le_mul_right (a (r+1)) coeff
    dsimp [A,B,H]
    rw [Nat.mul_left_comm (paths p (e.1+1) L) 2,Nat.mul_left_comm (paths p (e.1+1) L) 4] at row'
    omega
  have all := Finset.sum_le_sum row
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at all
  have extra := Nat.mul_le_mul_right H card
  have comparable : 2*(∑ e∈rest,A e) ≤ 4*(∑ e∈rest,B e)+2*H :=
    all.trans (Nat.add_le_add_left extra _)
  omega

end
end KSStructural.PhysicalLayers

end

/-! ## PhysicalInlet -/
section

namespace KSStructural.PhysicalInlet
open KSStructural.Crossings KSStructural.PhysicalCrossingBounds KSStructural.PhysicalObstruction
open KSStructural.Propagation (population population_add_le)

private theorem replay {Y k L H d g f : Nat} {w : Nat→Nat}
    (short : Shorter L) (ok : KSStructural.Endpoint.SiteChain Y k w) (len : k< L)
    (room : k+d≤ H) (scaled : 2^(g+f)≤2^d*Y) :
    2^f*(population Y*2^g) ≤ 2^H := by
  have end_ := ok.2.1
  have pc := log_product_bound w k (end_ ▸ ok) (end_ ▸ short _ _ _ len ok)
  rw [end_] at pc
  have yp := (KSStructural.Endpoint.entry_bounds ok k le_rfl).1
  rw [end_] at yp
  have le := log_scaled (x:=2^(g+f)) (by omega : Y≠0) scaled
  rw [Nat.log2_two_pow] at le
  calc
    _ = population Y * 2^(g+f) := by rw [Nat.pow_add]; ac_rfl
    _ ≤ population Y * 2^(d+Y.log2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)
    _ = (population Y * 2^Y.log2)*2^d := by rw [Nat.pow_add]; ac_rfl
    _ ≤ 2^k*2^d := Nat.mul_le_mul_right _ pc
    _ ≤ _ := by rw [←Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) room

abbrev head (p : Parents) (i L : Nat) := paths p (i+1) L
abbrev height (p : Parents) (i L : Nat) := i+tally (inner p (i+1)) L
abbrev bin (a : Nat→Nat) (p : Parents) (i L : Nat) := (a i*head p i L).log2

structure Access {L h} (q : Program L h) (i : Nat) : Prop where
  shorter : Shorter L
  atGate : i< L
  skip : Hole q.p i
  live : ∀ j, 0< j → j≤ L → 0< paths q.p j L
  route : OneInlet q.p (i+1) L
  four : (cutSet q.p (i+1) L).card=4
  major : KSStructural.PhysicalLayers.big q.p i+1=i
  wiring : ∃ t< L, ∃ u< L, i< t ∧ t< u ∧ ∃ b d : Bool, (q.p t b).val=i ∧ (q.p u d).val=i ∧
    cutSet q.p (i+1) L={(i,false),(i,true),(t,b),(u,d)}
  before_read : ∀ e∈cutSet q.p (i+1) L, ∀ j, i< j → j≤ e.1 →
    (q.p j false).val=j ∨ (q.p j true).val=j
  nofull : ∀ e∈cutSet q.p (i+1) L, i< e.1 → ¬KSStructural.PhysicalSix.Full q.p i L e

theorem prefix_cap {L h i t j g f} {q : Program L h} (ob : Access q i)
    (before : j≤ i) (late : i≤ t) (tL : t< L) (room : height q.p i L< L)
    (scaled : 2^(g+f)≤2^(i-j)*(q.a j*head q.p i L)) :
    2^f*(population (q.a j*head q.p t L)*2^g)≤2^height q.p i L := by
  let ms := tally (missed q.p (i+1) (t+1)) L
  have site := labelled_site q.a q.p L q.start q.gate
  have live := ob.live _ (Nat.zero_lt_succ t) tL
  have part := tally_partition q.p (r:=i+1) (t:=t+1) (by omega) L
  have gain := compare_paths q.p (r:=i+1) (t:=t+1) (u:=i+1) (by omega) le_rfl L L le_rfl
  rw [max_eq_right live] at gain
  obtain ⟨k,hk,w,ok⟩ := term_construction q.a q.p site (l:=j) (by omega) (Nat.zero_lt_succ t) live
  change k≤ j+tally (active q.p (t+1)) L at hk
  apply replay (d:=i-j+ms) ob.shorter ok (by unfold height at room; omega)
    (by dsimp [height,ms]; omega)
  apply scaled.trans
  rw [Nat.pow_add]
  calc
    _ ≤ 2^(i-j)*(q.a j*(2^ms*head q.p t L)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ gain)
    _ = _ := by ac_rfl

theorem no_budget {L h i H g b : Nat} {q : Program L h} (_ob : Access q i)
    (room : H+b≤ L) (mass : q.a L<2^(g+b+1))
    (fit : population (q.a L)*2^g≤2^H) : False := by
  have site := labelled_site q.a q.p L q.start q.gate
  have sz := KSStructural.Endpoint.entry_bounds site L le_rfl
  have pos : q.a L≠0 := by have := sz.1; omega
  have logle : (q.a L).log2≤ g+b := by have := (Nat.log2_lt pos).mpr mass; omega
  have logL := log_scaled (d:=L) (x:=q.a L) (y:=1) (by decide) (by simpa using sz.2)
  simp only [show Nat.log2 1=0 by decide,Nat.add_zero] at logL
  have final : population (q.a L)*2^(q.a L).log2≤2^L := calc
    _ ≤ population (q.a L)*2^(g+b) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) logle)
    _ = (population (q.a L)*2^g)*2^b := by rw [Nat.pow_add,Nat.mul_assoc]
    _ ≤ 2^H*2^b := Nat.mul_le_mul_right _ fit
    _ ≤ _ := by rw [←Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) room
  apply Nat.not_lt_of_ge _ q.bad
  apply (KSStructural.Endpoint.logarithmic_iff site).mpr
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (q.a L).log2)
  rwa [←Nat.pow_add,Nat.sub_add_cancel logL]

theorem room_access {L h i} {q : Program L h} (ob : Access q i) :
    height q.p i L+3≤ L := by
  have route := ob.route
  have charge := crossing_charge q.p (Nat.zero_lt_succ i) route
  rw [if_pos (show i+1≤ L from ob.atGate)] at charge
  change (allCross q.p (i+1) L).length+tally (inner q.p (i+1)) L+min i L≤ L+1 at charge
  rw [min_eq_left ob.atGate.le] at charge
  have within : cutSet q.p (i+1) L ⊆ (allCross q.p (i+1) L).toFinset := by
    intro e he
    obtain ⟨cr,toL⟩ := frontier_crosses q.p (i+1) L (List.mem_toFinset.mp he)
    exact List.mem_toFinset.mpr (in_allCross q.p cr toL)
  have c := (Finset.card_le_card within).trans (List.toFinset_card_le _)
  rw [ob.four] at c
  dsimp [height]; omega

structure Cut {L h : Nat} (q : Program L h) (i t u : Nat) : Prop where
  tLate : i< t
  ordered : t< u
  finalUse : u< L
  equation : q.a L = (q.a (i+1)*head q.p i L) +
    (q.a i*head q.p t L+q.a i*head q.p u L)
  high : 3*2^bin q.a q.p i L < q.a (i+1)*head q.p i L
  groupedHalf : 2*(population (q.a (i+1)*head q.p i L)*2^bin q.a q.p i L)≤2^height q.p i L
  range : q.a L<2^(bin q.a q.p i L+3)
  wiring : ∃ b d : Bool, (q.p t b).val=i ∧ (q.p u d).val=i ∧
    cutSet q.p (i+1) L={(i,false),(i,true),(t,b),(u,d)}

theorem cut_of_access {L h i : Nat} {q : Program L h} (ob : Access q i) :
    ∃ t u, Cut q i t u := by
  have site := labelled_site q.a q.p L q.start q.gate
  obtain ⟨t,tL,u,uL,it,tu,b,d,rt,ru,shape⟩ := ob.wiring
  let C := head q.p i L
  let z := q.a i
  let G := q.a (i+1)*C
  let A := z*C
  let g := A.log2
  let K := 2^g
  let H := height q.p i L
  let D := 2^H
  let Y := z*head q.p t L
  let Z := z*head q.p u L
  have pos := ob.live _ (Nat.zero_lt_succ i) ob.atGate
  have ap : 0< A := Nat.mul_pos ((KSStructural.Endpoint.entry_bounds site i ob.atGate.le).1) pos
  have aup : A<2*K := by have l := (Nat.log2_lt (by omega : A≠0)).mp (Nat.lt_succ_self _); rw [pow_succ] at l; dsimp [K,g]; omega
  have alo : K≤ A := Nat.log2_self_le (by omega)
  have room : H+3≤ L := room_access ob
  have spare : H< L := by omega
  have equation : q.a L=G+(Y+Z) := by
    have eq := cut_equation q.p q.a L (i+1) q.gate (Nat.zero_lt_succ i) ob.atGate
    change q.a L=∑ e∈cutSet q.p (i+1) L,paths q.p (e.1+1) L*q.a (source q.p e) at eq
    rw [shape] at eq
    have d1 : i≠t := by omega
    have d2 : i≠u := by omega
    have d3 : t≠u := by omega
    simp [d1,d2,d3,source,rt,ru] at eq
    dsimp [G,C,Y,Z,z,head]
    rw [q.gate i ob.atGate,Nat.add_mul]
    simpa only [Nat.add_assoc,Nat.mul_comm] using eq
  have memT : (t,b)∈cutSet q.p (i+1) L := by rw [shape]; simp
  have memU : (u,d)∈cutSet q.p (i+1) L := by rw [shape]; simp
  have chron (j : Nat) (ij : i< j) (ju : j< u+1) := ob.before_read _ memU j ij (by simpa using Nat.le_of_lt_succ ju)
  have leHead (v : Nat) (iv : i≤ v) (vu : v≤ u) : head q.p v L≤ C :=
    paths_dominate q.p (KSStructural.PhysicalFive.reaches_through (q:=q) chron (Nat.lt_succ_self i)
      (v+1) (by omega) (by omega)) L
  have yA : Y≤ A := Nat.mul_le_mul_left z (leHead t it.le tu.le)
  have zA : Z≤ A := Nat.mul_le_mul_left z (leHead u (it.trans tu).le le_rfl)
  have gh : G≤2*A := by
    have hi := q.gate i ob.atGate
    have l := q.increasing.monotone (Nat.le_of_lt_succ (q.p i false).isLt)
    have r := q.increasing.monotone (Nat.le_of_lt_succ (q.p i true).isLt)
    have v := Nat.mul_le_mul_right C (show q.a (i+1)≤2*q.a i by omega)
    simpa only [G,A,z,Nat.mul_assoc] using v
  have lowG : K≤ G := alo.trans (Nat.mul_le_mul_right C (q.increasing (Nat.lt_succ_self i)).le)
  have upper : q.a L<2^(g+3) := by rw [Nat.pow_add]; change q.a L< K*8; omega
  obtain ⟨k,hk,w,ok⟩ := KSStructural.PhysicalSix.grouped_length q.a q.p site q.gate ob.atGate ob.skip pos
  have part := tally_partition q.p (r:=i+1) (t:=i+1) le_rfl L
  change KSStructural.Endpoint.SiteChain G k w at ok
  have len : k≤ H := by dsimp [H,height]; omega
  have gc : population G*K≤ D := by
    simpa only [pow_zero,one_mul] using replay (d:=0) (g:=g) (f:=0) ob.shorter ok (by omega) (by change k+0≤ H; omega) (by simpa [K] using lowG)
  have ycap (s : Nat) (past : i< s) (end_ : s< L) :
      population (z*head q.p s L)*K≤ D := by
    have zc := prefix_cap (g:=g) (f:=0) ob (j:=i) le_rfl past.le end_ spare (by simpa only [Nat.add_zero,Nat.sub_self,pow_zero,one_mul] using alo)
    simpa only [pow_zero,one_mul] using zc
  have size : 4*K≤ q.a L := by
    by_contra! low
    have yc := ycap t it tL
    have zc := ycap u (it.trans tu) uL
    change population Y*K≤ D at yc
    change population Z*K≤ D at zc
    have pp := (population_add_le G (Y+Z)).trans (Nat.add_le_add_left (population_add_le Y Z) _)
    rw [←equation] at pp
    have pop := Nat.mul_le_mul_right K pp
    simp only [Nat.add_mul] at pop
    apply no_budget (H:=H+2) (g:=g) (b:=1) ob (by omega)
    · rw [Nat.pow_add]; change q.a L< K*2*2; omega
    · rw [Nat.pow_add]; change population (q.a L)*K≤ D*4; omega
  have notFull := ob.nofull _ memT it
  have miss : 0< tally (missed q.p (i+1) (t+1)) L := by
    by_contra! eq
    exact notFull ⟨rt,Nat.eq_zero_of_le_zero eq⟩
  have reach : 0< paths q.p (t+1) (u+1) := KSStructural.PhysicalFive.reaches_through (q:=q) chron
    (by omega) _ (by omega) le_rfl
  have inact : active q.p (t+1) ((u+1)-1)=false := by
    have zero := paths_before q.p (t+1) (q.p u d) (by omega)
    cases d <;> simp [active] at zero ⊢ <;> simp [zero]
  obtain ⟨k',hk',w',ok'⟩ := paired_construction q.a q.p site ob.atGate.le (Nat.le_refl i)
    (Nat.zero_lt_succ t) (Nat.succ_lt_succ tu) reach inact (ob.live _ (Nat.zero_lt_succ t) tL)
  change KSStructural.Endpoint.SiteChain (Y+Z) k' w' at ok'
  change k'≤ i+tally (active q.p (t+1)) L+1 at hk'
  have laterPart := tally_partition q.p (r:=i+1) (t:=t+1) (by omega) L
  have len' : k'≤ H := by dsimp [H,height]; omega
  have smallPair : Y+Z< K := by
    by_contra! big
    have cap : population (Y+Z)*K≤ D := by
      simpa only [pow_zero,one_mul] using replay (d:=0) (g:=g) (f:=0) ob.shorter ok' (by omega) (by change k'+0≤ H; omega) (by simpa [K] using big)
    have pp := Nat.mul_le_mul_right K (population_add_le G (Y+Z))
    rw [←equation,Nat.add_mul] at pp
    apply no_budget (H:=H+1) (g:=g) (b:=2) ob (by omega) upper
    rw [pow_succ]; change population (q.a L)*K≤ D*2; omega
  have high : 3*K< G := by omega
  have half : 2*(population G*K)≤ D := by
    exact replay (d:=0) (g:=g) (f:=1) ob.shorter ok (by omega) (by change k+0≤ H; omega) (by rw [pow_succ]; change K*2≤1*G; omega)
  exact ⟨t,u,it,tu,uL,equation,high,half,upper,b,d,rt,ru,shape⟩

theorem high_growth {L h : Nat} {q : Program L h} {j k : Nat} (kL : k≤ L)
    (fast : 3*2^(k-j)*q.a j < 4*q.a k) {i : Nat} (two : j+1≤ i) (end_ : i< k) :
    q.a (i+1)=2*q.a i := by
  by_contra no
  have pos : 0< i := by omega
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  let a := q.a
  have prev : a (v+1)≤2*a v := by
    have x := q.increasing.monotone (Nat.le_of_lt_succ (q.p v false).isLt)
    have y := q.increasing.monotone (Nat.le_of_lt_succ (q.p v true).isLt)
    rw [show a (v+1)=q.a (q.p v false)+q.a (q.p v true) from q.gate _ (by omega)]; dsimp [a]; omega
  have drop : a (v+2)≤3*a v := by
    change q.a (v+1+1)≤3*q.a v
    change q.a (v+1+1)≠2*q.a (v+1) at no
    have h1 := (q.p (v+1) false).isLt
    have h2 := (q.p (v+1) true).isLt
    have first := q.increasing.monotone (Nat.le_of_lt_succ h1)
    have second := q.increasing.monotone (Nat.le_of_lt_succ h2)
    have add := q.gate (v+1) (by omega)
    by_cases h1' : (q.p (v+1) false).val≤ v
    · have := q.increasing.monotone h1'; dsimp [a] at *; omega
    · by_cases h2' : (q.p (v+1) true).val≤ v
      · have := q.increasing.monotone h2'; dsimp [a] at *; omega
      · rw [show (q.p (v+1) false).val=v+1 by omega,show (q.p (v+1) true).val=v+1 by omega] at add
        omega
  have mono : ∀ j k, j≤ k → k≤ L → q.a j≤ q.a k := fun _ _ le _ => q.increasing.monotone le
  have beg := growth q.a q.p mono q.gate j v (by omega) (by omega)
  have tail := growth q.a q.p mono q.gate (v+2) k (by omega) kL
  have eval : 4*q.a k≤3*2^(k-j)*q.a j := calc
    _ ≤ 4*(2^(k-(v+2))*(3*(2^(v-j)*q.a j))) := Nat.mul_le_mul_left _ (tail.trans
      (Nat.mul_le_mul_left _ (drop.trans (Nat.mul_le_mul_left 3 beg))))
    _ = _ := by rw [show k-j=(k-(v+2))+(v-j)+2 by omega,Nat.pow_add,Nat.pow_add]; ring
  omega

theorem shape_of_access {L h i : Nat} {q : Program L h} (o : Access q i) :
    ∃ k j, i=k+1 ∧ j< k ∧ q.a i=q.a k+q.a j ∧ q.a (i+1)=2*q.a k ∧
      3*q.a j< q.a k ∧ 3*2^(k-j)*q.a j<4*q.a k ∧
      KSStructural.PhysicalLayers.big q.p k=k ∧ KSStructural.PhysicalLayers.side q.p k=j ∧
      KSStructural.PhysicalLayers.big q.p i=k ∧ KSStructural.PhysicalLayers.side q.p i=k ∧
      (∀ d, j< d → d< k → q.a (d+1)=2*q.a d) := by
  have site := labelled_site q.a q.p L q.start q.gate
  obtain ⟨t,u,c⟩ := cut_of_access o
  have major := o.major
  let k := KSStructural.PhysicalLayers.big q.p i
  let j := KSStructural.PhysicalLayers.side q.p k
  let l := KSStructural.PhysicalLayers.big q.p k
  let b := KSStructural.PhysicalLayers.side q.p i
  let C := head q.p i L
  let z := q.a i
  let G := q.a (i+1)*C
  let g := bin q.a q.p i L
  let K := 2^g
  let H := height q.p i L
  let D := 2^H
  let P := q.a k
  have ki : k+1=i := major
  have kL : k< L := by have := o.atGate; omega
  have ji : j≤ l := (KSStructural.PhysicalLayers.bounds q.p k).1
  have li : l≤ k := (KSStructural.PhysicalLayers.bounds q.p k).2
  have bi : b≤ k := (KSStructural.PhysicalLayers.bounds q.p i).1
  have room : H+3≤ L := room_access o
  have zz : z=q.a l+q.a j := by
    change q.a i=q.a l+q.a j
    rw [←ki,q.gate k kL,KSStructural.PhysicalLayers.split_pair q.p k q.a]
  have gate : q.a (i+1)=P+q.a b := by
    rw [q.gate i o.atGate,KSStructural.PhysicalLayers.split_pair q.p i q.a]
  have kp := Nat.two_pow_pos g
  have pz : 0< C := o.live _ (Nat.zero_lt_succ i) o.atGate
  have apo := (KSStructural.Endpoint.entry_bounds site i o.atGate.le).1
  have zie : z*C≠0 := Nat.mul_ne_zero (by dsimp [z]; omega) (by omega)
  have az : z*C<2*K := by
    have x := (Nat.log2_lt zie).mp (Nat.lt_succ_self _); rw [pow_succ] at x
    change z*C<2*2^(z*C).log2; omega
  have eq' : G=P*C+q.a b*C := by dsimp [G]; rw [gate,Nat.add_mul]
  have high : 3*K< G := c.high
  have pc : 3*K<2*(P*C) := by
    have x := Nat.mul_le_mul_right C (q.increasing.monotone bi)
    change q.a b*C≤ P*C at x
    omega
  have tooLow (s : Nat) (is : i≤ s) (sL : s< L) (v : Nat) (vk : v≤ k) (f : Nat)
      (scaled : 2^(g+f)≤2^(k-v)*(q.a v*C)) :
      2^(f+1)*(population (q.a v*head q.p s L)*K) ≤ D := by
    apply prefix_cap (g:=g) (f:=f+1) o (by omega) is sL (by change H< L; omega)
    rw [show i-v=(k-v)+1 by omega,show g+(f+1)=(g+f)+1 by omega,Nat.pow_succ,Nat.pow_succ]
    have := Nat.mul_le_mul_right 2 scaled
    rwa [Nat.mul_right_comm (2^(k-v)) 2]
  have half (s : Nat) (past : i≤ s) (end_ : s< L) (v : Nat) (vk : v≤ k) :
      2*(population (q.a v*head q.p s L)*K)≤ D := by
    apply tooLow s past end_ v vk 0
    have g := growth q.a q.p (fun _ _ le _ => q.increasing.monotone le) q.gate v k vk kL.le
    have gg := Nat.mul_le_mul_right C g
    rw [Nat.mul_assoc] at gg
    change P*C≤ _ at gg
    change K≤ _; omega
  have quarter (s : Nat) (past : i≤ s) (end_ : s< L) (v : Nat) (vk : v≤ k)
      (slow : 4*P≤3*2^(k-v)*q.a v) : 4*(population (q.a v*head q.p s L)*K)≤ D := by
    apply tooLow s past end_ v vk 1
    have h := Nat.mul_le_mul_right C slow
    simp only [Nat.mul_assoc] at h
    rw [pow_succ]; change K*2≤ _; omega
  have survive (lowT : 4*(population (z*head q.p t L)*K)≤3*D)
      (lowU : 4*(population (z*head q.p u L)*K)≤3*D) : False := by
    have pp := (population_add_le G (z*head q.p t L+z*head q.p u L)).trans
      (Nat.add_le_add_left (population_add_le _ _) _)
    have eq := c.equation
    change q.a L=G+(z*head q.p t L+z*head q.p u L) at eq
    rw [←eq] at pp
    have pop := Nat.mul_le_mul_right K pp
    simp only [Nat.add_mul] at pop
    have total : 2*(population G*K)≤ D := c.groupedHalf
    apply no_budget (H:=H+1) (g:=g) (b:=2) o (by omega) c.range
    rw [pow_succ]; change population (q.a L)*K≤ D*2; omega
  have diff : j< l := by
    by_contra! e
    have ej : j=l := by omega
    rw [ej] at zz
    have cap (s : Nat) (past : i≤ s) (end_ : s< L) : 4*(population (z*head q.p s L)*K)≤3*D := by
      have eq : z*head q.p s L=2^1*(q.a l*head q.p s L) := by rw [zz,Nat.add_mul]; omega
      rw [eq,KSStructural.Propagation.population_scale]
      have v := half s past end_ l li; omega
    exact survive (cap _ c.tLate.le (c.ordered.trans c.finalUse)) (cap _ (c.tLate.trans c.ordered).le c.finalUse)
  have quick : 3*2^(k-j)*q.a j<4*P := by
    by_contra! slow
    have cap (s : Nat) (past : i≤ s) (end_ : s< L) : 4*(population (z*head q.p s L)*K)≤3*D := by
      have bigCap := half s past end_ l li
      have smallCap := quarter s past end_ j (ji.trans li) slow
      rw [zz,Nat.add_mul]
      have pp := Nat.mul_le_mul_right K (population_add_le (q.a l*head q.p s L) (q.a j*head q.p s L))
      rw [Nat.add_mul] at pp; omega
    exact survive (cap _ c.tLate.le (c.ordered.trans c.finalUse)) (cap _ (c.tLate.trans c.ordered).le c.finalUse)
  have previous (gap : j+1< k) (v : Nat) (vk : v< k) : 2*q.a v≤ P := by
    have kpos : 0< k := by omega
    have doubling := high_growth (q:=q) (j:=j) (k:=k) kL.le quick (i:=k-1) (by omega) (by omega)
    rw [show k-1+1=k by omega] at doubling
    have le := q.increasing.monotone (show v≤ k-1 by omega)
    change _≤ q.a k; omega
  have lk : l=k := by
    by_contra ne
    have pl := previous (by omega) l (by omega)
    have pj := previous (by omega) j (by omega)
    have less : P< z := q.increasing (by dsimp [k]; omega : k< i)
    omega
  rw [lk] at zz
  have pro : 3*q.a j< P := by
    have h := az
    rw [zz,Nat.add_mul] at h
    change P*C+q.a j*C<2*K at h
    have less : (3*q.a j)*C< P*C := by rw [Nat.mul_assoc]; omega
    exact Nat.lt_of_mul_lt_mul_right less
  have gap : j+1< k := by
    have growth' := growth q.a q.p (fun _ _ le _ => q.increasing.monotone le) q.gate j k (ji.trans li) kL.le
    by_contra! no
    have jk : k=j+1 := by omega
    rw [show k-j=1 by omega] at growth'
    change P≤2*q.a j at growth'; omega
  have bk : b=k := by
    by_contra ne
    have bound := previous gap b (by omega)
    have lo := Nat.mul_le_mul_right C bound
    rw [Nat.mul_assoc] at lo
    have less : P*C<2*K := (Nat.mul_le_mul_right C (q.increasing (show k< i by omega)).le).trans_lt az
    omega
  exact ⟨k,j,ki.symm,by omega,zz,by rw [gate,bk]; change P+P=2*P; omega,pro,quick,lk,rfl,rfl,bk,
    fun d low high => high_growth (q:=q) kL.le quick low high⟩

theorem right_ratio_of_access {L h i t u : Nat} {q : Program L h} (o : Access q i)
    (cut : Cut q i t u) (s : Nat) (atUse : s=t ∨ s=u) :
    3*2^(tally (missed q.p (i+1) (s+1)) L)*head q.p s L < 4*head q.p i L := by
  let z := q.a i
  let G := q.a (i+1)*head q.p i L
  let g := bin q.a q.p i L
  let K := 2^g
  let H := height q.p i L
  let D := 2^H
  let ms := tally (missed q.p (i+1) (s+1)) L
  have site := labelled_site q.a q.p L q.start q.gate
  have room : H+3≤ L := room_access o
  have zpos : 0< z := (KSStructural.Endpoint.entry_bounds site i o.atGate.le).1
  have live := o.live _ (Nat.zero_lt_succ i) o.atGate
  have zc := Nat.mul_pos zpos live
  change 0< z*head q.p i L at zc
  have low : K≤ z*head q.p i L := Nat.log2_self_le zc.ne'
  have full := cut.high
  change 3*K< G at full
  have headBound : G≤2*z*head q.p i L := by
    apply Nat.mul_le_mul_right
    rw [q.gate i o.atGate]
    have l := q.increasing.monotone (Nat.le_of_lt_succ (q.p i false).isLt)
    have r := q.increasing.monotone (Nat.le_of_lt_succ (q.p i true).isLt)
    dsimp [z]; omega
  have leT := cut.tLate
  have tu := cut.ordered
  have uL := cut.finalUse
  have sL : s< L := by rcases atUse with e|e <;> omega
  have is_ : i< s := by rcases atUse with e|e <;> omega
  have basic (v : Nat) (past : i≤ v) (end_ : v< L) : population (z*head q.p v L)*K ≤ D := by
    have p := prefix_cap (g:=g) (f:=0) o (j:=i) le_rfl past end_ (by change H< L; omega) (by simpa using low)
    simpa only [pow_zero,one_mul] using p
  by_contra! small
  have sz := Nat.mul_le_mul_left z small
  have eq1 : z * (3*2^ms*head q.p s L) = 3*(2^ms*(z*head q.p s L)) := by ac_rfl
  have eq2 : z * (4*head q.p i L) = 4*(z*head q.p i L) := by ac_rfl
  rw [eq1,eq2] at sz
  rw [Nat.mul_assoc] at headBound
  have scale : 2^(g+1) ≤ 2^ms*(z*head q.p s L) := by rw [pow_succ]; change K*2≤ _; omega
  have active := tally_partition q.p (r:=i+1) (t:=s+1) (by omega) L
  have liveS := o.live _ (Nat.zero_lt_succ s) sL
  obtain ⟨k,hk,w,ok⟩ := term_construction q.a q.p site o.atGate.le (Nat.zero_lt_succ s) liveS
  change k≤ i+tally (KSStructural.PhysicalCrossingBounds.active q.p (s+1)) L at hk
  have hl : k+ms≤ H := by dsimp [ms,H,height]; omega
  have cap : 2*(population (z*head q.p s L)*K)≤ D :=
    replay (g:=g) (f:=1) o.shorter ok (by omega) hl scale
  have tcap := basic t leT.le (tu.trans uL)
  have ucap := basic u (leT.trans tu).le uL
  have gcap := cut.groupedHalf
  change 2*(population G*K)≤ D at gcap
  have pp := (population_add_le G (z*head q.p t L+z*head q.p u L)).trans
    (Nat.add_le_add_left (population_add_le _ _) _)
  have eq := cut.equation
  change q.a L=G+(z*head q.p t L+z*head q.p u L) at eq
  rw [←eq] at pp
  have pop := Nat.mul_le_mul_right K pp
  simp only [Nat.add_mul] at pop
  apply no_budget (H:=H+1) (g:=g) (b:=2) o (by omega) cut.range
  rw [pow_succ]; change population (q.a L)*K≤ D*2
  rcases atUse with e|e <;> subst s <;> omega

end KSStructural.PhysicalInlet

end

/-! ## PhysicalSealedAccess -/
section

namespace KSStructural.PhysicalSealedAccess
open KSStructural.Crossings KSStructural.PhysicalObstruction KSStructural.PhysicalCrossingBounds KSStructural.PhysicalFiveSealed
open KSStructural.PhysicalLayers

theorem of_sealed {L h i u} {w : Program L h} (m : KSStructural.PhysicalHoleProfile.Minimal w)
    (cut : i< L) (skip : Hole w.p i) (chron : Chron w.p i u L) (sealed : Sealed w.p i u L) :
    KSStructural.PhysicalInlet.Access w i := by
  have live := all_live w.a w.p w.start w.gate m.shorter w.bad
  have before (e : Edge) (mem : e∈cutSet w.p (i+1) L) (j : Nat) (ij : i< j) (je : j≤ e.1) :
      (w.p j false).val=j ∨ (w.p j true).val=j := by
    have tl := (frontier_crosses w.p (i+1) L (List.mem_toFinset.mp mem)).2
    exact chron j ij (je.trans (before_boundary sealed mem (by omega))) (by omega)
  obtain ⟨four,wiring⟩ := KSStructural.PhysicalHoleProfile.four m cut skip chron sealed
  have chain := labelled_site w.a w.p L w.start w.gate
  have major : big w.p i+1=i := by
    have past : big w.p i< i := max_lt skip.1 skip.2
    by_contra! ne
    have width : 2≤ i-big w.p i := by omega
    by_cases three : 3≤ i-big w.p i
    · exact Nat.not_lt_of_ge (skip_three w.a w.p cut chain m.shorter w.increasing w.gate three) w.bad
    have dom (e : Edge) (mem : e∈cutSet w.p (i+1) L) : paths w.p (e.1+1) L≤ paths w.p (i+1) L := by
      have cr := (frontier_crosses w.p (i+1) L (List.mem_toFinset.mp mem)).1
      apply paths_dominate
      exact KSStructural.PhysicalFive.reaches_through (q:=w) (i:=i) (u:=e.1+1)
        (fun j ij je => before e mem j ij (by omega)) (by omega) _ cr.2 le_rfl
    have factor := four_factor_of_dominance w.a w.p cut past chain w.increasing w.gate rfl
      (live _ (by omega) cut) dom four.le
    have size : i-big w.p i=2 := by omega
    exact Nat.not_lt_of_ge (collapse_bound w.a w.p (e:=1) cut past chain m.shorter w.increasing
      w.gate rfl factor (by rw [size]; decide)) w.bad
  exact ⟨m.shorter,cut,skip,live,one_inlet chron sealed,four,major,wiring,before,
    fun _ he eLate => no_full w m.shorter m.fewer skip chron sealed he eLate⟩

end KSStructural.PhysicalSealedAccess

end

/-! ## PhysicalFrontier -/
section

namespace KSStructural.PhysicalFrontier
open KSStructural.Crossings KSStructural.PhysicalPieces KSStructural.PhysicalPeeling KSStructural.PhysicalObstruction KSStructural.Endpoint
open KSStructural.PhysicalCrossingBounds
noncomputable section
open Classical

def Chron (p : Parents) (j : Nat) := (p j false).val=j ∨ (p j true).val=j

structure Shield (p : Parents) (s o L : Nat) : Prop where
  core : ∀ j, s≤ j → j< L → ∀ b, o≤(p j b).val
  inlet : o< s → ∀ i< s, Hole p i → ∀ b, i+1≤(p o b).val

structure Candidate (L h s o i : Nat) (q : Program L h) : Prop where
  bound : s≤ L
  ports : Boundary q.a s o
  covered : Tail q.a s o L
  shield : Shield q.p s o L
  index : i< s
  hole : Hole q.p i
  between : ∀ j, i< j → j< s → Chron q.p j

private theorem last_before {L h s} {q : Program L h}
    (existsHole : ∃ j< s, Hole q.p j) : ∃ i< s, Hole q.p i ∧ ∀ j, i< j → j< s → Chron q.p j := by
  let misses := (Finset.range s).filter (Hole q.p)
  obtain ⟨r,rs,rh⟩ := existsHole
  have has : misses.Nonempty := ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr rs,rh⟩⟩
  let i := misses.max' has
  have im := Finset.mem_filter.mp (Finset.max'_mem misses has)
  refine ⟨i,Finset.mem_range.mp im.1,im.2,?_⟩
  intro j past js
  by_contra! failed
  have a := (q.p j false).isLt
  have b := (q.p j true).isLt
  have jh : Hole q.p j := by unfold Chron at failed; constructor <;> omega
  have ji := Finset.le_max' misses j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr js,jh⟩)
  change j≤ i at ji
  omega

structure Minimal (L h s o i : Nat) (q : Program L h) : Prop extends Candidate L h s o i q where
  shorter : Shorter L
  fewer : ∀ k< h, ¬Nonempty (Program L k)
  ranked : KSStructural.PhysicalHoleProfile.Minimal q
  first : ∀ (v : Program L h) s' o' i', KSStructural.PhysicalHoleProfile.profile v.p L ≤ KSStructural.PhysicalHoleProfile.profile q.p L → Candidate L h s' o' i' v → s≤ s'
  second : ∀ (v : Program L h) o' i', KSStructural.PhysicalHoleProfile.profile v.p L ≤ KSStructural.PhysicalHoleProfile.profile q.p L → Candidate L h s o' i' v → i≤ i'

theorem target_iff [Fact KSStructural.PhysicalPieces.CoveredBound] : Target ↔ ¬∃ (L h s o i : Nat) (q : Program L h), Minimal L h s o i q := by
  constructor
  · rintro solved ⟨L,h,s,o,i,q,_⟩
    have site := labelled_site q.a q.p L q.start q.gate
    exact Nat.not_lt_of_ge (solved _ (entry_bounds site L le_rfl).1 L _ site) q.bad
  · intro clear
    by_contra failed
    have ex := mt KSStructural.PhysicalHoleProfile.target_iff.mpr failed
    push Not at ex
    obtain ⟨L,h,b,bmin⟩ := ex
    let loc (s : Nat) := ∃ (v : Program L h) (o i : Nat), KSStructural.PhysicalHoleProfile.Minimal v ∧ Candidate L h s o i v
    obtain ⟨i,iL,hole,chron⟩ := last_hole b
    have initial : ∃ s,loc s := ⟨L,b,L,i,bmin,le_rfl,.inl rfl,.empty L L,
      ⟨fun _ past end_ => False.elim (by omega),fun no => False.elim (by omega)⟩,iL,hole,chron⟩
    let s := Nat.find initial
    let pos (j : Nat) := ∃ (v : Program L h) (o : Nat), KSStructural.PhysicalHoleProfile.Minimal v ∧ Candidate L h s o j v
    obtain ⟨v,o,j,mv,here⟩ := Nat.find_spec initial
    have atS : ∃ j,pos j := ⟨j,v,o,mv,here⟩
    obtain ⟨q,o',mq,cq⟩ := Nat.find_spec atS
    have good (v : Program L h) (eq : KSStructural.PhysicalHoleProfile.profile v.p L ≤ KSStructural.PhysicalHoleProfile.profile q.p L) :
        KSStructural.PhysicalHoleProfile.Minimal v := ⟨mq.shorter,mq.fewer,fun x => eq.trans (mq.least x)⟩
    exact clear ⟨L,h,s,o',Nat.find atS,q,cq,mq.shorter,mq.fewer,mq,
      fun v t u j eq c => Nat.find_min' initial ⟨v,u,j,good v eq,c⟩,
      fun v u j eq c => Nat.find_min' atS ⟨v,u,good v eq,c⟩⟩

theorem no_earlier_port [Fact KSStructural.PhysicalPieces.CoveredBound] {L h s o i} {q : Program L h} (m : Minimal L h s o i q)
    (v : Program L h) {k u} (early : k< s) (bd : Boundary v.a k u)
    (tl : Tail v.a k u L) (sh : Shield v.p k u L)
    (rank : KSStructural.PhysicalHoleProfile.profile v.p L ≤ KSStructural.PhysicalHoleProfile.profile q.p L) : False := by
  have kL := early.le.trans m.bound
  obtain ⟨j,jk,hole,chron⟩ := last_before (unprocessed_hole v kL bd tl)
  exact Nat.not_le_of_gt early (m.first v k u j rank ⟨kL,bd,tl,sh,jk,hole,chron⟩)

theorem below_older {L h s o i} {q : Program L h} (m : Candidate L h s o i q) : i< o := by
  rcases m.ports with e|⟨e,_⟩
  · rw [e]; exact m.index
  · have high := m.shield.inlet (by omega) i m.index m.hole false
    have earlier := (q.p o false).isLt
    omega

theorem sealed {L h s o i} {q : Program L h} (m : Candidate L h s o i q) :
    (∀ j, i< j → j< o → Chron q.p j) ∧
    (∀ j, o≤ j → j< L → ∀ b, i+1≤(q.p j b).val) := by
  have os : o≤ s := by rcases m.ports with e|⟨e,_⟩ <;> omega
  have io := below_older m
  refine ⟨fun j ij jo => m.between j ij (jo.trans_le os),?_⟩
  intro j oj jl b
  by_cases past : s≤ j
  · exact io.trans_le (m.shield.core _ past jl b)
  · obtain e|⟨e,_⟩ := m.ports
    · omega
    · have oj' : o=j := by omega
      subst j
      exact m.shield.inlet (by omega) i m.index m.hole b

theorem access {L h s o i} {q : Program L h} (m : Minimal L h s o i q) : KSStructural.PhysicalInlet.Access q i := by
  have loc := sealed m.toCandidate
  have io := below_older m.toCandidate
  apply KSStructural.PhysicalSealedAccess.of_sealed (u:=o-1) m.ranked (m.index.trans_le m.bound) m.hole
  · intro j ij pre _; exact loc.1 j ij (by omega)
  · intro j _ past jl b; exact loc.2 j (by omega) jl b

end
end KSStructural.PhysicalFrontier

end

/-! ## PhysicalProtect -/
section

namespace KSStructural.PhysicalProtect
open KSStructural.Blocks KSStructural.PhysicalPieces KSStructural.PhysicalPeeling KSStructural.PhysicalFrontier KSStructural.PhysicalObstruction
noncomputable section
open Classical

theorem piece_of_gates {L h} (q : Program L h) {v s older : Nat} (vs : v≤ s) (sL : s≤ L)
    (star : ∀ j, v≤ j → j< s → Chron q.p j)
    (reads : ∀ j, v≤ j → j< s → ∀ b, v≤(q.p j b).val ∨ (j=v ∧ (q.p j b).val=older)) :
    Slice q.a v (s-v) older := by
  intro k size
  let j := v+k
  have past : v≤ j := by dsimp [j]; omega
  have end_ : j< s := by dsimp [j]; omega
  have gate := q.gate j (by omega)
  have old (b : Bool) : v≤(q.p j b).val ∨ (k=0 ∧ (q.p j b).val=older) := by
    rcases reads j past end_ b with hz|⟨same,old⟩
    · exact .inl hz
    · exact .inr ⟨by dsimp [j] at same; omega,old⟩
  rcases star j past end_ with f|t
  · refine ⟨(q.p j true).val, Nat.le_of_lt_succ (q.p j true).isLt, ?_, old true⟩
    simpa [j, Nat.add_assoc, f] using (show q.a (j+1)=q.a j+q.a (q.p j true).val by rw [gate,f])
  · refine ⟨(q.p j false).val, Nat.le_of_lt_succ (q.p j false).isLt, ?_, old false⟩
    simpa [j, Nat.add_assoc] using (show q.a (j+1)=q.a j+q.a (q.p j false).val by rw [gate,t,Nat.add_comm])

theorem attach_fork {a L s o k u} (tail : Tail a s o L) (bd : Boundary a s o)
    (f : Fork) (physical : ForkAt a k u f)
    (before : exitIndex k f≤ o) (piece : Slice a (exitIndex k f) (s-exitIndex k f) (exitIndex k f-1)) :
    Tail a k u L := by
  let v := exitIndex k f
  have vs : v≤ s := by rcases bd with eq|⟨eq,_⟩ <;> change exitIndex k f≤ s <;> omega
  have span : v+(s-v)=s := by omega
  rcases bd with pure|⟨optional,proper⟩
  · subst o
    have out : back v (s-v) false true=s := by simpa [back] using span
    apply Tail.fork f physical piece false (by simp [CanMark])
    change Tail a (v+(s-v)) (back v (s-v) false true) L
    rwa [span,out]
  · have vv : v≤ o := before
    have sm : s-v=(o-v)+1 := by omega
    have old : v+(o-v)=o := by omega
    have mark : CanMark a v (s-v) true := by
      intro _
      exact ⟨o-v,sm,by rwa [span,old]⟩
    have out : back v (s-v) true true=o := by simp [back,sm,old]
    apply Tail.fork f physical piece true mark
    change Tail a (v+(s-v)) (back v (s-v) true true) L
    rwa [span,out]

theorem no_canonical [Fact KSStructural.PhysicalPieces.CoveredBound] {L h s o i} {q : Program L h} (m : Minimal L h s o i q)
    {k u} (f : Fork) (early : k< s) (ports : Boundary q.a k u) (phys : ForkAt q.a k u f)
    (before : exitIndex k f≤ o)
    (star : ∀ j, exitIndex k f≤ j → j< s → Chron q.p j)
    (reads : ∀ j, exitIndex k f≤ j → j< s → ∀ b,
      exitIndex k f≤(q.p j b).val ∨ (j=exitIndex k f ∧ (q.p j b).val=exitIndex k f-1))
    (guard : Shield q.p k u L) : False := by
  have os : o≤ s := by rcases m.ports with e|⟨e,_⟩ <;> omega
  exact no_earlier_port m q early ports (attach_fork m.covered m.ports f phys before
    (piece_of_gates q (before.trans os) m.bound star reads)) guard le_rfl

end
end KSStructural.PhysicalProtect

end

/-! ## PhysicalIngress -/
section

namespace KSStructural.PhysicalIngress
open KSStructural.PhysicalInlet KSStructural.PhysicalLayers
open KSStructural.PhysicalCrossingBounds KSStructural.PhysicalObstruction KSStructural.Crossings

structure Ranked {L h} (q : Program L h) (i : Nat) : Prop extends Access q i where
  fewer : ∀ k< h, ¬Nonempty (Program L k)

private theorem oriented (p : Parents) (i : Nat) :
    (KSStructural.PhysicalThree.orient p i false).val=big p i ∧
    (KSStructural.PhysicalThree.orient p i true).val=side p i := by
  have order := KSStructural.PhysicalThree.ordered p i
  rcases KSStructural.PhysicalThree.orient_sides p i with ⟨x,y⟩|⟨x,y⟩ <;>
    rw [x,y] at order ⊢ <;> dsimp [big,side] <;> omega

theorem endpoint_doubles {L h : Nat} {q : Program L h} (i : Nat) (iL : i< L)
    (double : q.a (i+1)=2*q.a i) : ∀ d, (q.p i d).val=i := by
  have f := Nat.le_of_lt_succ (q.p i false).isLt
  have t := Nat.le_of_lt_succ (q.p i true).isLt
  have fv := q.increasing.monotone f
  have tv := q.increasing.monotone t
  have g := q.gate i iL
  intro d
  cases d
  · by_contra ne
    have := q.increasing (lt_of_le_of_ne f ne)
    omega
  · by_contra ne
    have := q.increasing (lt_of_le_of_ne t ne)
    omega

theorem later {L h i t u : Nat} {q : Program L h} (m : Ranked q i) (c : Cut q i t u)
    (r : Nat) (ir : i< r) (rL : r< L) (f : Bool) : i≤(q.p r f).val := by
  by_contra! less
  have in_ := KSStructural.PhysicalThree.edge_mem q.p (show crossing q.p (i+1) (r,f) from
    ⟨by dsimp [source]; omega,by dsimp; omega⟩) (m.1.live _ (Nat.zero_lt_succ r) rL)
  obtain ⟨b,d,xt,xu,exactly⟩ := c.wiring
  rw [exactly] at in_
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at in_
  rcases in_ with ⟨e,_⟩|⟨e,_⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem no_unique {L h i r t : Nat} {q : Program L h} (m : Ranked q i)
    (skip : big q.p r< r) (past : r< t) (tL : t< L)
    (star : big q.p t=t) (below : big q.p r< side q.p t) (used : side q.p t≤ r)
    (only : ∀ j, r< j → j< L → j≠t → ∀ b, (q.p j b).val≤ big q.p r ∨ r<(q.p j b).val) : False := by
  let p := KSStructural.PhysicalThree.orient q.p
  have major (s : Nat) : (p s false).val=big q.p s := (oriented _ _).1
  have minor (s : Nat) : (p s true).val=side q.p s := (oriented _ _).2
  have gates (j : Nat) (jL : j< L) : q.a (j+1)=q.a (p j false)+q.a (p j true) := by
    rw [major,minor,split_pair,q.gate j jL]
  have on (j : Nat) (rj : r< j) (jL : j< L) (ne : j≠t) (b : Bool) :
      (p j b).val≤ big q.p r ∨ r<(p j b).val := by
    rcases KSStructural.PhysicalThree.orient_sides q.p j with ⟨l,s⟩|⟨l,s⟩ <;>
      cases b <;> simp only [p,l,s] <;> exact only j rj jL ne _
  obtain ⟨d,x,c,len,fewer,one,strict,end_,steps⟩ := KSStructural.PhysicalBypass.single_exit_rewrite
    q.a p q.start q.increasing gates skip past tL (major r)
    (by rw [minor]; exact (bounds q.p r).1) ((major t).trans star)
    (by rw [minor]; exact below) (by rw [minor]; exact used) on
  rw [show KSStructural.PhysicalBypass.holes p L=KSStructural.PhysicalBypass.holes q.p L from KSStructural.PhysicalThree.cnt _ _] at fewer
  by_cases de : d=L
  · subst d
    exact m.fewer _ (q.count ▸ fewer) ⟨⟨x,c,one,strict,steps,rfl,end_ ▸ q.bad⟩⟩
  · have wins := m.1.shorter _ d x (by omega) (labelled_site x c d one steps)
    rw [end_] at wins
    exact Nat.not_lt_of_ge (wins.trans len) q.bad

theorem entry_gate {L h i k j : Nat} {q : Program L h} (m : Ranked q i)
    (ki : k+1=i) (jk : j< k) (receiver : big q.p k=k) (saved : side q.p k=j)
    (cutMajor : big q.p i=k) (cutMinor : side q.p i=k)
    (doubles : ∀ s, j< s → s< k → q.a (s+1)=2*q.a s) : big q.p j=j := by
  have kL : k< L := by have := m.1.atGate; omega
  obtain ⟨t,u,c⟩ := cut_of_access m.toAccess
  by_contra ne
  have skip : big q.p j< j := lt_of_le_of_ne (bounds _ _).2 ne
  apply no_unique m skip jk kL receiver (saved ▸ skip) saved.le
  intro s js sL sk d
  right
  by_cases below : s< k
  · rw [endpoint_doubles s sL (doubles s js below) d]; exact js
  by_cases eq : s=i
  · subst s
    have sz : k≤(q.p i d).val := by
      cases d <;> dsimp [big,side] at cutMajor cutMinor <;> omega
    omega
  · exact jk.trans_le ((show k≤ i by omega).trans (later m c s (by omega) sL d))

theorem inlet {L h i : Nat} {q : Program L h} (m : Ranked q i) :
    ∃ k j w, i=k+1 ∧ j+1< k ∧ w≤ j ∧ big q.p k=k ∧ side q.p k=j ∧
      big q.p i=k ∧ side q.p i=k ∧ big q.p j=j ∧ side q.p j=w ∧
      q.a (j+1)=q.a j+q.a w ∧ q.a j<2*q.a w ∧
      q.a k=2^(k-(j+1))*q.a (j+1) ∧ (∀ d, j< d → d< k → ∀ b, (q.p d b).val=d) := by
  obtain ⟨k,j,ki,jk,_,_,three,fast,mk,sk,mi,si,dbl⟩ := KSStructural.PhysicalInlet.shape_of_access m.toAccess
  have kL : k< L := by have := m.1.atGate; omega
  have hop := entry_gate m ki.symm jk mk sk mi si dbl
  let w := side q.p j
  have wj : w≤ j := hop ▸ (bounds q.p j).1
  have value : q.a (j+1)=q.a j+q.a w := by rw [q.gate _ (by omega),←split_pair,hop]
  have coeff : ∀ x, j+1≤ x → x≤ k → q.a x=2^(x-(j+1))*q.a (j+1) := by
    intro x
    induction x with
    | zero => omega
    | succ x ih =>
      intro lo hi
      by_cases same : x=j
      · subst x; simp
      · rw [dbl x (by omega) (by omega),ih (by omega) (by omega),
          show x+1-(j+1)=x-(j+1)+1 by omega,pow_succ]
        ac_rfl
  have total := coeff k (by omega) le_rfl
  have gap : j+1< k := by
    by_contra! no
    have eq : k=j+1 := by omega
    have le := q.increasing.monotone wj
    rw [eq,value] at three; omega
  let F := 2^(k-(j+1))
  have ratio : q.a j<2*q.a w := by
    have rewrite : 3*2^(k-j)*q.a j = F*(6*q.a j) := by
      rw [show k-j=(k-(j+1))+1 by omega,pow_succ]; dsimp [F]; ring
    rw [rewrite,total,value] at fast
    have transfer : F*(6*q.a j)< F*(4*(q.a j+q.a w)) := by simpa only [F,Nat.mul_left_comm] using fast
    have e := Nat.lt_of_mul_lt_mul_left transfer
    omega
  exact ⟨k,j,w,ki,gap,wj,mk,sk,mi,si,hop,rfl,value,ratio,total,
    fun d jd dk => endpoint_doubles d (by omega) (dbl d jd dk)⟩

theorem beyond_saved {L h i k j : Nat} {q : Program L h} (m : Ranked q i)
    (ki : i=k+1) (jk : j< k) (receiver : big q.p k=k) (saved : side q.p k=j)
    (cutMajor : big q.p i=k) (cutMinor : side q.p i=k)
    (doubles : ∀ s, j< s → s< k → ∀ b, (q.p s b).val=s)
    (s : Nat) (js : j< s) (sL : s< L) (b : Bool) : j≤(q.p s b).val := by
  by_cases low : s< k
  · rw [doubles s js low b]; omega
  by_cases atK : s=k
  · subst s; cases b <;> dsimp [side,big] at saved receiver <;> omega
  by_cases atI : s=i
  · subst s; cases b <;> dsimp [side,big] at cutMinor cutMajor <;> omega
  obtain ⟨t,u,c⟩ := cut_of_access m.toAccess
  exact (show j≤ i by omega).trans (later m c s (by omega) sL b)

theorem spine {L h i j w : Nat} {q : Program L h} (m : Ranked q i)
    (_wj : w≤ j) (jL : j< L) (size : q.a j<2*q.a w)
    (maj : big q.p j=j) (min : side q.p j=w)
    (closed : ∀ s, j< s → s< L → ∀ b, j≤(q.p s b).val) :
    ∀ r, w< r → r< j → big q.p r=r ∧ side q.p r≤ w := by
  have go : ∀ n r, j-r=n → w< r → r< j → big q.p r=r ∧ side q.p r≤ w := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro r dist wr rj
      obtain ⟨s,sL,b,ex⟩ := has_read q.a q.p q.start q.gate m.1.shorter q.bad r (by omega) (by omega)
      have readBound := (q.p s b).isLt
      have rs : r≤ s := by omega
      have sj : s< j := by
        by_contra! le
        by_cases eq : s=j
        · subst s; cases b <;> dsimp [side,big] at maj min <;> omega
        · have := closed s (by omega) sL b; omega
      have sr : s=r := by
        by_contra ne
        have ⟨top,small⟩ := ih (j-s) (by omega) s rfl (by omega) sj
        cases b <;> dsimp [side,big] at top small <;> omega
      subst s
      have bigg : big q.p r=r := by
        have v := (bounds q.p r).2
        cases b <;> dsimp [big] at * <;> omega
      refine ⟨bigg,?_⟩
      by_contra! large
      have z := q.gate r sL
      rw [←split_pair,bigg] at z
      have zz := q.increasing.monotone (Nat.succ_le_of_lt rj)
      change q.a (r+1)≤ q.a j at zz
      have l := q.increasing wr
      have rr := q.increasing large
      omega
  exact fun r => go (j-r) r rfl

private def terms (a : Nat→Nat) (p : Parents) (first : Nat) : Nat→List Nat
 | 0 => []
 | n+1 => a (side p (first+n))::terms a p first n

private theorem term_info (a : Nat→Nat) (p : Parents) (first n : Nat) :
    (terms a p first n).length=n ∧
    ∀ x, x∈terms a p first n ↔ ∃ s, first≤ s ∧ s< first+n ∧ a (side p s)=x := by
  induction n with
  | zero => simp [terms]; omega
  | succ n ih =>
    refine ⟨by simp [terms,ih.1],?_⟩
    intro x
    rw [terms,List.mem_cons,ih.2]
    constructor
    · rintro (rfl|⟨s,lo,hi,rfl⟩)
      · exact ⟨_,by omega,by omega,rfl⟩
      · exact ⟨s,lo,by omega,rfl⟩
    · rintro ⟨s,lo,hi,rfl⟩
      by_cases e : s=first+n
      · left; rw [e]
      · right; exact ⟨s,lo,by omega,rfl⟩

private theorem term_value {L h : Nat} (q : Program L h) (first n : Nat) (bound : first+n≤ L)
    (spine : ∀ s, first≤ s → s< first+n → big q.p s=s) :
    q.a (first+n)=q.a first+(terms q.a q.p first n).sum := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    have atGate := spine (first+n) (by omega) (by omega)
    have prev := ih (by omega) (fun s lo hi => spine s lo (by omega))
    rw [show first+(n+1)=(first+n)+1 by omega,q.gate _ (by omega),←split_pair,atGate,prev,terms,List.sum_cons]
    omega

private theorem take_one {x : Nat} {xs : List Nat} (hx : x∈xs) :
    ∃ ys : List Nat, ys⊆xs ∧ ys.length+1=xs.length ∧ xs.sum=x+ys.sum := by
  induction xs with
  | nil => simp at hx
  | cons v vs ih =>
    rcases List.mem_cons.mp hx with rfl|tail
    · exact ⟨vs,List.subset_cons_self _ _,by simp,by simp⟩
    · obtain ⟨ys,sub,len,sum⟩ := ih tail
      exact ⟨v::ys,List.cons_subset_cons _ sub,by simp [len],by simp [sum, Nat.add_left_comm]⟩

private theorem restart {L h i j : Nat} {q : Program L h} (m : Ranked q i)
    (end_ : j+1≤ L) (closed : ∀ s, j< s → s< L → ∀ b, j≤(q.p s b).val)
    {h' : Nat} {old : List Nat} (prefixBuild : KSStructural.PhysicalBypass.Built h' (q.a (j+1)) old)
    (rank : h'< KSStructural.PhysicalBypass.holes q.p (j+1)) (len : old.length≤ j+1)
    (saved : q.a j∈q.a (j+1)::old) : False := by
  let good (s : Nat) := ∃ h old, KSStructural.PhysicalBypass.Built h (q.a s) old ∧
    h< KSStructural.PhysicalBypass.holes q.p s ∧ old.length≤ s ∧ ∀ v, j≤ v → v≤ s → q.a v∈q.a s::old
  have walk : ∀ s, j+1≤ s → s≤ L → good s := by
    intro s
    induction s with
    | zero => omega
    | succ s ih =>
      intro low hi
      by_cases atJ : s=j
      · subst s; refine ⟨h',old,prefixBuild,rank,len,?_⟩
        intro v lo hi; rcases (show v=j ∨ v=j+1 by omega) with rfl|rfl
        · exact saved
        · exact List.Mem.head _
      obtain ⟨z,prev,hist,budget,lens,keep⟩ := ih (by omega) (by omega)
      have parent (b) := keep _ (closed s (by omega) (by omega) b) (Nat.le_of_lt_succ (q.p s b).isLt)
      have eq := q.gate s (by omega)
      have step := KSStructural.PhysicalBypass.Built.add hist (parent false) (parent true)
        (eq ▸ q.increasing (Nat.lt_succ_self s))
      rw [←eq] at step
      refine ⟨_,_,step,?_,by simp; omega,?_⟩
      · simp only [KSStructural.PhysicalBypass.holes,q.increasing.injective.eq_iff]; split <;> omega
      · intro v lo hi; by_cases now : v=s+1
        · rw [now]; exact List.Mem.head _
        · exact List.mem_cons_of_mem _ (keep _ lo (by omega))
  obtain ⟨h',prev,built,rank,len,_⟩ := walk L end_ le_rfl
  obtain ⟨a,p,one,strict,fin,gates,num,_⟩ := built.realize
  by_cases eq : prev.length=L
  · rw [eq] at fin gates num
    exact m.fewer _ (q.count ▸ rank) ⟨⟨a,p,one,strict,gates,num,fin ▸ q.bad⟩⟩
  · have good := m.1.shorter _ _ a (by omega) (labelled_site a p _ one gates)
    rw [fin] at good
    exact Nat.not_lt_of_ge (good.trans len) q.bad

theorem before_optional {L h i j w : Nat} {q : Program L h} (m : Ranked q i)
    (wj : w< j) (jL : j< L) (size : q.a j<2*q.a w)
    (maj : big q.p j=j) (min : side q.p j=w)
    (closed : ∀ s, j< s → s< L → ∀ b, j≤(q.p s b).val) : big q.p w=w := by
  classical
  by_contra ne
  let M := big q.p w
  let v := side q.p w
  have gap : M< w := lt_of_le_of_ne (bounds _ _).2 ne
  have vM : v≤ M := (bounds _ _).1
  have hole : ¬((q.p w false).val=w ∨ (q.p w true).val=w) := by
    dsimp [M,big] at gap; omega
  have spine_ := spine m wj.le jL size maj min closed
  let edges := Finset.Ioo w j
  by_cases active : ∃ r∈edges, M< side q.p r
  · obtain ⟨r,hr,used⟩ := active
    obtain ⟨s,hs,largest⟩ := Finset.exists_max_image edges (side q.p) ⟨r,hr⟩
    let x := side q.p s
    have Mx : M< x := used.trans_le (largest r hr)
    have swj := Finset.mem_Ioo.mp hs
    have xw : x≤ w := (spine_ s swj.1 swj.2).2
    let n := j-(w+1)
    let xs := terms q.a q.p (w+1) n
    have last : w+1+n=j := by dsimp [n]; omega
    have info := term_info q.a q.p (w+1) n
    change xs.length=n ∧ _ at info
    have value := term_value q (w+1) n (by omega) (fun z lo hi => (spine_ z (by omega) (by omega)).1)
    rw [last] at value
    change q.a j=q.a (w+1)+xs.sum at value
    have xmem : q.a x∈xs := (info.2 _).mpr ⟨s,by omega,by omega,rfl⟩
    obtain ⟨ys,sub,lenY,sumY⟩ := take_one xmem
    have gate := q.gate w (by omega)
    rw [←split_pair] at gate
    change q.a (w+1)=q.a M+q.a v at gate
    have small : q.a w<2*q.a x := by
      have inc := q.increasing (Nat.lt_succ_self w)
      change q.a w< q.a (w+1) at inc
      have mx := q.increasing Mx
      have v' := q.increasing.monotone vM
      omega
    obtain ⟨h',old,hist,budget,lenO,known⟩ := KSStructural.PhysicalBypass.prefix_built q.a q.p L
      q.start q.increasing q.gate x (by omega)
    let addends := q.a M::q.a v::ys
    have safe : ∀ y∈addends, y∈q.a x::old := by
      intro y hy
      simp only [addends,List.mem_cons] at hy
      rcases hy with rfl|rfl|hy
      · exact known _ Mx.le
      · exact known _ (vM.trans Mx.le)
      · obtain ⟨a,wa,aj,rfl⟩ := (info.2 _).mp (sub hy)
        exact known _ (largest a (Finset.mem_Ioo.mpr ⟨by omega,by omega⟩))
    obtain ⟨first,built,len1,keep1⟩ := KSStructural.PhysicalBypass.append_values hist addends safe
    have main : q.a x+addends.sum=q.a j := by
      simp only [addends,List.sum_cons]; rw [sumY] at value; omega
    rw [main] at built keep1
    obtain ⟨pieces,_,seen,lp,weq⟩ := KSStructural.PhysicalBypass.expand_bypass q.a q.p x w q.increasing small
      (fun d lt => q.gate d (by omega))
    have safeP (u) (hu : u∈pieces) : u∈q.a j::first := by
      obtain ⟨z,lt,rfl⟩ := seen u hu
      exact keep1 _ (known _ lt)
    obtain ⟨more,built2,len2,keep2⟩ := KSStructural.PhysicalBypass.append_values built pieces safeP
    have back : q.a j+pieces.sum=q.a (j+1) := by rw [weq,q.gate j jL,←split_pair,maj,min]
    rw [back] at built2 keep2
    apply restart m jL closed built2 _ _ (keep2 _ (List.Mem.head _))
    · have le := KSStructural.PhysicalBypass.holes_mono q.p xw
      have laterH := KSStructural.PhysicalBypass.holes_mono q.p (show w+1≤ j+1 by omega)
      rw [show KSStructural.PhysicalBypass.holes q.p (w+1)=KSStructural.PhysicalBypass.holes q.p w+1 by
        simp [KSStructural.PhysicalBypass.holes,hole]] at laterH
      omega
    · have lx := info.1
      dsimp [addends] at len1
      dsimp [n] at lx; omega
  · apply no_unique m gap wj jL maj (by rw [min]; exact gap) min.le
    intro s ws sL sj b
    by_cases lo : s< j
    · have no : side q.p s≤ M := by
        by_contra! extra
        exact active ⟨s,Finset.mem_Ioo.mpr ⟨ws,lo⟩,extra⟩
      have t := (spine_ s ws lo).1
      cases b <;> dsimp [side,big] at no t <;> omega
    · exact Or.inr (wj.trans_le (closed s (by omega) sL b))

structure LeftBlock (p : Parents) (a : Nat→Nat) (i k j w : Nat) : Prop where
  next : i=k+1
  distance : j+1< k
  older : w≤ j
  savedParents : big p k=k ∧ side p k=j
  headParents : big p i=k ∧ side p i=k
  entryParents : big p j=j ∧ side p j=w
  entryValue : a (j+1)=a j+a w
  entrySize : a j<2*a w
  growth : a k=2^(k-(j+1))*a (j+1)
  doubling : ∀ d, j< d → d< k → ∀ b, (p d b).val=d
  chronology : ∀ d, w≤ d → d≤ k → big p d=d
  spineSides : ∀ d, w< d → d< j → side p d≤ w
  afterEntry : ∀ d, j< d → d< i+1 → ∀ b, j≤(p d b).val

theorem block_of_access {L h i : Nat} {q : Program L h} (m : Ranked q i) :
    ∃ k j w, LeftBlock q.p q.a i k j w := by
  obtain ⟨k,j,w,next,distance,older,mk,sk,mi,si,mj,sj,entry,size,power,doubling⟩ := inlet m
  have jl : j< L := by have := m.1.atGate; omega
  have closed := beyond_saved m next (by omega) mk sk mi si doubling
  have spine_ := spine m older jl size mj sj closed
  refine ⟨k,j,w,next,distance,older,⟨mk,sk⟩,⟨mi,si⟩,⟨mj,sj⟩,entry,size,power,doubling,?_,
    fun d wd dj => (spine_ d wd dj).2,fun d jd di => closed d jd (by have := m.1.atGate; omega)⟩
  intro d wd dk
  by_cases rest : d< j
  · by_cases first : d=w
    · subst d; exact before_optional m (by omega) jl size mj sj closed
    · exact (spine_ d (by omega) rest).1
  by_cases atJ : d=j
  · subst d; exact mj
  by_cases atK : d=k
  · subst d; exact mk
  · simp only [big,doubling d (by omega) (by omega),max_self]

end KSStructural.PhysicalIngress

end

/-! ## PhysicalPorts -/
section

namespace KSStructural.PhysicalPorts
open KSStructural.PhysicalIngress KSStructural.PhysicalLayers KSStructural.PhysicalPeeling KSStructural.PhysicalFrontier
open KSStructural.PhysicalObstruction KSStructural.PhysicalInlet

structure Entrance {L h : Nat} (q : Program L h) (i s o e : Nat) : Prop where
  pos : 0< e
  index : s+e+1=i
  ports : Boundary q.a s o
  shield : Shield q.p s o L
  power : q.a (s+e)=2^e*q.a s
  saved : q.a i=q.a (s+e)+q.a o
  doubled : q.a (i+1)=2*q.a (s+e)

theorem of_block {L h i k j w : Nat} {q : Program L h} (m : Ranked q i)
    (f : LeftBlock q.p q.a i k j w) :
    ∃ s e, Entrance q i s j e := by
  let a := q.a
  have kL : k< L := by have := m.1.atGate; have := f.next; omega
  have closed := beyond_saved m f.next (by have := f.distance; omega)
    f.savedParents.1 f.savedParents.2 f.headParents.1 f.headParents.2 f.doubling
  have first : q.a i=q.a k+q.a j := by
    rw [f.next,q.gate k kL,←split_pair,f.savedParents.1,f.savedParents.2]
  have second : q.a (i+1)=2*q.a k := by
    rw [q.gate i m.1.atGate,←split_pair,f.headParents.1,f.headParents.2]; omega
  by_cases pure : w=j
  · have firstDouble : q.a (j+1)=2*q.a j := by rw [f.entryValue,pure]; omega
    have jj := endpoint_doubles j (by have := f.distance; omega) firstDouble
    refine ⟨j,k-j,?_⟩
    have atK : j+(k-j)=k := by have := f.distance; omega
    refine ⟨by have := f.distance; omega,by rw [atK,←f.next],Or.inl rfl,?_,?_,by rw [atK,first],by rw [atK,second]⟩
    · refine ⟨?_,fun no => False.elim (by omega)⟩
      intro d past dL b
      by_cases dj : d=j
      · subst d; rw [jj]
      · exact closed d (by omega) dL b
    · have e : k-j=(k-(j+1))+1 := by have := f.distance; omega
      rw [atK,f.growth,firstDouble,e,pow_succ,Nat.mul_assoc]
  · have wj := lt_of_le_of_ne f.older pure
    have proper : q.a (j+1)≠2*q.a j := by have := q.increasing wj; rw [f.entryValue]; omega
    have atK : j+1+(k-(j+1))=k := by have := f.distance; omega
    refine ⟨j+1,k-(j+1),?_⟩
    refine ⟨by have := f.distance; omega,by rw [atK,←f.next],Or.inr ⟨rfl,proper⟩,?_,
      by rw [atK,f.growth],by rw [atK,first],by rw [atK,second]⟩
    refine ⟨fun d start dL b => closed d (by omega) dL b,?_⟩
    intro _ d before hole b
    have old : d< w := by
      by_contra! dw
      have step := f.chronology d dw (by have := f.distance; omega)
      have l := hole.1
      have r := hole.2
      dsimp [big] at step; omega
    have minor := f.entryParents.2
    cases b <;> dsimp [side] at minor <;> omega

theorem entrance {L h i : Nat} {q : Program L h} (m : Ranked q i) :
    ∃ s o e, Entrance q i s o e := by
  obtain ⟨k,j,w,block⟩ := block_of_access m
  obtain ⟨s,e,ok⟩ := of_block m block
  exact ⟨s,j,e,ok⟩

end KSStructural.PhysicalPorts

end

/-! ## PhysicalJoin -/
section

namespace KSStructural.PhysicalJoin
open KSStructural.Blocks KSStructural.PhysicalPieces KSStructural.PhysicalPeeling KSStructural.PhysicalFrontier
open KSStructural.PhysicalObstruction KSStructural.PhysicalInlet KSStructural.PhysicalPorts

theorem exit_before {L h s o i t u} {w : Program L h} (m : Candidate L h s o i w)
    (cut : Cut w i t u) : u+1≤ o := by
  obtain ⟨b,d,_,second,_⟩ := cut.wiring
  by_contra! late
  have := (sealed m).2 u (by omega) cut.finalUse d
  omega

theorem close [Fact KSStructural.PhysicalPieces.CoveredBound] {L h s o i t u} {w : Program L h} (m : Minimal L h s o i w)
    (cut : Cut w i t u) {Q d : Nat} (long : 2≤ Q) (after : 0< d)
    (index : i+Q+1+d=u)
    (X : w.a u=2^d*(2^Q*w.a (i-1)+w.a i))
    (V : w.a (u+1)=w.a u+w.a i)
    (reads : ∀ j, u+1≤ j → j< s → ∀ b, u+1≤(w.p j b).val ∨ (j=u+1 ∧ (w.p j b).val=u)) :
    False := by
  obtain ⟨k,older,e,entr⟩ := entrance (KSStructural.PhysicalIngress.Ranked.mk (access m) m.fewer)
  let f : Fork := ⟨e,Q,d,entr.pos,long,after⟩
  have here := entr.index
  have pred : i-1=k+e := by omega
  have exit : exitIndex k f=u+1 := by dsimp [exitIndex,f]; omega
  have prec : exitIndex k f-1=u := by omega
  have physical : ForkAt w.a k older f := by
    change w.a (exitIndex k f-1)=2^d*(2^Q*(2^e*w.a k)+(2^e*w.a k+w.a older)) ∧
      w.a (exitIndex k f)=w.a (exitIndex k f-1)+(2^e*w.a k+w.a older)
    rw [prec,exit,←entr.power,←entr.saved]
    exact ⟨by simpa only [pred] using X,V⟩
  have boundary := exit_before m.toCandidate cut
  apply KSStructural.PhysicalProtect.no_canonical m f (by have := m.index;omega) entr.ports physical
    (by rwa [exit])
  · intro j vj js
    exact m.between j (by have := cut.tLate; have := cut.ordered; omega) js
  · intro j vj js b
    simpa [exit] using reads j (by omega) js b
  · exact entr.shield

end KSStructural.PhysicalJoin

end

/-! ## PhysicalRightRoute -/
section

namespace KSStructural.PhysicalRight
open KSStructural.Crossings KSStructural.PhysicalObstruction

structure Route {L h} (q : Program L h) (i u : Nat) : Prop where
  access : KSStructural.PhysicalInlet.Access q i
  fewer : ∀ k< h, ¬Nonempty (Program L k)
  gates : ∀ j, i< j → j< L →
    ((q.p j false).val=j ∨ (q.p j true).val=j) ∨ (u<(q.p j false).val ∧ u<(q.p j true).val)

theorem Route.old {L h i u} {q : Program L h} (route : Route q i u)
    {j : Nat} (ij : i< j) (jl : j< L) {b : Bool} (bound : (q.p j b).val≤ u) :
    (q.p j false).val=j ∨ (q.p j true).val=j := by
  rcases route.gates _ ij jl with ch|both
  · exact ch
  · cases b <;> omega

theorem Route.pre {L h i u} {q : Program L h} (route : Route q i u)
    {j : Nat} (ij : i< j) (jl : j< L) (ju : j≤ u) :
    (q.p j false).val=j ∨ (q.p j true).val=j :=
  route.old ij jl (b:=false) ((Nat.le_of_lt_succ (q.p j false).isLt).trans ju)

end KSStructural.PhysicalRight

end

/-! ## PhysicalSealedRight -/
section

namespace KSStructural.PhysicalSealedRight
open KSStructural.PhysicalFrontier KSStructural.PhysicalObstruction KSStructural.Crossings KSStructural.PhysicalCrossingBounds

theorem access {L h s o i} {q : Program L h} (m : Minimal L h s o i q) :
    KSStructural.PhysicalInlet.Access q i := by
  have io := below_older m.toCandidate
  obtain ⟨chron,close⟩ := sealed m.toCandidate
  exact KSStructural.PhysicalSealedAccess.of_sealed (u:=o-1) m.ranked (m.index.trans_le m.bound) m.hole
    (fun j ij h _ => chron j ij (by omega)) (fun j _ h jl b => close j (by omega) jl b)

theorem before_older {L h s o i t u} {q : Program L h} (m : Candidate L h s o i q)
    (cut : KSStructural.PhysicalInlet.Cut q i t u) : u< o := by
  obtain ⟨_,d,_,read,_⟩ := cut.wiring
  have end_ := cut.finalUse
  by_contra! after
  have := (sealed m).2 u after end_ d
  omega

theorem of_frontier {L h s o i t u} {q : Program L h} (m : Minimal L h s o i q)
    (cut : KSStructural.PhysicalInlet.Cut q i t u) : KSStructural.PhysicalRight.Route q i u := by
  have before := before_older m.toCandidate cut
  refine ⟨access m,m.fewer,?_⟩
  intro j ij jl
  by_cases before' : j< s
  · exact Or.inl (m.between j ij before')
  · exact Or.inr ⟨before.trans_le (m.shield.core j (by omega) jl false),
      before.trans_le (m.shield.core j (by omega) jl true)⟩

end KSStructural.PhysicalSealedRight

end

/-! ## PhysicalRight -/
section

namespace KSStructural.PhysicalRight
open KSStructural.Crossings KSStructural.PhysicalCrossingBounds

def returns (p : Parents) (s j : Nat) : Bool :=
  decide (s≤ j ∧ ((p j false).val< s ∨ (p j true).val< s))

private theorem tally_le (f : Nat→Bool) : Monotone (tally f) :=
  monotone_nat_of_le_succ (fun _ => Nat.le_add_right _ _)

theorem self_paths (p : Parents) (s : Nat) : paths p s s = 1 := by
  cases s <;> simp [paths]

theorem return_ratio (p : Parents) {r s L B k : Nat} (rs : r≤ s) (sL : s≤ L)
    (base : paths p r s≤ B) (older : ∀ l< s, paths p r l≤ B)
    (inlet : ∀ j, s≤ j → j< L → s≤(p j false).val ∨ s≤(p j true).val)
    (denom : ∀ j, s≤ j → j< L → returns p s j=true → k≤ paths p s (j+1)) :
    k*paths p r L ≤ (k+tally (returns p s) L)*B*paths p s L := by
  let a := tally (returns p s)
  have mono : Monotone a := tally_le _
  have all (j : Nat) : s≤ j → j≤ L → k*paths p r j ≤ (k+a j)*B*paths p s j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro sj jl
      by_cases eq : j=s
      · subst j
        rw [self_paths,Nat.mul_one]
        exact Nat.mul_le_mul (Nat.le_add_right _ _) base
      cases j with
      | zero => omega
      | succ i =>
        let x := (p i false).val
        let y := (p i true).val
        have xi : x< i+1 := (p i false).isLt
        have yi : y< i+1 := (p i true).isLt
        have full : paths p r (i+1)=paths p r x + paths p r y := by rw [paths,if_neg (by omega)]
        have marker : paths p s (i+1)=paths p s x + paths p s y := by rw [paths,if_neg (by omega)]
        have old (l : Nat) (low : s≤ l) (li : l< i+1) :
            k*paths p r l ≤ (k+a i)*B*paths p s l := by
          exact (ih l li low (by omega)).trans
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.add_le_add_left (mono (by omega : l≤ i)) _)))
        have both := inlet i (by omega) (by omega)
        change s≤ x ∨ s≤ y at both
        by_cases ret : returns p s i=true
        · have bump : a (i+1)=a i+1 := by simp [a,tally,ret]
          have weight := denom i (by omega) (by omega) ret
          have hh : x< s ∨ y< s := ((of_decide_eq_true ret).2)
          have one (l t : Nat) (lt : l< s) (st : s≤ t) (ti : t< i+1)
              (fu : paths p r (i+1)=paths p r l+paths p r t)
              (ma : paths p s (i+1)=paths p s l+paths p s t) :
              k*paths p r (i+1)≤(k+a (i+1))*B*paths p s (i+1) := by
            rw [paths_before _ _ _ lt,Nat.zero_add] at ma
            rw [ma] at weight
            have h₁ : k*paths p r l ≤ B*paths p s t := by
              rw [Nat.mul_comm B]; exact Nat.mul_le_mul weight (older l lt)
            have h₂ := old t st ti
            rw [fu,ma,bump,Nat.mul_add]
            calc
              _ ≤ B*paths p s t + (k+a i)*B*paths p s t := Nat.add_le_add h₁ h₂
              _ = _ := by ring
          rcases hh with hx|hy
          · exact one x y hx (by omega) yi full marker
          · exact one y x hy (by omega) xi (full.trans (Nat.add_comm _ _)) (marker.trans (Nat.add_comm _ _))
        · have low : s≤ x ∧ s≤ y := by
            simp only [returns,decide_eq_true_eq] at ret; change ¬(_ ∧ (x< s ∨ y< s)) at ret; omega
          have same : a (i+1)=a i := by simp [a,tally,ret]
          rw [full,marker,same,Nat.mul_add,Nat.mul_add]
          exact Nat.add_le_add (old x low.1 xi) (old y low.2 yi)
  exact all L sL le_rfl

theorem return_denominators (p : Parents) {s L : Nat}
    (inlet : ∀ j, s≤ j → j< L → s≤(p j false).val ∨ s≤(p j true).val)
    (chron : ∀ j, s≤ j → j< L → returns p s j=true →
      (p j false).val=j ∨ (p j true).val=j) :
    ∀ j, s≤ j → j≤ L → 1≤ paths p s j ∧
       (returns p s s≠true → s< j → 2≤ paths p s j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro sj jl
    by_cases eq : j=s
    · subst j; simp [self_paths]
    cases j with
    | zero => omega
    | succ i =>
      have si : s≤ i := by omega
      have recur : paths p s (i+1)=paths p s (p i false)+paths p s (p i true) := by
        rw [paths,if_neg (by omega)]
      have get (b : Bool) (h : s≤(p i b).val) :=
        ih (p i b).val (p i b).isLt h (Nat.le_trans (p i b).isLt.le jl)
      have one : 1≤ paths p s (i+1) := by
        rcases inlet i si (by omega) with a|b
        · have := (get false a).1; omega
        · have := (get true b).1; omega
      refine ⟨one,?_⟩
      intro start _
      by_cases leak : returns p s i=true
      · have advance : s< i := lt_of_le_of_ne si (fun e => start (e.symm ▸ leak))
        have prior := (ih i (by omega) si (by omega)).2 start advance
        rcases chron i si (by omega) leak with a|b
        · rw [a] at recur; omega
        · rw [b] at recur; omega
      · have l : s≤(p i false).val ∧ s≤(p i true).val := by
          simp only [returns,decide_eq_true_eq] at leak; omega
        have := (get false l.1).1; have := (get true l.2).1; omega

private theorem power_gap (a : Nat) (large : 2≤ a) : 4*(1+a)≤3*2^a := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases first : a=1
    · subst a; decide
    · have := ih (by omega)
      rw [pow_succ]; omega

private theorem counted {f : Nat→Bool} {j L : Nat} (jL : j< L) (hit : f j=true) :
    tally f j+1≤ tally f L := by
  have h := tally_le f (show j+1≤ L by omega)
  simpa [tally,hit] using h

theorem sole_immediate_return (p : Parents) {r s L B : Nat} (rs : r≤ s) (sL : s≤ L)
    (base : paths p r s≤ B) (older : ∀ l< s, paths p r l≤ B)
    (inlet : ∀ j, s≤ j → j< L → s≤(p j false).val ∨ s≤(p j true).val)
    (chron : ∀ j, s≤ j → j< L → returns p s j=true →
      (p j false).val=j ∨ (p j true).val=j)
    (heavy : (3*2^(tally (returns p s) L))*(B*paths p s L) < 4*paths p r L) :
    tally (returns p s) L≤1 ∧ ∀ j, s< j → j< L →
      s≤(p j false).val ∧ s≤(p j true).val := by
  let A := tally (returns p s) L
  let common := B*paths p s L
  have den := return_denominators p inlet chron
  have one := return_ratio (k:=1) p rs sL base older inlet
    (fun j sj jL _ => (den (j+1) (by omega) (by omega)).1)
  have o : paths p r L≤(1+A)*common := by simpa [A,common,Nat.mul_assoc] using one
  have small : 3*2^A < 4*(1+A) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=common)
    calc
      _ < _ := heavy
      _ ≤ _ := Nat.mul_le_mul_left 4 o
      _ = _ := by ring
  have bound : A≤1 := by by_contra! h; exact (Nat.not_lt_of_ge (power_gap A (by omega))) small
  refine ⟨bound,?_⟩
  intro j sj jL
  by_contra! old
  have hit : returns p s j=true := by simp [returns]; omega
  have jcount := counted jL hit
  have first : returns p s s≠true := by
    intro link
    have init := counted sj link
    dsimp only [A] at bound
    omega
  have ju : 0< A := by dsimp only [A]; omega
  have eq : A=1 := by omega
  have two := return_ratio (k:=2) p rs sL base older inlet
    (fun k sk kL _ => (den (k+1) (by omega) (by omega)).2 first (by omega))
  have tw : 2*paths p r L ≤ (2+A)*common := by simpa [A,common,Nat.mul_assoc] using two
  change (3*2^A)*common<4*paths p r L at heavy
  rw [eq] at heavy tw
  omega

end KSStructural.PhysicalRight

end

/-! ## PhysicalRightShape -/
section

namespace KSStructural.PhysicalRight
open KSStructural.Crossings KSStructural.PhysicalCrossingBounds KSStructural.PhysicalObstruction

private theorem prefix_returns (p : Parents) {s j : Nat} (h : j≤ s) :
    tally (returns p s) j=0 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [tally,ih (by omega),returns,show ¬s≤ j by omega]

theorem missed_split (p : Parents) {r s L : Nat} (sL : s≤ L)
    (closed : ∀ j, s≤ j → j< L → ∀ b, r≤(p j b).val)
    (inlet : ∀ j, s≤ j → j< L → s≤(p j false).val ∨ s≤(p j true).val)
    (chron : ∀ j, s≤ j → j< L → returns p s j=true →
      (p j false).val=j ∨ (p j true).val=j) :
    tally (missed p r s) L=tally (missed p r s) s+tally (returns p s) L := by
  have den := return_denominators p inlet chron
  have split (j : Nat) (sj : s≤ j) (jl : j≤ L) :
      tally (missed p r s) j=tally (missed p r s) s+tally (returns p s) j := by
    induction j with
    | zero => simp_all [tally]
    | succ i ih =>
      by_cases same : i+1=s
      · rw [same,prefix_returns _ (Nat.le_refl s),Nat.add_zero]
      have si : s≤ i := by omega
      have il : i< L := by omega
      have link (b : Bool) : 0< paths p s (p i b) ↔ s≤(p i b).val := by
        constructor
        · intro h; by_contra! small; rw [paths_before _ _ _ small] at h; omega
        · intro h; exact (den (p i b).val h (Nat.le_trans (p i b).isLt.le jl)).1
      have ins : inner p r i=true := decide_eq_true ⟨closed i si il false,closed i si il true⟩
      have e : missed p r s i=returns p s i := by
        simp only [missed,ins,Bool.true_and,active,returns,si,true_and,link]
        by_cases x : s≤(p i false).val <;> by_cases y : s≤(p i true).val <;>
          simp_all
      change tally (missed p r s) i + _ = _ + (tally (returns p s) i + _)
      rw [ih si (by omega),e]
      omega
  exact split L sL le_rfl

theorem pre_max (p : Parents) {r s : Nat}
    (chron : ∀ j, r≤ j → j< s → (p j false).val=j ∨ (p j true).val=j) :
    ∀ l≤ s, paths p r l≤ paths p r s := by
  have all (j : Nat) (js : j≤ s) : ∀l≤ j, paths p r l≤ paths p r j := by
    induction j with
    | zero =>
      intro l hl
      have eq : l=0 := by omega
      simp [eq]
    | succ i ih =>
      intro l le
      by_cases late : l=i+1
      · simp [late]
      apply (ih (by omega) l (by omega)).trans
      by_cases early : i< r
      · rw [paths_before p r i early]; omega
      · have si : r≤ i := by omega
        have eq : paths p r (i+1)=paths p r (p i false)+paths p r (p i true) := by
          rw [paths,if_neg (by omega)]
        rw [eq]
        rcases chron i si (by omega) with a|b
        · rw [a]; omega
        · rw [b]; omega
  exact all s le_rfl

theorem second_marker (p : Parents) {r s L : Nat} (rs : r≤ s) (sL : s≤ L)
    (closed : ∀ j, s≤ j → j< L → ∀ b, r≤(p j b).val)
    (pre : ∀ j, r≤ j → j< s → (p j false).val=j ∨ (p j true).val=j)
    (inlet : ∀ j, s≤ j → j< L → s≤(p j false).val ∨ s≤(p j true).val)
    (chron : ∀ j, s≤ j → j< L → returns p s j=true →
      (p j false).val=j ∨ (p j true).val=j)
    (threshold : 3*2^(tally (missed p r s) L)*paths p s L < 4*paths p r L) :
    (∀ j, s< j → j< L → s≤(p j false).val ∧ s≤(p j true).val) ∧
    3*2^(tally (missed p r s) s) < 4*paths p r s := by
  let M := tally (missed p r s) s
  let A := tally (returns p s) L
  have ml : paths p r s≤2^M := by
    have g := compare_paths p (r:=r) (t:=s) (u:=r) rs le_rfl s s le_rfl
    simpa [self_paths,M] using g
  have old := pre_max p pre
  rw [missed_split p sL closed inlet chron,Nat.pow_add] at threshold
  have heavy : 3*2^A*(2^M*paths p s L)<4*paths p r L := by
    convert threshold using 1
    dsimp only [M,A]
    ring
  obtain ⟨bound,out⟩ := sole_immediate_return p rs sL ml
    (fun l ls => (old l ls.le).trans ml) inlet chron heavy
  refine ⟨out,?_⟩
  have den := return_denominators p inlet chron
  have one := return_ratio (k:=1) p rs sL (Nat.le_refl (paths p r s))
    (fun l ls => old l ls.le) inlet (fun j sj jL _ => (den (j+1) (by omega) (by omega)).1)
  have exactFactor : 1+A=2^A := by
    have lim : A≤1 := bound
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp lim with eq|eq <;> simp [eq]
  change 1*paths p r L≤(1+A)*paths p r s*paths p s L at one
  rw [Nat.one_mul,exactFactor] at one
  apply Nat.lt_of_mul_lt_mul_right (a:=2^A*paths p s L)
  calc
    _ = 3*2^A*(2^M*paths p s L) := by dsimp only [M]; ring
    _ < 4*paths p r L := heavy
    _ ≤ 4*(2^A*paths p r s*paths p s L) := Nat.mul_le_mul_left 4 one
    _ = _ := by ring

end KSStructural.PhysicalRight

end

/-! ## PhysicalRightPrefix -/
section

namespace KSStructural.PhysicalRight
open KSStructural.Crossings KSStructural.PhysicalCrossingBounds

private theorem count_early (p : Parents) {r j : Nat} (jr : j≤ r) :
    tally (KSStructural.PhysicalCrossingBounds.inner p r) j=0 := by
  induction j with
  | zero => rfl
  | succ i ih =>
    have x := (p i false).isLt
    simp [tally,KSStructural.PhysicalCrossingBounds.inner,ih (by omega),show ¬r≤(p i false).val by omega]

theorem missed_before (p : Parents) {r s i : Nat} (earlier : i≤ s) :
    tally (missed p r s) i=tally (KSStructural.PhysicalCrossingBounds.inner p r) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have z := paths_before p s (p i false) (Nat.lt_of_lt_of_le (p i false).isLt earlier)
    simp [tally,missed,active,z,ih (by omega)]

theorem exact_prefix (p : Parents) {r s : Nat} (rs : r≤ s)
    (chron : ∀ j, r≤ j → j< s → (p j false).val=j ∨ (p j true).val=j)
    (gain : 3*2^(tally (missed p r s) s)<4*paths p r s) :
    ∀ l, r≤ l → l≤ s → paths p r l=2^(tally (KSStructural.PhysicalCrossingBounds.inner p r) l) := by
  let M := tally (KSStructural.PhysicalCrossingBounds.inner p r)
  let C := paths p r
  let Exact (j : Nat) := ∀ l, r≤ l → l≤ j → C l=2^(M l)
  have step (j : Nat) (rj : r≤ j) (js : j≤ s) :
      Exact j ∨ 4*C j≤3*2^(M j) := by
    induction j with
    | zero =>
      have rz : r=0 := by omega
      subst r
      left; intro l _ hl
      have eq : l=0 := by omega
      simp [C,M,eq,self_paths,tally]
    | succ j ih =>
      by_cases same : j+1=r
      · left; intro l rl lj
        have eq : l=r := by omega
        simp [C,M,eq,self_paths,count_early _ (Nat.le_refl r)]
      have rj' : r≤ j := by omega
      have cur := pre_max (r:=r) (s:=j) p (fun t rt tj => chron t rt (by omega))
      have recu : C (j+1)=C (p j false)+C (p j true) := by
        change paths p r (j+1)=_; rw [paths,if_neg (by omega)]
      have xf : (p j false).val≤ j := Nat.le_of_lt_succ (p j false).isLt
      have xt : (p j true).val≤ j := Nat.le_of_lt_succ (p j true).isLt
      have xf' : C (p j false)≤ C j := cur _ xf
      have xt' : C (p j true)≤ C j := cur _ xt
      have previous := ih rj' (by omega)
      have add (all : Exact j) (eq : C (j+1)=2^(M (j+1))) : Exact (j+1) := by
        intro l rl lj
        by_cases e : l=j+1
        · simpa [e] using eq
        · exact all l rl (by omega)
      by_cases internal : KSStructural.PhysicalCrossingBounds.inner p r j=true
      · have count : M (j+1)=M j+1 := by simp [M,tally,internal]
        rcases previous with all|loss
        · have good := all j rj' le_rfl
          by_cases dbl : C (j+1)=2*C j
          · left; apply add all; rw [count,pow_succ,dbl,good,Nat.mul_comm]
          · right
            have low (b : Bool) (smaller : C (p j b)< C j) : 2*C (p j b)≤ C j := by
              have ri : r≤(p j b).val := by
                have both := of_decide_eq_true internal
                cases b <;> first | exact both.1 | exact both.2
              rw [all _ ri (Nat.le_of_lt_succ (p j b).isLt),good] at smaller ⊢
              have mm : M (p j b)< M j := by
                by_contra! h
                have lim := Nat.pow_le_pow_right (by decide : 0<2) h
                omega
              rw [Nat.mul_comm,←pow_succ]
              exact Nat.pow_le_pow_right (by decide) mm
            have d : C (p j false)< C j ∨ C (p j true)< C j := by omega
            rw [count,pow_succ,←good]
            rcases d with h|h
            · have := low false h; omega
            · have := low true h; omega
        · right; rw [count,pow_succ]; omega
      · have count : M (j+1)=M j := by simp [M,tally,internal]
        have non : ¬(r≤(p j false).val ∧ r≤(p j true).val) := by
          simpa only [KSStructural.PhysicalCrossingBounds.inner,decide_eq_true_eq] using internal
        have copy : C (j+1)=C j := by
          rcases chron j rj' (by omega) with e|e
          · have z := paths_before p r (p j true) (by omega)
            rw [e,show C (p j true)=0 from z,Nat.add_zero] at recu; exact recu
          · have z := paths_before p r (p j false) (by omega)
            rw [e,show C (p j false)=0 from z,Nat.zero_add] at recu; exact recu
        rcases previous with all|loss
        · exact Or.inl (add all (by rw [count,copy,all j rj' le_rfl]))
        · exact Or.inr (by rwa [count,copy])
  rcases step s rs le_rfl with ok|small
  · exact ok
  · rw [missed_before p (Nat.le_refl s)] at gain
    exact False.elim ((Nat.not_lt_of_ge small) gain)

end KSStructural.PhysicalRight

end

/-! ## PhysicalRightGates -/
section

namespace KSStructural.PhysicalRight
open KSStructural.Crossings KSStructural.PhysicalCrossingBounds KSStructural.PhysicalObstruction

theorem tally_lt_of_hit {f : Nat→Bool} {l k j : Nat} (lk : l≤ k) (kj : k< j)
    (hit : f k=true) : tally f l< tally f j := by
  have mono : Monotone (tally f) := monotone_nat_of_le_succ (fun _ => Nat.le_add_right _ _)
  have x := mono lk
  have y := mono (show k+1≤ j by omega)
  simp only [tally,hit,if_true] at y
  omega

theorem actual_doubles (p : Parents) {r t u : Nat}
    (shape : ∀ j, r≤ j → j≤ u → inner p r j≠true → j=t ∨ j=u)
    (exact_ : ∀ l, r≤ l → l≤ u+1 → paths p r l=2^(tally (inner p r) l)) :
    ∀ j, r≤ j → j≤ u → inner p r j=true → ∀ b : Bool,
      (p j b).val=j ∨ (j=t+1 ∧ (p j b).val=t) := by
  intro j rj ju ins b
  let M := tally (inner p r)
  let C := paths p r
  have mono : Monotone M := monotone_nat_of_le_succ (fun _ => Nat.le_add_right _ _)
  have ri (d : Bool) : r≤(p j d).val := by
    have both := of_decide_eq_true ins
    cases d <;> first | exact both.1 | exact both.2
  have eq (d : Bool) : C (p j d)=2^(M (p j d)) := exact_ _ (ri d) (by have := (p j d).isLt;omega)
  have le (d : Bool) : C (p j d)≤2^(M j) := by
    rw [eq]; exact Nat.pow_le_pow_right (by decide) (mono (Nat.le_of_lt_succ (p j d).isLt))
  have recu : C (j+1)=C (p j false)+C (p j true) := by
    change paths p r (j+1)=_; rw [paths,if_neg (by omega)]
  have gain := exact_ (j+1) (by omega) (by omega)
  change C (j+1)=2^(M (j+1)) at gain
  have step : M (j+1)=M j+1 := by simp [M,tally,ins]
  rw [step,pow_succ,recu] at gain
  have xf := le false
  have xt := le true
  have equal : C (p j b)=2^(M j) := by cases b <;> omega
  have same : M (p j b)=M j := by
    rw [eq] at equal
    exact (Nat.pow_right_injective (by decide : 1<2)) equal
  by_cases near : (p j b).val=j
  · exact Or.inl near
  have pj := (p j b).isLt
  have no (v : Nat) (pv : (p j b).val≤ v) (vj : v< j) : inner p r v≠true := by
    intro hit; have h := tally_lt_of_hit pv vj hit
    change M (p j b)< M j at h; omega
  have k := shape (p j b) (ri b) (by omega) (no _ le_rfl (by omega))
  have pred := shape (j-1) (by have := ri b; omega) (by omega)
    (no _ (by omega) (by omega))
  omega

theorem outside_cases_of_route {L h i t u : Nat} {q : Program L h}
    (m : Route q i u) (cut : KSStructural.PhysicalInlet.Cut q i t u)
    (j : Nat) (ij : i< j) (jl : j< L) (v : Bool) (low : (q.p j v).val< i+1) :
    j=t ∨ j=u := by
  obtain ⟨b,d,_,_,front⟩ := cut.wiring
  have edge : crossing q.p (i+1) (j,v) := ⟨low,by dsimp; omega⟩
  have member : (j,v)∈cutSet q.p (i+1) L := by
    apply List.mem_toFinset.mpr
    exact List.count_pos_iff.mp (by rw [occurrence_count _ _ _ edge]; exact m.access.live _ (by dsimp;omega) (by dsimp;omega))
  rw [front] at member
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at member
  omega

theorem inner_of_other_of_route {L h i t u : Nat} {q : Program L h}
    (m : Route q i u) (cut : KSStructural.PhysicalInlet.Cut q i t u)
    (j : Nat) (ij : i< j) (jl : j< L) (tne : j≠t) (une : j≠u) :
    inner q.p (i+1) j=true := by
  apply decide_eq_true
  have each (b : Bool) : i+1≤(q.p j b).val := by
    by_contra! low
    exact ((outside_cases_of_route m cut j ij jl b low).elim tne une)
  exact ⟨each false,each true⟩

theorem minimal_gates_of_route {L h i t u : Nat} {q : Program L h}
    (m : Route q i u) (cut : KSStructural.PhysicalInlet.Cut q i t u) :
    (∀ j, u+1< j → j< L → u+1≤(q.p j false).val ∧ u+1≤(q.p j true).val) ∧
    (∀ l, i+1≤ l → l≤ u+1 → paths q.p (i+1) l=2^(tally (inner q.p (i+1)) l)) ∧
    ∀ j, i< j → j< u → j≠t → ∀ b : Bool,
      (q.p j b).val=j ∨ (j=t+1 ∧ (q.p j b).val=t) := by
  have tlate := cut.tLate; have order := cut.ordered; have final_ := cut.finalUse
  have location := outside_cases_of_route m cut
  have closed (j : Nat) (after : u+1≤ j) (jl : j< L) (v : Bool) : i+1≤(q.p j v).val := by
    by_contra! small
    have := location j (by omega) jl v small; omega
  have pre (j : Nat) (ij : i+1≤ j) (ju : j< u+1) := m.pre (j:=j) (by omega) (by omega) (by omega)
  have localGain := second_marker q.p (by omega : i+1≤ u+1) (by omega : u+1≤ L) closed pre
    (by
      intro j uj jl
      rcases m.gates j (by omega) jl with (a|a)|a
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
      · exact Or.inl a.1)
    (by
      intro j uj jl hit
      have some := (of_decide_eq_true hit).2
      rcases some with l|r
      · exact m.old (by omega) jl (b:=false) (by omega)
      · exact m.old (by omega) jl (b:=true) (by omega)) (KSStructural.PhysicalInlet.right_ratio_of_access m.access cut u (.inr rfl))
  have exact_ := exact_prefix q.p (by omega : i+1≤ u+1) pre localGain.2
  refine ⟨localGain.1,exact_,?_⟩
  have loc (j : Nat) (ij : i+1≤ j) (ju : j≤ u) (bad : inner q.p (i+1) j≠true) : j=t ∨ j=u := by
    have no : ¬(i+1≤(q.p j false).val ∧ i+1≤(q.p j true).val) := fun h => bad (decide_eq_true h)
    by_cases fst : (q.p j false).val< i+1
    · exact location j (by omega) (by omega) false fst
    · exact location j (by omega) (by omega) true (by omega)
  intro j ij ju jt
  apply actual_doubles q.p loc exact_ j (by omega) (by omega)
  by_contra fail; have := loc j (by omega) (by omega) fail; omega

end KSStructural.PhysicalRight

end

/-! ## PhysicalRightReturn -/
section

namespace KSStructural.PhysicalRight
open KSStructural.Crossings KSStructural.PhysicalCrossingBounds KSStructural.PhysicalObstruction

theorem single_input (p : Parents) {r s L l : Nat} (rs : r≤ s) (sl : s< L) (ls : l< s)
    (pair : ((p s false).val=s ∧ (p s true).val=l) ∨ ((p s true).val=s ∧ (p s false).val=l))
    (tail : ∀ j, s< j → j< L → s≤(p j false).val ∧ s≤(p j true).val) :
    paths p r L≤(paths p r s+paths p r l)*paths p s L := by
  let A := paths p r s+paths p r l
  have all (j : Nat) : s≤ j → j≤ L → paths p r j≤ A*paths p s j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro sj jl
      by_cases start : j=s
      · subst j; rw [self_paths,Nat.mul_one]; exact Nat.le_add_right _ _
      cases j with
      | zero => omega
      | succ i =>
        have fr : paths p r (i+1)=paths p r (p i false)+paths p r (p i true) := by rw [paths,if_neg (by omega)]
        have sr : paths p s (i+1)=paths p s (p i false)+paths p s (p i true) := by rw [paths,if_neg (by omega)]
        by_cases atS : i=s
        · subst i
          have old := paths_before p s l ls
          rcases pair with ⟨x,y⟩|⟨x,y⟩ <;> rw [fr,sr,x,y,self_paths,old] <;> simp [A,Nat.add_comm]
        · have post := tail i (by omega) (by omega)
          rw [fr,sr,Nat.mul_add]
          exact Nat.add_le_add (ih _ (p i false).isLt post.1 (by have := (p i false).isLt;omega))
            (ih _ (p i true).isLt post.2 (by have := (p i true).isLt;omega))
  exact all L sl.le le_rfl

theorem return_parent_of_route {L h i t u : Nat} {q : Program L h}
    (m : Route q i u) (cut : KSStructural.PhysicalInlet.Cut q i t u) (next : u+1< L)
    (b : Bool) (old : (q.p (u+1) b).val< u+1) :
    (q.p (u+1) b).val=u ∨ (u=t+1 ∧ (q.p (u+1) b).val=t) := by
  let s := u+1
  let r := i+1
  let k := (q.p s b).val
  let B := paths q.p r s
  let C := paths q.p r L
  let T := paths q.p s L
  let P := paths q.p r k
  let H := tally (missed q.p r s)
  let I := tally (inner q.p r)
  have it := cut.tLate; have tu := cut.ordered
  have rs : r≤ s := by dsimp [r,s]; omega
  have sl : s< L := next
  have ks : k< s := old
  obtain ⟨tail,exact_,_⟩ := minimal_gates_of_route m cut
  have pair : ((q.p s false).val=s ∧ (q.p s true).val=k) ∨
      ((q.p s true).val=s ∧ (q.p s false).val=k) := by
    have prior := m.old (j:=s) (by dsimp [s];omega) sl (b:=b) (Nat.le_of_lt_succ old)
    cases b <;> dsimp only [k] at ks ⊢ <;> omega
  have innerS := inner_of_other_of_route m cut s (by dsimp [s];omega) sl (by dsimp [s];omega) (by dsimp [s];omega)
  have inactive : active q.p s s=false := by
    have z := paths_before q.p s k ks
    cases b <;> dsimp only [k] at z <;> simp [active,z]
  have missedS : missed q.p r s s=true := by simp [missed,show inner q.p r s=true from innerS,inactive]
  have bump : H s< H L := tally_lt_of_hit (Nat.le_refl s) sl missedS
  have localB : B=2^(H s) := by
    rw [show H s=I s from missed_before q.p (Nat.le_refl s)]
    exact exact_ s rs le_rfl
  have boost : 2*B≤2^(H L) := by
    rw [localB,Nat.mul_comm,←pow_succ]; exact Nat.pow_le_pow_right (by decide) bump
  have heavy := KSStructural.PhysicalInlet.right_ratio_of_access m.access cut u (.inr rfl)
  change 3*2^(H L)*T<4*C at heavy
  have comp : C≤(B+P)*T := single_input q.p rs sl ks pair tail
  have substantial : B<2*P := by
    apply Nat.lt_of_mul_lt_mul_right (a:=T)
    have lb := Nat.mul_le_mul_right T (Nat.mul_le_mul_left 3 boost)
    have ub := Nat.mul_le_mul_left 4 comp
    simp only [Nat.mul_assoc,Nat.add_mul,Nat.mul_add] at ub lb heavy ⊢
    omega
  have rk : r≤ k := by by_contra! early; have z := paths_before q.p r k early; change P=0 at z; omega
  have oldP : P=2^(I k) := exact_ k rk ks.le
  have topP : B=2^(I s) := exact_ s rs le_rfl
  have no (v : Nat) (kv : k≤ v) (vs : v< s) : inner q.p r v≠true := by
    intro hit
    have up : I k< I s := tally_lt_of_hit kv vs hit
    have neq : 2*P≤ B := by
      rw [oldP,topP,Nat.mul_comm,←pow_succ]
      exact Nat.pow_le_pow_right (by decide) up
    omega
  have oldAt (v : Nat) (kv : k≤ v) (vs : v< s) : v=t ∨ v=u := by
    by_contra! neither
    exact no v kv vs (inner_of_other_of_route m cut v (by dsimp [r] at rk;omega) (by omega) neither.1 neither.2)
  have pos₁ := oldAt k le_rfl ks
  by_cases eq : k=u
  · exact Or.inl eq
  have pos₂ := oldAt (u-1) (by dsimp [s] at ks;omega) (by dsimp [s];omega)
  right
  exact ⟨by omega,by change k=t; omega⟩

end KSStructural.PhysicalRight

end

/-! ## PhysicalRepairs -/
section

namespace KSStructural.PhysicalRepairs
open KSStructural.PhysicalBypass

private theorem positive {h top old} (t : Built h top old) : ∀ x∈top::old, 0< x := by
  induction t with
  | start => simp
  | add _ hx _ inc ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl|e
    · omega
    · exact ih _ e

private theorem grow {h top old x} (t : Built h top old) (hx : x∈top::old) :
    Built h (top+x) (top::old) := by
  have pos := positive t x hx
  simpa using Built.add t (List.Mem.head _) hx (show top< top+x by omega)

theorem doubles {h P old} (t : Built h P old) (q : Nat) :
    ∃ more, Built h (2^q*P) more ∧ more.length=old.length+q ∧
      (∀ j≤ q, 2^j*P∈(2^q*P)::more) ∧ (∀ x∈P::old, x∈(2^q*P)::more) := by
  induction q with
  | zero => exact ⟨old,by simpa using t,by simp,by simp,by simp⟩
  | succ q ih =>
    obtain ⟨s,hist,sz,known,saved⟩ := ih
    have eq : 2^(q+1)*P=2^q*P+2^q*P := by rw [pow_succ]; ring
    refine ⟨2^q*P::s,eq ▸ grow hist (List.Mem.head _),by simp [sz,Nat.add_assoc],?_,?_⟩
    · intro j lim; rcases eq_or_lt_of_le lim with rfl|lt
      · exact List.Mem.head _
      · exact List.mem_cons_of_mem _ (known _ (by omega))
    · exact fun x hx => List.mem_cons_of_mem _ (saved x hx)

theorem adjacent {h P old u} (t : Built h P old) (known : u∈P::old) {q : Nat} (q1 : 1≤ q) :
    let Z := 2^q*P
    let V := Z+2*(P+u)
    ∃ more, Built h V more ∧ more.length=old.length+q+3 ∧ Z∈V::more := by
  obtain ⟨s,d,sz,ds,keep⟩ := doubles t q
  have twice : 2*P∈(2^q*P)::s := by simpa using ds 1 q1
  have us := keep _ known
  obtain ⟨v,b,lv,kept⟩ := append_values d [2*P,u,u] (by simpa using And.intro twice us)
  have eq : 2^q*P+([2*P,u,u] : List Nat).sum=2^q*P+2*(P+u) := by simp; omega
  exact ⟨v,eq ▸ b,by simpa [sz] using lv,eq ▸ kept _ (List.Mem.head _)⟩

theorem adjacent_return {h P old u} (t : Built h P old) (known : u∈P::old) (q : Nat) :
    let Z := 2^(q+1)*P
    let z := P+u
    let V := Z+2*z
    ∃ more, Built h (V+(Z+z)) more ∧ more.length=old.length+(q+1)+4 ∧
      V∈(V+(Z+z))::more := by
  let D := 2^q*P
  obtain ⟨s,d,sz,_,keep⟩ := doubles t q
  obtain ⟨es,b,len,hold⟩ := append_values d [P,u] (by simpa using And.intro (keep _ (List.Mem.head _)) (keep _ known))
  let E := D+P+u
  have eqE : D+([P,u] : List Nat).sum=E := by simp [E,Nat.add_assoc]
  have eBuilt : Built h E es := eqE ▸ b
  have dMem : D∈E::es := eqE ▸ hold _ (List.Mem.head _)
  have vBuilt := grow eBuilt (List.Mem.head _)
  have wBuilt := grow vBuilt (List.mem_cons_of_mem _ (List.Mem.head (a:=E) es))
  have yBuilt := grow wBuilt (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ dMem))
  have eqV : E+E=2^(q+1)*P+2*(P+u) := by simp [E,D,pow_succ]; ring
  have eqY : E+E+E+D=(2^(q+1)*P+2*(P+u))+(2^(q+1)*P+(P+u)) := by simp [E,D,pow_succ]; ring
  refine ⟨_,eqY ▸ yBuilt,?_,?_⟩
  · simp at len ⊢; omega
  · simp [←eqV]

theorem single_jump {h P old u} (t : Built h P old) (known : u∈P::old) (q : Nat) :
    let Z := 2^q*P
    let T := Z+(P+u)
    let V := 2*T
    (∃ more, Built h V more ∧ more.length=old.length+q+3) ∧
    (∃ more, Built h (V+(T+Z)) more ∧ more.length=old.length+q+5 ∧ V∈(V+(T+Z))::more) := by
  let Z := 2^q*P
  obtain ⟨s,d,sz,_,keep⟩ := doubles t q
  obtain ⟨ts,b,len,hold⟩ := append_values d [P,u] (by simpa using And.intro (keep _ (List.Mem.head _)) (keep _ known))
  let T := Z+(P+u)
  have eq : Z+([P,u] : List Nat).sum=T := by simp [T,Z]
  have tb : Built h T ts := eq ▸ b
  have zMem : Z∈T::ts := eq ▸ hold _ (List.Mem.head _)
  have vb := grow tb (List.Mem.head _)
  have wb := grow vb (List.mem_cons_of_mem _ (List.Mem.head (a:=T) ts))
  have yb := grow wb (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ zMem))
  have ev : T+T=2*T := by omega
  have ey : T+T+T+Z=2*T+(T+Z) := by omega
  refine ⟨⟨_,ev ▸ vb,?_⟩,⟨_,ey ▸ yb,?_,?_⟩⟩
  · simp at len ⊢; omega
  · simp at len ⊢; omega
  · change 2*T ∈ _ :: _ :: (T+T) :: _
    rw [←ev]; simp

theorem short_entrance {h P old u} (b : Built h P old) (mem : u∈P::old) :
    let z := P+u
    ∃ vals, Built h (2*P+z) vals ∧ vals.length=old.length+3 ∧ z∈(2*P+z)::vals := by
  have z := grow b mem
  have t := grow z (List.mem_cons_of_mem _ (List.Mem.head _))
  have v := grow t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.Mem.head _)))
  have eq : P+u+P+P=2*P+(P+u) := by omega
  exact ⟨_,eq ▸ v,by simp,by simp⟩

end KSStructural.PhysicalRepairs

end

/-! ## PhysicalRightSplice -/
section

namespace KSStructural.PhysicalRight
open KSStructural.Crossings KSStructural.PhysicalBypass KSStructural.PhysicalAttach KSStructural.PhysicalObstruction

theorem reject_splice_of_route {L h i t rank u : Nat} {q : Program L h} (m : Route q i u)
    (tL : t≤ L) {old : List Nat} (tree : Built rank (q.a t) old)
    (size : old.length≤ t) (better : rank< holes q.p t)
    (avail : ∀ j, Read q.p t L j → q.a j∈q.a t::old) : False := by
  obtain ⟨a,p,one,inc,last,gates,hh,seen⟩ := tree.realize
  obtain ⟨S⟩ := reattach q.a a q.p p tL q.increasing inc last q.gate gates
    (fun j hj => seen _ (avail j hj))
  let k := old.length+(L-t)
  have en : S.val k=q.a L := by
    have e := S.suffixVal (L-t); simpa [k,show t+(L-t)=L by omega] using e
  have st : S.val 0=1 := (S.prefVal _ (by omega)).trans one
  have endBad : L< score (S.val k) := by rw [en]; exact q.bad
  have rankLt : holes S.parents k< h := by
    have v := S.count (L-t) (by omega)
    rw [show t+(L-t)=L by omega,hh,q.count] at v
    change holes S.parents k + holes q.p t = rank+h at v
    omega
  have kL : k≤ L := by dsimp [k]; omega
  rcases lt_or_eq_of_le kL with low|same
  · have bound := m.access.shorter _ k _ low (labelled_site S.val S.parents k st S.gate)
    exact Nat.not_lt_of_ge (by change score (S.val k)≤ k at bound; omega) endBad
  · have g := S.gate
    change ∀ j< k, _ at g
    rw [same] at g rankLt endBad
    exact m.fewer _ rankLt ⟨⟨S.val,S.parents,st,S.inc,g,rfl,endBad⟩⟩

theorem rank_drop_of_route {L h i j t rank u : Nat} {q : Program L h} (m : Route q i u)
    (old : rank≤ holes q.p j) (ji : j≤ i) (it : i< t) :
    rank< holes q.p t := by
  have inc := holes_mono q.p ji
  have keep := holes_mono q.p (show i+1≤ t by omega)
  have hole : ¬((q.p i false).val=i ∨ (q.p i true).val=i) := by
    have := m.access.skip.1; have := m.access.skip.2; omega
  simp only [holes,if_neg hole] at keep
  omega

theorem injection_eq_of_route {L h i t u : Nat} {q : Program L h} (m : Route q i u)
    (cut : KSStructural.PhysicalInlet.Cut q i t u) (j : Nat) (which : j=t ∨ j=u) :
    q.a (j+1)=q.a j+q.a i := by
  obtain ⟨b,d,et,eu,_⟩ := cut.wiring
  have it := cut.tLate; have tu := cut.ordered; have ul := cut.finalUse
  obtain ⟨a,read⟩ : ∃ a, (q.p j a).val=i := by
    rcases which with rfl|rfl <;> first | exact ⟨_,et⟩ | exact ⟨_,eu⟩
  have ij : i< j := by omega
  have jl : j< L := by omega
  have next := m.old (j:=j) ij jl (b:=a) (by omega)
  have g := q.gate j jl
  cases a <;> rcases next with x|x <;> simp_all [Nat.add_comm]

theorem first_value_of_route {L h i t u : Nat} {q : Program L h} (m : Route q i u)
    (cut : KSStructural.PhysicalInlet.Cut q i t u) {P : Nat} (initial : q.a (i+1)=2*P) :
    q.a t=2^(t-i)*P := by
  obtain ⟨_,_,steps⟩ := minimal_gates_of_route m cut
  have it := cut.tLate; have tu := cut.ordered; have ul := cut.finalUse
  have all (v : Nat) : i< v → v≤ t → q.a v=2^(v-i)*P := by
    induction v with
    | zero => omega
    | succ v ih =>
      intro iv vt
      by_cases atI : v=i
      · subst v; simpa using initial
      have past := ih (by omega) (by omega)
      have f := steps v (by omega) (by omega) (by omega) false
      have g := steps v (by omega) (by omega) (by omega) true
      rw [q.gate v (by omega),show (q.p v false).val=v by omega,show (q.p v true).val=v by omega,
        past,show v+1-i=(v-i)+1 by omega,pow_succ]; ring
  exact all t it le_rfl

end KSStructural.PhysicalRight

end

/-! ## PhysicalRightAdjacent -/
section

namespace KSStructural.PhysicalRight
open KSStructural.Crossings KSStructural.PhysicalBypass KSStructural.PhysicalAttach KSStructural.PhysicalObstruction

theorem sum_with_of_route {L h i v j : Nat} {q : Program L h} (u : Nat) (m : Route q i u)
    (iv : i< v) (vl : v< L) (jv : j< v) (ju : j≤ u) (read : ∃ b, (q.p v b).val=j) :
    q.a (v+1)=q.a v+q.a j := by
  obtain ⟨b,r⟩ := read
  have chr := m.old iv vl (b:=b) (by omega)
  have e := q.gate v vl
  cases b <;> rcases chr with f|f <;> simp_all [Nat.add_comm]

theorem bounds_at_of_route {L h i t u : Nat} {q : Program L h}
    (m : Route q i u) (cut : KSStructural.PhysicalInlet.Cut q i t u)
    (j : Nat) (read : Read q.p (u+2) L j) : j=u+1 ∨ j=u+2 := by
  obtain ⟨lim,g,ug,gL,b,eq⟩ := read
  obtain ⟨both,_⟩ := minimal_gates_of_route m cut
  have lo := both g (by omega) gL
  cases b <;> omega

theorem separated_of_route {L h i t u : Nat} {q : Program L h}
    (m : Route q i u) (cut : KSStructural.PhysicalInlet.Cut q i t u) : t+1< u := by
  have it := cut.tLate; have tu := cut.ordered; have ul := cut.finalUse
  by_contra! near
  have adjacent : u=t+1 := by omega
  obtain ⟨k,v,ik,vk,skip,initial,_⟩ := KSStructural.PhysicalInlet.shape_of_access m.access
  obtain ⟨rank,old,tree,hole,len,hold⟩ := prefix_built q.a q.p L q.start q.increasing q.gate k (by omega)
  let P := q.a k
  let w := q.a v
  let n := t-i
  let Z := 2^n*P
  let z := P+w
  have npos : 0< n := by dsimp [n]; omega
  have ht : q.a t=Z := first_value_of_route m cut initial
  have hu : q.a u=Z+z := by
    calc
      _ = q.a t+q.a i := adjacent ▸ injection_eq_of_route m cut t (.inl rfl)
      _ = _ := by rw [ht,skip]
  have hv : q.a (u+1)=Z+2*z := by rw [injection_eq_of_route m cut u (.inr rfl),hu,skip]; dsimp [z,P,w]; omega
  have known : w∈P::old := hold _ vk.le
  by_cases returnsT : u+1< L ∧ ∃ b, (q.p (u+1) b).val=u
  · have hy : q.a (u+2)=(Z+2*z)+(Z+z) := by
      rw [sum_with_of_route u m (by omega : i< u+1) returnsT.1 (Nat.lt_succ_self u) le_rfl returnsT.2,hu,hv]
    obtain ⟨j,jn⟩ : ∃ j, n=j+1 := ⟨n-1,by omega⟩
    obtain ⟨more,done,sz,held⟩ := KSStructural.PhysicalRepairs.adjacent_return tree known j
    change Built rank ((2^(j+1)*P+2*z)+(2^(j+1)*P+z)) more at done
    change 2^(j+1)*P+2*z∈((2^(j+1)*P+2*z)+(2^(j+1)*P+z))::more at held
    rw [←jn,←hy] at done
    rw [←jn,←hy,←hv] at held
    apply reject_splice_of_route m (by omega : u+2≤ L) done (by dsimp only [n] at jn;omega)
      (rank_drop_of_route m hole (by omega) (by omega))
    intro x hx
    rcases bounds_at_of_route m cut _ hx with eq|eq
    · simpa only [eq] using held
    · simp [eq]
  · obtain ⟨more,done,sz,held⟩ := KSStructural.PhysicalRepairs.adjacent tree known (q:=n) npos
    change Built rank (Z+2*z) more at done
    change Z∈(Z+2*z)::more at held
    rw [←hv] at done held
    rw [←ht] at held
    apply reject_splice_of_route m (by omega : u+1≤ L) done (by dsimp only [n] at sz;omega)
      (rank_drop_of_route m hole (by omega) (by omega))
    rintro x ⟨xu,g,ug,gL,b,read⟩
    by_cases same : x=u+1
    · simp [same]
    have later := (minimal_gates_of_route m cut).1
    have immediate : g=u+1 := by
      by_contra! never
      have next := later g (by omega) gL
      cases b <;> omega
    subst g
    have rb := return_parent_of_route m cut gL b (by omega)
    have xt : x=t := by
      by_contra! nt
      have eu : (q.p (u+1) b).val=u := by omega
      exact returnsT ⟨gL,b,eu⟩
    simpa only [xt] using held

end KSStructural.PhysicalRight

end

/-! ## PhysicalRightExceptions -/
section

namespace KSStructural.PhysicalRight
open KSStructural.Crossings KSStructural.PhysicalBypass KSStructural.PhysicalAttach KSStructural.PhysicalObstruction

theorem extra_requires_double_of_route {L h i t u : Nat} {q : Program L h}
    (m : Route q i u) (cut : KSStructural.PhysicalInlet.Cut q i t u)
    (extra : ∃ b, (q.p (t+1) b).val=t) : t+2< u := by
  have it := cut.tLate; have tu := separated_of_route m cut; have ul := cut.finalUse
  by_contra! near
  have same : u=t+2 := by omega
  obtain ⟨k,v,ik,vk,skip,initial,_⟩ := KSStructural.PhysicalInlet.shape_of_access m.access
  obtain ⟨rank,old,tree,hole,len,hold⟩ := prefix_built q.a q.p L q.start q.increasing q.gate k (by omega)
  let P := q.a k
  let w := q.a v
  let n := t-i
  let Z := 2^n*P
  let T := Z+(P+w)
  have ht : q.a t=Z := first_value_of_route m cut initial
  have hT : q.a (t+1)=T := by rw [injection_eq_of_route m cut t (.inl rfl),ht,skip]
  have hW : q.a u=T+Z := by
    rw [same,sum_with_of_route u m (by omega : i< t+1) (by omega : t+1< L) (Nat.lt_succ_self t) (by omega) extra,hT,ht]
  have hV : q.a (u+1)=2*T := by
    rw [injection_eq_of_route m cut u (.inr rfl),hW,skip]; dsimp only [T,P,w]; omega
  obtain ⟨cheap,save⟩ := KSStructural.PhysicalRepairs.single_jump tree (hold v vk.le) n
  by_cases ret : u+1< L ∧ ∃ b, (q.p (u+1) b).val=u
  · have hY : q.a (u+2)=2*T+(T+Z) := by
      rw [sum_with_of_route u m (by omega : i< u+1) ret.1 (Nat.lt_succ_self u) le_rfl ret.2,hV,hW]
    obtain ⟨more,done,sz,held⟩ := save
    change Built rank (2*T+(T+Z)) more at done
    change 2*T∈(2*T+(T+Z))::more at held
    rw [←hY] at done held
    rw [←hV] at held
    apply reject_splice_of_route m (by omega : u+2≤ L) done (by dsimp only [n] at sz;omega)
      (rank_drop_of_route m hole (by omega) (by omega))
    intro x hx
    rcases bounds_at_of_route m cut x hx with eq|eq
    · simpa [eq] using held
    · simp [eq]
  · obtain ⟨more,done,sz⟩ := cheap
    change Built rank (2*T) more at done
    rw [←hV] at done
    apply reject_splice_of_route m (by omega : u+1≤ L) done (by dsimp only [n] at sz;omega)
      (rank_drop_of_route m hole (by omega) (by omega))
    rintro x ⟨xu,g,ug,gL,b,read⟩
    by_cases last : x=u+1
    · simp [last]
    have imm : g=u+1 := by
      by_contra! no; have picks := (minimal_gates_of_route m cut).1 g (by omega) gL; cases b <;> omega
    subst g
    have parent := return_parent_of_route m cut gL b (by omega)
    exact False.elim (ret ⟨gL,b,by omega⟩)

theorem long_entrance_of_route {L h i t u : Nat} {q : Program L h}
    (m : Route q i u) (cut : KSStructural.PhysicalInlet.Cut q i t u)
    (ordinary : ∀ b, (q.p (t+1) b).val≠t) : i+1< t := by
  have it := cut.tLate; have tu := separated_of_route m cut; have ul := cut.finalUse
  by_contra! near
  have same : t=i+1 := by omega
  obtain ⟨k,v,ik,vk,skip,initial,_⟩ := KSStructural.PhysicalInlet.shape_of_access m.access
  obtain ⟨rank,old,tree,hole,len,hold⟩ := prefix_built q.a q.p L q.start q.increasing q.gate k (by omega)
  have hT : q.a (t+1)=2*q.a k+(q.a k+q.a v) := by
    rw [injection_eq_of_route m cut t (.inl rfl),same,initial,skip]
  obtain ⟨more,done,sz,held⟩ := KSStructural.PhysicalRepairs.short_entrance tree (hold v vk.le)
  rw [←hT] at done held
  rw [←skip] at held
  apply reject_splice_of_route m (by omega : t+1≤ L) done (by omega) (rank_drop_of_route m hole (by omega) (by omega))
  rintro x ⟨xl,g,gT,gL,b,read⟩
  by_cases last : x=t+1
  · simp [last]
  have xi : x=i := by
    by_cases early : g< u
    · have step := (minimal_gates_of_route m cut).2.2 g (by omega) early (by omega) b
      rcases step with self|⟨eq,prior⟩
      · omega
      · subst g; exact False.elim (ordinary b prior)
    by_cases atU : g=u
    · subst g
      have pair := cut.wiring
      obtain ⟨bb,dd,_,w,_⟩ := pair
      have chr := m.pre (j:=u) (by omega) ul le_rfl
      cases b <;> cases dd <;> omega
    by_cases ret : g=u+1
    · subst g
      have p := return_parent_of_route m cut gL b (by omega)
      omega
    have tail := (minimal_gates_of_route m cut).1 g (by omega) gL
    cases b <;> omega
  simpa [xi] using held

end KSStructural.PhysicalRight

end

/-! ## PhysicalRightBlock -/
section

namespace KSStructural.PhysicalRight
open KSStructural.Crossings KSStructural.PhysicalObstruction

structure RightBlock {L h : Nat} (q : Program L h) (i t u : Nat) : Prop where
  firstUse : i< t
  separated : t+1< u
  finalUse : u< L
  powers : ∃ Q d : Nat, 2≤ Q ∧ 1≤ d ∧ i+Q+1+d=u ∧
    q.a u=2^d*(2^Q*q.a (i-1)+q.a i)
  exitValue : q.a (u+1)=q.a u+q.a i
  reads : ∀ g, u+1≤ g → g< L → ∀ b, u+1≤(q.p g b).val ∨ (g=u+1 ∧ (q.p g b).val=u)

private theorem double_run (a : Nat→Nat) {l u : Nat} (lu : l≤ u)
    (dbl : ∀ j, l≤ j → j< u → a (j+1)=2*a j) : a u=2^(u-l)*a l := by
  have all (v : Nat) : l≤ v → v≤ u → a v=2^(v-l)*a l := by
    induction v with
    | zero =>
      intro le _
      have eq : l=0 := by omega
      simp [eq]
    | succ v ih =>
      intro lv vu
      by_cases same : v+1=l
      · simp [same]
      rw [dbl v (by omega) (by omega),ih (by omega) (by omega),show v+1-l=(v-l)+1 by omega,pow_succ]
      ring
  exact all u lu le_rfl

theorem block_of_route {L h i t u : Nat} (q : Program L h)
    (it : i< t) (sep : t+1< u) (uL : u< L)
    (z : q.a t=2^(t-i)*q.a (i-1)) (first : q.a (t+1)=q.a t+q.a i)
    (last : q.a (u+1)=q.a u+q.a i)
    (step : ∀ j, t< j → j< u → ∀ b, (q.p j b).val=j ∨ (j=t+1 ∧ (q.p j b).val=t))
    (major : (q.p (t+1) false).val=t+1 ∨ (q.p (t+1) true).val=t+1)
    (extraDist : (∃ b, (q.p (t+1) b).val=t) → t+2< u)
    (plainDist : (∀ b, (q.p (t+1) b).val≠t) → i+1< t)
    (post : ∀ j, u+1< j → j< L → u+1≤(q.p j false).val ∧ u+1≤(q.p j true).val)
    (single : u+1< L → ∀ b, (q.p (u+1) b).val< u+1 → (q.p (u+1) b).val=u) :
    RightBlock q i t u := by
  refine ⟨it,sep,uL,?_,last,?_⟩
  · have dbl (j : Nat) (_tj : t< j) (ju : j< u)
        (plain : ∀ b, (q.p j b).val=j) : q.a (j+1)=2*q.a j := by
      rw [q.gate j (by omega),plain false,plain true]; omega
    by_cases ex : ∃ b, (q.p (t+1) b).val=t
    · have far := extraDist ex
      obtain ⟨b,rd⟩ := ex
      have jump : q.a (t+2)=q.a (t+1)+q.a t := by
        have total := q.gate (t+1) (by omega)
        change q.a (t+2)=_ at total
        cases b <;> rcases major with l|r
        · omega
        · rw [rd,r] at total; omega
        · rw [rd,l] at total; omega
        · omega
      have rest := double_run q.a (l:=t+2) (u:=u) (by omega) (by
        intro j tj ju
        exact dbl j (by omega) ju fun b => (step j (by omega) ju b).resolve_right (by omega))
      refine ⟨t-i+1,u-(t+2),by omega,by omega,by omega,?_⟩
      rw [rest,jump,first,z,pow_succ]; ring
    · have distance := plainDist (fun b hb => ex ⟨b,hb⟩)
      have rest := double_run q.a (l:=t+1) (u:=u) (by omega) (by
        intro j tj ju
        apply dbl j (by omega) ju; intro b
        rcases step j (by omega) ju b with ok|⟨eq,older⟩
        · exact ok
        · subst j; exact False.elim (ex ⟨b,older⟩))
      exact ⟨t-i,u-(t+1),by omega,by omega,by omega,by rw [rest,first,z]⟩
  · intro j uj jl b
    by_cases same : j=u+1
    · subst j
      rcases le_or_gt (u+1) (q.p (u+1) b).val with ok|old
      · exact .inl ok
      · exact .inr ⟨rfl,single jl b old⟩
    · have both := post j (by omega) jl
      left; cases b <;> first | exact both.1 | exact both.2

theorem block_of_access {L h i t u : Nat} {q : Program L h} (m : Route q i u)
    (cut : KSStructural.PhysicalInlet.Cut q i t u) : RightBlock q i t u := by
  have it := cut.tLate; have sep := separated_of_route m cut; have ul := cut.finalUse
  obtain ⟨k,v,ik,_,_,initial,_⟩ := KSStructural.PhysicalInlet.shape_of_access m.access
  have eq : k=i-1 := by omega
  rw [eq] at initial
  have basic := minimal_gates_of_route m cut
  apply block_of_route q it sep ul (first_value_of_route m cut initial) (injection_eq_of_route m cut t (.inl rfl))
    (injection_eq_of_route m cut u (.inr rfl)) (fun j tj ju => basic.2.2 j (by omega) ju (by omega))
    (m.pre (j:=t+1) (by omega) (by omega) (by omega))
    (extra_requires_double_of_route m cut) (long_entrance_of_route m cut) basic.1
  intro next b old
  exact (return_parent_of_route m cut next b old).resolve_right (by omega)

end KSStructural.PhysicalRight

end

/-! ## KnuthStolarsky -/
section

namespace KSStructural

theorem knuth_stolarsky [Fact KSStructural.PhysicalPieces.CoveredBound] : Endpoint.Target := by
  apply PhysicalFrontier.target_iff.mpr
  rintro ⟨L,h,s,o,i,w,m⟩
  obtain ⟨t,u,cut⟩ := PhysicalInlet.cut_of_access (PhysicalFrontier.access m)
  have right := PhysicalRight.block_of_access (PhysicalSealedRight.of_frontier m cut) cut
  obtain ⟨Q,d,hQ,hd,budget,X⟩ := right.powers
  exact PhysicalJoin.close m cut hQ hd budget X right.exitValue
    (fun j uj js => right.reads j uj (js.trans_le m.bound))

end KSStructural

end


namespace KSStructural.PortCertificate
open KSStructural.PhysicalPieces KSStructural.Endpoint

theorem extract_counterexample : OMA.R_oeis_a003313_R2.H2 := by
  intro n L a hc bad
  by_contra none
  have bound : CoveredBound := by
    intro m r b o ch cv
    by_contra! failed
    apply none
    refine ⟨m, r, b, o, ch, ?_, failed⟩
    intro T first step
    clear ch failed
    induction cv with
    | first sl mark valid => exact first _ mark sl valid
    | next prev f ok sl mark valid ih =>
      exact step _ _ f.e f.q f.d _ mark ih f.e_pos f.q_min f.d_pos ok sl valid
  haveI : Fact CoveredBound := ⟨bound⟩
  have ch : SiteChain n L a := hc
  have positive := (entry_bounds ch L le_rfl).1
  rw [ch.2.1] at positive
  exact (Nat.not_lt_of_ge (KSStructural.knuth_stolarsky n positive L a ch)) bad

end KSStructural.PortCertificate

theorem OMA.solution : OMA.R_oeis_a003313_R2.H2 := KSStructural.PortCertificate.extract_counterexample
