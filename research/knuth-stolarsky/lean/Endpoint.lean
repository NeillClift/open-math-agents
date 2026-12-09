import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Sort
import Propagation

/-!
Interface to the LeftToSolve statement. `SiteChain` and the expression in
`Target` use exactly the site's definitions, including its lack of a
monotonicity requirement. No theorem from the problem statement is imported.
-/
namespace KS.Endpoint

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

/-- The exact-length site predicate permits unused gates, repetitions and drops.
The set records each value no greater than the target only once. All summands
of a retained sum have smaller positive value and are themselves retained. -/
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

/-- The sorted finite-index form of a parent-labelled chain. A pair may
use the same input twice. -/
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

/-- This reduction supplies the exact site format once the physical
construction bound is established for strictly increasing chains. -/
theorem target_of_sorted (construction : ∀ n d, Sorted n d →
    Propagation.population n ≤ 2 ^ (d - n.log2)) : Target := by
  intro n _ r c hc
  obtain ⟨d,hd,⟨s⟩⟩ := normalize hc
  apply (logarithmic_iff hc).2
  exact (construction n d s).trans (Nat.pow_le_pow_right (by decide) (by omega))

end KS.Endpoint
