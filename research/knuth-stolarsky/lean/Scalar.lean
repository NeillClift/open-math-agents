import Roles

/-! Integer-lattice replay of the scalar reduction in the interval manuscript.
All thresholds in this file are exact natural numbers. The mathematical
derivation of the finite rectangle and pruning tests is outside this file. -/
namespace KS.Scalar
open KS.Marked

def pow2 (n : Nat) := 1 <<< n

def packing (r : Nat) :=
  if r % 2 = 0 then 3^(r/2) else 5*3^((r-3)/2)

private theorem log2Shift (h s : Nat) (hh : h ≠ 0) :
    (h <<< s).log2 = h.log2 + s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.shiftLeft_succ, Nat.log2_two_mul (by simpa using hh), ih]
    omega

theorem log2ShiftAddOne (h s : Nat) (hh : h ≠ 0) (hs : s > 0) :
    (h <<< s + 1).log2 = h.log2 + s := by
  cases s with
  | zero => omega
  | succ s =>
    have hpos : h <<< s ≠ 0 := by simpa using hh
    rw [Nat.shiftLeft_succ, Nat.log2_def]
    rw [if_pos (by omega)]
    have half : (2 * (h <<< s) + 1) / 2 = h <<< s := by omega
    rw [half, log2Shift _ _ hh]
    omega

/-- The grade-j test is strict. Increasing the cumulative count ends when
the integer numerator can no longer have enough ones. -/
def gradeCount (h r c j : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel+1, n =>
    let bits := if j = 1 then Nat.log2 (h*6^(n+1)+1) else Nat.log2 h + (j+2)*(n+1)
    if (bits <<< c) ≤ pow2 (r+n+1) then some n
    else gradeCount h r c j fuel (n+1)

def candidateVisit (r c h : Nat) : List Nat → Nat → Nat → Nat → Bool
  | [], _, top, denExp => decide (top <<< 48 ≥ (pow2 48 - 64) <<< (c+denExp))
  | j::tail, prev, top, denExp =>
    match gradeCount h r c j 40 prev with
    | none => true
    | some n => candidateVisit r c h tail n (top * (pow2 j+1)^(n-prev)) (denExp+j*(n-prev))

/-- If a grade-count search ran out of fuel, retain the row. It cannot
reject a candidate binade through exhaustion. -/
def candidate (r c : Nat) : Bool :=
  let h := packing r
  if (Nat.log2 (h+1) <<< c) ≤ pow2 r then false
  else candidateVisit r c h ((List.range 48).map (·+1)) 0 h 0

def rectangle : List (Nat × Nat) :=
  ((List.range 32).filter (· != 1)).flatMap fun r =>
    (List.range 27).map fun c => (r,c)

def bins : List (Nat × Nat) :=
  rectangle.filter (fun (r,c) => candidate r c)

def massFloor (r c : Nat) : Nat := min (packing r) (pow2 c-1)

def rankBound (r c i : Nat) : Nat :=
  let m := massFloor r c
  let ell := if m ≤ 1 then 0 else Nat.log2 (m-1)+1
  max 1 (((pow2 (r+i) - (ell <<< c)) / (i <<< c)) - 2)

/-- A multiplier with an unreduced, positive denominator. -/
structure Ratio where
  top : Nat
  bottom : Nat
  deriving Repr

def tailBound (r c q : Nat) : Ratio :=
  let b := rankBound r c 13
  let top := pow2 (b-1)
  let init : Ratio := ⟨top, top-1⟩
  ((List.range (12-q)).map (·+q+1)).foldl (fun z i =>
    let w := max 8 (rankBound r c i)
    ⟨z.top * (pow2 w+1), z.bottom <<< w⟩) init

/-- Strict necessity for violation: floor(log2(b+1)) > 2^(r+t-c).
For a smaller-than-unit allowance it is enough to check b≥1. -/
def enoughOnes (b r t c : Nat) : Bool :=
  if r+t < c then decide (b ≥ 1)
  else decide (b+1 ≥ pow2 (pow2 (r+t-c)+1))

theorem enoughOnes_spec (b r t c : Nat) :
    enoughOnes b r t c = true ↔ pow2 (r+t) < (Nat.log2 (b+1) <<< c) := by
  rw [Nat.shiftLeft_eq]
  simp only [enoughOnes, pow2, Nat.one_shiftLeft]
  split
  next hlt =>
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      have hl : 1 ≤ Nat.log2 (b+1) := (Nat.le_log2 (by omega)).mpr (by omega)
      have hpow : 2^(r+t) < 2^c := (Nat.pow_lt_pow_iff_right (by decide)).mpr hlt
      exact Nat.lt_of_lt_of_le hpow (by simpa using Nat.mul_le_mul_right (2^c) hl)
    · intro h
      cases b with
      | zero => simp [show Nat.log2 1 = 0 by decide] at h
      | succ b => omega
  next hge =>
    have h : r+t = (r+t-c)+c := by omega
    have hp : 2^(r+t) = 2^(r+t-c)*2^c := by rw [←Nat.pow_add, ←h]
    rw [hp, Nat.mul_lt_mul_right (Nat.two_pow_pos c)]
    simpa only [decide_eq_true_eq, Nat.lt_iff_add_one_le] using
      (Nat.le_log2 (n := b+1) (k := 2^(r+t-c)+1) (by omega)).symm

def anchorSearch (r c m : Nat) (endProduct endSum : Nat) (tail : Ratio)
    (unread : List Nat) (chosen : List (Nat × Nat))
    (t wSum wProduct d num prevExponent : Nat) : List Trace :=
  let exponent := c+wSum+d
  let scaled := pow2 exponent
  let enough := enoughOnes (m*wProduct <<< d) r t c
  if t > 0 && !enough then [] else
  let isSeed := 6 ≤ exponent && exponent <<< c ≤ pow2 (r+t+1)
  match unread with
  | [] =>
    if num*tail.top < scaled*tail.bottom then []
    else if isSeed && (t = 0 || num < scaled ||
      (1 + Nat.log2 (num-scaled+1)) <<< c ≤ pow2 (r+t) ||
      prevExponent <<< c ≤ pow2 (r+t)) then []
    else [⟨r,c,chosen.reverse⟩]
  | w::rest =>
    if isSeed || num*endProduct*tail.top <
        ((scaled <<< (endSum-wSum))*wProduct)*tail.bottom then []
    else
      [0,1,2].flatMap fun beta =>
        let next := min num (scaled-1) * (pow2 (w+beta)+1)
        anchorSearch r c m endProduct endSum tail rest ((w,beta)::chosen)
          (t+1) (wSum+w) (wProduct*(pow2 w+1)) (d+beta) next exponent

/-- A future word with at most `fuel` positions and weights all at least
`lo` contributes at most (1+2^(-lo))^fuel. Both sides clear all powers-of-two
denominators. -/
theorem raw_suffix_bound (lo fuel : Nat) (ws : List Nat) (hf : ws.length ≤ fuel)
    (hw : ∀ w ∈ ws, lo ≤ w) :
    (ws.map (fun w => 2^w + 1)).prod * (2^lo)^fuel ≤
      (2^lo + 1)^fuel * 2^ws.sum := by
  induction ws generalizing fuel with
  | nil => simpa using Nat.pow_le_pow_left (Nat.le_succ (2^lo)) fuel
  | cons w ws ih =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have le2 : 2^lo ≤ 2^w := Nat.pow_le_pow_right (by decide) (hw w (by simp))
      have one : (2^w+1)*2^lo ≤ (2^lo+1)*2^w := by
        simp only [Nat.add_mul, Nat.one_mul]
        rw [Nat.mul_comm (2^w)]
        omega
      have many := ih fuel (by simpa using hf) (fun i hi => hw i (by simp [hi]))
      simpa only [List.map_cons, List.prod_cons, List.sum_cons, Nat.pow_succ, Nat.pow_add,
        Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using Nat.mul_le_mul one many

/-- The recursion fuel bounds the light list. The last
possible rank is checked separately on every retained binade. -/
def searchWeights (r c m : Nat) (tails : List Ratio) :
    Nat → Nat → Nat → List Nat → Nat → Nat → List Trace
  | fuel, q, lo, rev, product, wSum =>
    -- Every remaining finite-product factor is at most (1 + 2^(-lo)):
    -- the light weights are sorted and the heavy weights are at least 8.
    -- There are at most fuel = 13-q such factors before the common tail.
    let endTail := tails[13]?.getD ⟨1,1⟩
    if m*product * (pow2 lo+1)^fuel * endTail.top <
        pow2 (c+wSum+lo*fuel)*endTail.bottom then [] else
    let tail := tails[q]?.getD ⟨1,1⟩
    let here := if m*product*tail.top < pow2 (c+wSum)*tail.bottom then []
      else anchorSearch r c m product wSum tail rev.reverse [] 0 0 1 0 m c
    match fuel with
    | 0 => here
    | k+1 =>
      let low := max lo (rankBound r c (q+1))
      here ++ (List.range (8-low)).flatMap fun j =>
        let w := low+j
        let next := product * (pow2 w+1)
        if enoughOnes ((m*next) <<< (2*(q+1))) r (q+1) c then
          searchWeights r c m tails k (q+1) w (w::rev) next (wSum+w)
        else []

def survivors (r c : Nat) : List Trace :=
  let tails := (List.range 14).map (tailBound r c)
  searchWeights r c (massFloor r c) tails 13 0 1 [] 1 0

def statedFor (r c : Nat) : List Trace :=
  traces.filter (fun t => t.residual == r && t.binade == c)

def sameTraces (a b : List Trace) : Bool :=
  (a.all (fun x => b.contains x)) && (b.all (fun x => a.contains x))

/-- The actual finite calculation, including the binade exclusion. -/
def reported (r c : Nat) : List Trace :=
  if candidate r c then survivors r c else []

private def rowOK (r : Nat) : Bool :=
  (List.range 27).all fun c =>
    (!candidate r c || (rankBound r c 14 ≥ 8 && rankBound r c 13 ≥ 2)) &&
    sameTraces (reported r c) (statedFor r c)

/- Each bounded residual count is a separate kernel calculation to keep the
proof checker from retaining the entire finite search in memory at once. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
private theorem check0 : rowOK 0 = true := by decide
private theorem check2 : rowOK 2 = true := by decide
private theorem check3 : rowOK 3 = true := by decide
private theorem check4 : rowOK 4 = true := by decide
private theorem check5 : rowOK 5 = true := by decide
private theorem check6 : rowOK 6 = true := by decide
private theorem check7 : rowOK 7 = true := by decide
private theorem check8 : rowOK 8 = true := by decide
private theorem check9 : rowOK 9 = true := by decide
private theorem check10 : rowOK 10 = true := by decide
private theorem check11 : rowOK 11 = true := by decide
private theorem check12 : rowOK 12 = true := by decide
private theorem check13 : rowOK 13 = true := by decide
private theorem check14 : rowOK 14 = true := by decide
private theorem check15 : rowOK 15 = true := by decide
private theorem check16 : rowOK 16 = true := by decide
private theorem check17 : rowOK 17 = true := by decide
private theorem check18 : rowOK 18 = true := by decide
private theorem check19 : rowOK 19 = true := by decide
private theorem check20 : rowOK 20 = true := by decide
private theorem check21 : rowOK 21 = true := by decide
private theorem check22 : rowOK 22 = true := by decide
private theorem check23 : rowOK 23 = true := by decide
private theorem check24 : rowOK 24 = true := by decide
private theorem check25 : rowOK 25 = true := by decide
private theorem check26 : rowOK 26 = true := by decide
private theorem check27 : rowOK 27 = true := by decide
private theorem check28 : rowOK 28 = true := by decide
private theorem check29 : rowOK 29 = true := by decide
private theorem check30 : rowOK 30 = true := by decide
private theorem check31 : rowOK 31 = true := by decide

private theorem checkedRow {r : Nat} (hr : r < 32) (hne : r ≠ 1) : rowOK r = true := by
  have choices : r = 0 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28 ∨ r = 29 ∨ r = 30 ∨ r = 31 := by omega
  rcases choices with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  all_goals subst r
  · exact check0
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29
  · exact check30
  · exact check31

theorem scalar_survivor_iff {r c : Nat} (hr : r < 32) (hne : r ≠ 1) (hc : c < 27)
    (t : Trace) :
    t ∈ reported r c ↔ t ∈ traces ∧ t.residual = r ∧ t.binade = c := by
  have h := List.all_eq_true.mp (checkedRow hr hne) c (List.mem_range.mpr hc)
  have hm := (Bool.and_eq_true_iff.mp h).2
  obtain ⟨forward, backward⟩ := Bool.and_eq_true_iff.mp hm
  have he : t ∈ reported r c ↔ t ∈ statedFor r c := ⟨
    fun ht => by simpa using List.all_eq_true.mp forward t ht,
    fun ht => by simpa using List.all_eq_true.mp backward t ht⟩
  simpa [statedFor, and_assoc] using he

theorem retained_binades : bins.length = 64 := by decide

theorem trace_tail_bound {t : Trace} (ht : t ∈ traces) :
    let bound := tailBound t.residual t.binade t.light.length
    0 < bound.bottom ∧ 50 * bound.top ≤ 51 * bound.bottom := by
  have cert : traces.all (fun row =>
      let b := tailBound row.residual row.binade row.light.length
      decide (0 < b.bottom ∧ 50 * b.top ≤ 51 * b.bottom)) = true := by decide
  simpa using List.all_eq_true.mp cert t ht

theorem light_length_cutoff {r c : Nat} (hr : r < 32) (hne : r ≠ 1) (hc : c < 27)
    (hbin : candidate r c = true) : 8 ≤ rankBound r c 14 ∧ 2 ≤ rankBound r c 13 := by
  have h := List.all_eq_true.mp (checkedRow hr hne) c (List.mem_range.mpr hc)
  simpa [hbin] using (Bool.and_eq_true_iff.mp h).1

end KS.Scalar
