import Scalar
namespace KS.HeavyRanks
open KS.Scalar

private theorem quotient_step (f d cost i : Nat) (hi : 2 ≤ i)
    (hd : 0 < d) (hcost : cost ≤ f) (hscale : 2 * ((i + 1) * d) ≤ f) :
    (f-cost)/(i*d) + 1 ≤ (2*f-cost)/((i+1)*d) := by
  let q := (f-cost)/(i*d)
  have hq : q*(i*d) ≤ f-cost := Nat.div_mul_le_self _ _
  have htwice : 2*(q*d) ≤ q*(i*d) := by
    simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      using Nat.mul_le_mul_right (q*d) hi
  have hsum : q*d + (i+1)*d ≤ f := by omega
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) hd)).mpr
  change (q+1)*((i+1)*d) ≤ 2*f-cost
  calc
    _ = q*(i*d) + (q*d + (i+1)*d) := by simp [Nat.add_mul, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    _ ≤ 2*f-cost := by omega

private def ell (r c : Nat) :=
  let m := massFloor r c
  if m ≤ 1 then 0 else Nat.log2 (m-1)+1

private def raw (r c i : Nat) : Nat :=
  (pow2 (r+i) - ell r c * pow2 c)/(i*pow2 c)

private theorem rank_eq (r c i : Nat) :
    rankBound r c i = max 1 (raw r c i - 2) := by
  simp only [rankBound,raw,ell,pow2,Nat.shiftLeft_eq,Nat.one_mul]

private theorem pow2_succ (n : Nat) : pow2 (n+1) = 2*pow2 n := by
  simp [pow2, Nat.shiftLeft_succ]

private def growthBase (r c : Nat) : Bool :=
  decide (ell r c * pow2 c ≤ pow2 (r+13) ∧ 2*(14*pow2 c) ≤ pow2 (r+13) ∧
    4 ≤ raw r c 13)

/- Tested on every retained row, including those with no final light trace. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
private theorem growthRows : bins.all (fun (r,c) => growthBase r c) = true := by decide

private theorem atRank (r c : Nat) (mem : (r,c) ∈ bins) (k : Nat) :
    ell r c * pow2 c ≤ pow2 (r+(13+k)) ∧
    2*((13+k+1)*pow2 c) ≤ pow2 (r+(13+k)) ∧
    4 ≤ raw r c (13+k) := by
  induction k with
  | zero => simpa [growthBase] using List.all_eq_true.mp growthRows (r,c) mem
  | succ k ih =>
    obtain ⟨hcost, hscale, hraw⟩ := ih
    have hstep := quotient_step (pow2 (r+(13+k))) (pow2 c) (ell r c * pow2 c)
      (13+k) (by omega) (by simpa [pow2, Nat.one_shiftLeft] using Nat.two_pow_pos c) hcost hscale
    have double : pow2 (r+(13+(k+1))) = 2 * pow2 (r+(13+k)) := by
      rw [show r+(13+(k+1)) = r+(13+k)+1 by omega, pow2_succ]
    have twice : pow2 c ≤ (13+k+1)*pow2 c := by
      simpa using Nat.mul_le_mul_right (pow2 c) (show 1 ≤ 13+k+1 by omega)
    have expand : (13+(k+1)+1)*pow2 c = (13+k+1)*pow2 c + pow2 c := by
      rw [show 13+(k+1)+1 = (13+k+1)+1 by omega, Nat.add_mul, Nat.one_mul]
    constructor
    · rw [double]; omega
    constructor
    · rw [double,expand]; omega
    · change 4 ≤ (pow2 (r+(13+(k+1)))-ell r c*pow2 c)/((13+(k+1))*pow2 c)
      rw [double]
      exact Nat.le_trans hraw (Nat.le_trans (Nat.le_succ _) hstep)

theorem weight_rank_grows {r c : Nat} (mem : (r,c) ∈ bins) (k : Nat) :
    rankBound r c (13+k) + 1 ≤ rankBound r c (13+k+1) := by
  obtain ⟨hcost,hscale,hraw⟩ := atRank r c mem k
  have h := quotient_step (pow2 (r+(13+k))) (pow2 c) (ell r c*pow2 c)
    (13+k) (by omega) (by simpa [pow2, Nat.one_shiftLeft] using Nat.two_pow_pos c) hcost hscale
  have double : pow2 (r+(13+k+1)) = 2*pow2 (r+(13+k)) := by
    rw [show r+(13+k+1)=r+(13+k)+1 by omega, pow2_succ]
  have hr : raw r c (13+k)+1 ≤ raw r c (13+k+1) := by
    simpa only [raw,double] using h
  simp only [rank_eq]
  omega

theorem weight_rank_tail {r c : Nat} (mem : (r,c) ∈ bins) (k : Nat) :
    rankBound r c 13 + k ≤ rankBound r c (13+k) := by
  induction k with
  | zero => simp
  | succ k ih => exact Nat.le_trans (Nat.succ_le_succ ih) (weight_rank_grows mem k)

private theorem telescope_step {d e : Nat} (hd : 0 < d) (he : 2*d ≤ e) :
    2 * ((d-1)*(e+1)) ≤ e*(2*d-1) := by
  cases d with
  | zero => omega
  | succ n =>
    have h : 2*(n+1)-1 = 2*n+1 := by omega
    rw [h, Nat.add_sub_cancel]
    have ident : e*(2*n+1) = 2*(n*e)+e := by
      simp [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm]
    rw [ident, Nat.mul_add, Nat.mul_one, Nat.mul_add]
    omega

/-- A product of factors 1+2^(-w) whose exponents satisfy w_i≥u+1+i
is at most 2^u/(2^u-1), when u>0. The inequality below is cleared of
denominators and also holds at u=0. -/
theorem geometric_tail (u : Nat) (ws : List Nat)
    (hw : ∀ i (hi : i < ws.length), u+1+i ≤ ws[i]) :
    (2^u - 1) * (ws.map (fun w => 2^w+1)).prod ≤ 2^u * 2^ws.sum := by
  induction ws generalizing u with
  | nil => simp
  | cons w ws ih =>
    have hhead := hw 0 (by simp)
    have e : 2*(2^u) ≤ 2^w := by
      have := Nat.pow_le_pow_right (n := 2) (by decide) (by simpa using hhead : u+1 ≤ w)
      simpa [Nat.pow_succ,Nat.mul_comm] using this
    have co := telescope_step (Nat.two_pow_pos u) e
    have suff := ih (u+1) (fun i hi => by
      have bound := hw i.succ (by simpa using hi)
      change u+1+(i+1) ≤ ws[i] at bound
      omega)
    rw [Nat.pow_succ, Nat.mul_comm (2^u) 2] at suff
    have first := Nat.mul_le_mul_right (ws.map (fun w => 2^w+1)).prod co
    have second := Nat.mul_le_mul_left (2^w) suff
    rw [Nat.mul_assoc (2^w) (2*2^u-1)] at first
    have both := Nat.le_trans first second
    apply (Nat.mul_le_mul_left_iff (k := 2) (by decide)).mp
    simpa only [List.map_cons,List.prod_cons,List.sum_cons,Nat.pow_add,Nat.mul_assoc,
      Nat.mul_left_comm,Nat.mul_comm] using both

theorem heavy_product_from_13 {r c : Nat} (mem : (r,c) ∈ bins) (ws : List Nat)
    (hw : ∀ i (hi : i < ws.length), rankBound r c (13+i) ≤ ws[i]) :
    (2^(rankBound r c 13 - 1) - 1) * (ws.map (fun w => 2^w+1)).prod ≤
      2^(rankBound r c 13 - 1) * 2^ws.sum := by
  have hr : 1 ≤ rankBound r c 13 := Nat.le_max_left _ _
  apply geometric_tail
  intro i hi
  have grow := weight_rank_tail mem i
  have bound := hw i hi
  omega

private def ntop (ws : List Nat) := (ws.map (fun w => 2^w+1)).prod
private def nden (ws : List Nat) := 2^ws.sum
private def mweight (r c i : Nat) := max 8 (rankBound r c i)

private theorem partial_minima (xs ys : List Nat) (h : xs.length ≤ ys.length)
    (hmin : ∀ i (hi : i < xs.length), ys[i]'(by omega) ≤ xs[i]) :
    ntop xs * nden ys ≤ ntop ys * nden xs := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => simp [ntop,nden]
    | cons x xs =>
      change xs.length+1 ≤ 0 at h
      omega
  | cons y ys ih =>
    cases xs with
    | nil =>
      have rest := ih [] (by simp) (by simp)
      have one : 2^y ≤ 2^y+1 := Nat.le_succ _
      simpa [ntop,nden,Nat.pow_add] using Nat.mul_le_mul one rest
    | cons x xs =>
      have lower := hmin 0 (by simp)
      change y ≤ x at lower
      have powers : 2^y ≤ 2^x := Nat.pow_le_pow_right (by decide) lower
      have one : (2^x+1)*2^y ≤ (2^y+1)*2^x := by
        simp only [Nat.add_mul,Nat.one_mul]
        rw [Nat.mul_comm (2^x)]; omega
      have rest := ih xs (by simpa using h) (fun i hi => by
        exact hmin (i+1) (by simpa using hi))
      simpa only [ntop,nden,List.map_cons,List.sum_cons,List.prod_cons,Nat.pow_add,
        Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul one rest

private def heaped (r c : Nat) (a : Ratio) (i : Nat) : Ratio :=
  let w := mweight r c i
  ⟨a.top * (pow2 w+1), a.bottom <<< w⟩

private theorem fold_formula (r c : Nat) (inds : List Nat) (a : Ratio) :
    inds.foldl (heaped r c) a =
      ⟨a.top * ntop (inds.map (mweight r c)), a.bottom * nden (inds.map (mweight r c))⟩ := by
  induction inds generalizing a with
  | nil => cases a; simp [ntop,nden]
  | cons i is ih =>
    rw [List.foldl_cons,ih]
    simp [ntop,nden,heaped,pow2,Nat.shiftLeft_eq,Nat.pow_add,Nat.mul_assoc]

private def geo (r c : Nat) : Ratio :=
  let d := pow2 (rankBound r c 13-1)
  ⟨d,d-1⟩

private def minima (r c q : Nat) : List Nat :=
  ((List.range (12-q)).map (·+q+1)).map (mweight r c)

private theorem tailFactor (r c q : Nat) : tailBound r c q =
    ⟨(geo r c).top * ntop (minima r c q),(geo r c).bottom * nden (minima r c q)⟩ := by
  exact fold_formula r c _ _

/-- For *any finite number* of omitted weights, the exact heavy multiplier
used by the scalar and layout certificates bounds their raw product. The
first omitted positive has rank q+1, and every omitted weight is at least 8. -/
theorem heavy_continuation_bound {r c : Nat} (mem : (r,c) ∈ bins) (q : Nat) (ws : List Nat)
    (hw : ∀ i (hi : i < ws.length), max 8 (rankBound r c (q+i+1)) ≤ ws[i]) :
    (tailBound r c q).bottom * (ws.map (fun w => 2^w+1)).prod ≤
    (tailBound r c q).top * 2^ws.sum := by
  let k := 12-q
  let head := ws.take k
  let rest := ws.drop k
  have llen : (minima r c q).length = k := by simp [minima,k]
  have correct : head.length ≤ (minima r c q).length := by
    rw [llen]; apply List.length_take_le
  have part := partial_minima head (minima r c q) correct (fun i hi => by
    have hws : i < ws.length := Nat.lt_of_lt_of_le hi (List.length_take_le' _ _)
    simpa [head,minima,mweight,Nat.add_comm i q] using hw i hws)
  have inf : (geo r c).bottom * ntop rest ≤ (geo r c).top * nden rest := by
    simp only [geo,pow2,Nat.one_shiftLeft,ntop,nden]
    apply geometric_tail (rankBound r c 13 - 1) rest
    intro i hi
    have hh : k+i < ws.length := by have := hi; simp [rest] at this; omega
    have lower := Nat.le_trans (Nat.le_max_right _ _) (hw (k+i) hh)
    have offset : 13 ≤ q+(k+i)+1 := by dsimp [k]; omega
    have hupper := weight_rank_tail mem (q+(k+i)+1-13)
    rw [show 13+(q+(k+i)+1-13) = q+(k+i)+1 by omega] at hupper
    have hb : 1 ≤ rankBound r c 13 := Nat.le_max_left _ _
    have offi : i ≤ q+(k+i)+1-13 := by dsimp [k]; omega
    change _ ≤ (ws.drop k)[i]
    rw [List.getElem_drop]
    omega
  have whole := Nat.mul_le_mul part inf
  rw [tailFactor]
  have restore : ws = head ++ rest := (List.take_append_drop _ _).symm
  rw [restore]
  simpa only [ntop,nden,List.map_append,List.prod_append,List.sum_append,
    Nat.pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using whole

end KS.HeavyRanks
