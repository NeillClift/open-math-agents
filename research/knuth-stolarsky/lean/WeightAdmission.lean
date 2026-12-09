import HeavyRanks
import GradeCounts

/-! A lower bound on the target mass prevents the two raw-product cuts from
losing a valid light word. All products retain their dyadic denominators. -/
namespace KS.WeightAdmission
open KS.Scalar KS.Marked

def num (ws : List Nat) := (ws.map (fun w => 2^w+1)).prod
def den (ws : List Nat) := 2^ws.sum

private theorem num_append (a b : List Nat) : num (a++b) = num a * num b := by simp [num]
private theorem den_append (a b : List Nat) : den (a++b) = den a * den b := by simp [den,Nat.pow_add]

private theorem transfer {need base n d top bot : Nat} (pos : 0<d)
    (reaches : need*d ≤ base*n) (cap : n*bot ≤ d*top) : need*bot ≤ base*top := by
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    (need*bot)*d = (need*d)*bot := by ac_rfl
    _ ≤ (base*n)*bot := Nat.mul_le_mul_right _ reaches
    _ = base*(n*bot) := Nat.mul_assoc ..
    _ ≤ base*(d*top) := Nat.mul_le_mul_left _ cap
    _ = _ := by ac_rfl

private theorem tail_cap {r c q : Nat} (mem : (r,c) ∈ bins)
    (xs : List Nat) (weights : ∀ i (hi : i<xs.length), max 8 (rankBound r c (q+i+1)) ≤ xs[i]) :
    num xs * (tailBound r c q).bottom ≤ den xs * (tailBound r c q).top := by
  simpa only [num,den,Nat.mul_comm] using KS.HeavyRanks.heavy_continuation_bound mem q xs weights

/-- This is the early cutoff at the entry to searchWeights. Values of ranks
up to thirteen are bounded by the cheapest available raw weight; every later
rank is bounded using the proved heavy-tail product. -/
theorem coarse_cut {r c m q fuel lo : Nat} (mem : (r,c) ∈ bins) (steps : q+fuel=13)
    (pre rem : List Nat) (cheapest : ∀ w ∈ rem, lo ≤ w)
    (rank : ∀ i (hi : i < rem.length), rankBound r c (q+i+1) ≤ rem[i])
    (heavy : ∀ i (hi : i < rem.length), fuel ≤ i → 8 ≤ rem[i])
    (reach : 2^c * den (pre++rem) ≤ m*num (pre++rem)) :
    pow2 (c+pre.sum+lo*fuel)*(tailBound r c 13).bottom ≤
    m*num pre*(pow2 lo+1)^fuel*(tailBound r c 13).top := by
  let a := rem.take fuel
  let b := rem.drop fuel
  have ranks (i) (hi : i < b.length) : max 8 (rankBound r c (13+i+1)) ≤ b[i] := by
    have idx : fuel+i < rem.length := by dsimp [b] at hi; simp at hi; omega
    change _ ≤ (rem.drop fuel)[i]
    rw [List.getElem_drop]
    exact Nat.max_le.mpr ⟨heavy _ idx (by omega), by simpa [←steps,Nat.add_assoc] using rank _ idx⟩
  have hc := tail_cap mem b ranks
  have ha := KS.Scalar.raw_suffix_bound lo fuel a (List.length_take_le _ _)
    (fun w hw => cheapest w (List.mem_of_mem_take hw))
  have hcap : num rem * ((2^lo)^fuel * (tailBound r c 13).bottom) ≤
      den rem * ((2^lo+1)^fuel * (tailBound r c 13).top) := by
    rw [← List.take_append_drop fuel rem,num_append,den_append]
    simpa only [a,b,num,den,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul ha hc
  rw [num_append,den_append,←Nat.mul_assoc,←Nat.mul_assoc] at reach
  have h := transfer (Nat.two_pow_pos rem.sum) reach hcap
  simp only [pow2,Nat.one_shiftLeft]
  rw [Nat.pow_add,Nat.pow_add,Nat.pow_mul]
  simpa only [pow2,Nat.one_shiftLeft,den,Nat.mul_assoc] using h

/-- This is the branch for a completely specified light word. -/
theorem word_cut {r c m : Nat} (mem : (r,c) ∈ bins) (pre heavy : List Nat)
    (rank : ∀ i (hi : i < heavy.length), max 8 (rankBound r c (pre.length+i+1)) ≤ heavy[i])
    (reach : 2^c*den (pre++heavy) ≤ m*num (pre++heavy)) :
    pow2 (c+pre.sum)*(tailBound r c pre.length).bottom ≤ m*num pre*(tailBound r c pre.length).top := by
  rw [num_append,den_append,←Nat.mul_assoc,←Nat.mul_assoc] at reach
  have h := transfer (Nat.two_pow_pos heavy.sum) reach (tail_cap mem heavy rank)
  simpa only [pow2,Nat.one_shiftLeft,den,Nat.pow_add] using h

private def table (r c : Nat) := (List.range 14).map (tailBound r c)

private theorem lookup (r c i : Nat) (hi : i ≤ 13) :
    (table r c)[i]?.getD ⟨1,1⟩ = tailBound r c i := by
  have h : i < (table r c).length := by simp [table]; omega
  rw [List.getElem?_eq_getElem h]
  simp [table]

private theorem visit {r c m : Nat} (mem : (r,c) ∈ bins) (t : Trace)
    (heavy : List Nat) (high : ∀ w ∈ heavy, 8 ≤ w) (light : List Nat) (pre : List Nat)
    (fuel lo : Nat) (steps : pre.length+fuel=13) (fits : light.length ≤ fuel)
    (small : ∀ w ∈ light, w < 8) (ordered : light.Pairwise (· ≤ ·))
    (low : ∀ w ∈ light++heavy, lo ≤ w)
    (rank : ∀ i (hi : i < (light++heavy).length),
      rankBound r c (pre.length+i+1) ≤ (light++heavy)[i])
    (reach : 2^c * den ((pre++light)++heavy) ≤ m * num ((pre++light)++heavy))
    (enough : ∀ j, j<light.length →
      enoughOnes ((m * num (pre++light.take (j+1))) <<< (2*(pre.length+j+1)))
        r (pre.length+j+1) c = true)
    (anchor : t ∈ anchorSearch r c m (num (pre++light)) (pre++light).sum
      (tailBound r c (pre++light).length) (pre++light) [] 0 0 1 0 m c) :
    t ∈ searchWeights r c m (table r c) fuel pre.length lo pre.reverse (num pre) pre.sum := by
  induction light generalizing pre fuel lo with
  | nil =>
    have ranked (i) (hi : i<heavy.length) : max 8 (rankBound r c (pre.length+i+1)) ≤ heavy[i] := by
      exact Nat.max_le.mpr ⟨high _ (List.getElem_mem hi),by simpa using rank i (by simpa using hi)⟩
    have stop := word_cut mem pre heavy ranked (by simpa using reach)
    have start := coarse_cut (m:=m) mem steps pre heavy (by simpa using low)
      (by simpa using rank) (fun i hi _ => high _ (List.getElem_mem hi)) (by simpa using reach)
    have here := anchor
    simp only [List.append_nil] at here
    cases fuel <;> rw [searchWeights] <;>
      simp only [lookup r c 13 (by decide),lookup r c pre.length (by omega),
        Nat.not_lt.mpr start,Nat.not_lt.mpr stop,↓reduceIte,List.reverse_reverse] <;>
      first | exact here | exact List.mem_append_left _ here
  | cons w ws ih =>
    cases fuel with
    | zero => simp at fits
    | succ f =>
      have remainingHigh (i) (hi : i < ((w::ws)++heavy).length) (last : f+1 ≤ i) :
          8 ≤ ((w::ws)++heavy)[i] := by
        have p : (w::ws).length ≤ i := by omega
        rw [List.getElem_append_right p]
        exact high _ (List.getElem_mem _)
      have start := coarse_cut mem steps pre ((w::ws)++heavy) low rank remainingHigh
        (by simpa [List.append_assoc] using reach)
      have m1 : max lo (rankBound r c (pre.length+1)) ≤ w := Nat.max_le.mpr
        ⟨low _ (by simp),by simpa using rank 0 (by simp)⟩
      have wsmall := small w (by simp)
      let j := w - max lo (rankBound r c (pre.length+1))
      have choice : max lo (rankBound r c (pre.length+1)) + j = w := by dsimp [j]; omega
      have inside : j < 8-max lo (rankBound r c (pre.length+1)) := by omega
      have test := enough 0 (by simp)
      simp only [Nat.zero_add,Nat.add_zero,List.take_succ_cons,List.take_zero] at test
      have stepRank (i) (hi : i<(ws++heavy).length) :
          rankBound r c ((pre++[w]).length+i+1) ≤ (ws++heavy)[i] := by
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using rank (i+1) (by simpa using hi)
      have next := ih (pre++[w]) f w (by simp; omega) (by simpa using fits)
        (fun x hx => small x (by simp [hx])) (List.pairwise_cons.mp ordered).2
        (fun x hx => (List.mem_append.mp hx).elim ((List.pairwise_cons.mp ordered).1 x)
          (fun hh => Nat.le_trans (by omega) (high x hh))) stepRank
        (by simpa [List.append_assoc] using reach) (by
          intro i hi
          simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.take_succ_cons,List.append_assoc]
            using enough (i+1) (by simpa using hi))
        (by simpa [List.append_assoc] using anchor)
      rw [searchWeights]
      simp only [lookup r c 13 (by decide),Nat.not_lt.mpr start,↓reduceIte]
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨j,List.mem_range.mpr inside,?_⟩
      rw [choice]
      have et : enoughOnes ((m*(num pre*(pow2 w+1))) <<< (2*(pre.length+1))) r (pre.length+1) c = true := by
        simpa only [num,List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Nat.mul_one,pow2,Nat.one_shiftLeft] using test
      rw [if_pos et]
      simpa only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,
        List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
        List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,List.map_append,List.prod_append,num,
        List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Nat.mul_one,pow2,Nat.one_shiftLeft] using next

/-- Every admissible sorted light word leads to its anchor search in the
actual scalar program. Heavy words may have arbitrary length. -/
theorem word_reaches_survivors {r c : Nat} (mem : (r,c) ∈ bins) (t : Trace)
    (light heavy : List Nat) (len : light.length ≤ 13)
    (small : ∀ w ∈ light, w < 8) (high : ∀ w ∈ heavy, 8 ≤ w)
    (positive : ∀ w ∈ light++heavy, 1 ≤ w) (sorted : light.Pairwise (· ≤ ·))
    (rank : ∀ i (hi : i < (light++heavy).length), rankBound r c (i+1) ≤ (light++heavy)[i])
    (reach : 2^c * den (light++heavy) ≤ massFloor r c * num (light++heavy))
    (enough : ∀ j, j<light.length → enoughOnes ((massFloor r c * num (light.take (j+1))) <<<
      (2*(j+1))) r (j+1) c = true)
    (anchor : t ∈ anchorSearch r c (massFloor r c) (num light) light.sum
      (tailBound r c light.length) light [] 0 0 1 0 (massFloor r c) c) :
    t ∈ survivors r c := by
  exact visit mem t heavy high light [] 13 1 (by decide) len small sorted positive
    (by simpa using rank) (by simpa using reach) (by simpa using enough) (by simpa using anchor)

end KS.WeightAdmission
