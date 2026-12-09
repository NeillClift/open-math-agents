import Rectangle
import GradeProduct
import GradeCounts
import ResidualBridge
import Mathlib.Data.Nat.Log
import ZeroPacking
import Mathlib.Tactic.Ring

/-! Reduction of the grade product and individual population inequalities to
the absolute finite rectangle. All comparisons below use integers. -/

namespace KS.Escape
open KS.ZeroPacking (H)

private theorem H_pos (r : Nat) : 0 < H r := by
  unfold H
  split
  · exact Nat.pow_pos (by decide)
  · exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

/-- Fifth-power version of log₂ H ≤ 4r/5. The nonexistent one-vertex
residual would violate this bound under the odd-case definition of H. -/
theorem packing_fifth (r : Nat) (notOne : r ≠ 1) :
    H r ^ 5 ≤ 2^(4*r) := by
  have edge (q : Nat) : (3^q)^5 ≤ (2:Nat)^(8*q) := by
    rw [← Nat.pow_mul, Nat.mul_comm q 5, Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) q
  unfold H
  split
  next even =>
    rw [show 4*r=8*(r/2) by omega]
    exact edge _
  next odd =>
    have hr : 3 ≤ r := by omega
    let q := (r-3)/2
    have rep : r=2*q+3 := by dsimp [q]; omega
    change (5*3^q)^5 ≤ _
    rw [Nat.mul_pow, show 4*r=12+8*q by omega, Nat.pow_add]
    exact Nat.mul_le_mul (by decide) (edge q)

private theorem H_width {r : Nat} (notOne : r ≠ 1) : 5 * (H r).log2 ≤ 4*r := by
  have h : 2^(H r).log2 ≤ H r := (Nat.le_log2 (Nat.ne_of_gt (H_pos r))).mp (by omega)
  have p := (Nat.pow_le_pow_left h 5).trans (packing_fifth r notOne)
  rw [←Nat.pow_mul,Nat.mul_comm (H r).log2] at p
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp p

private theorem log_width (r j t : Nat) {F : Nat} (factor : F ≤ 2^(j+2)) :
    (H r*F^t+1).log2 ≤ (H r).log2 + 1 + (j+2)*t := by
  have hH := Nat.lt_log2_self (n := H r)
  have hF := Nat.pow_le_pow_left factor t
  rw [←Nat.pow_mul] at hF
  have := Nat.mul_lt_mul_of_pos_right hH (Nat.two_pow_pos ((j+2)*t))
  have htotal := (Nat.mul_le_mul_left (H r) hF).trans_lt this
  rw [←Nat.pow_add] at htotal
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((Nat.log2_self_le (by omega)).trans (Nat.succ_le_iff.mpr htotal))

private def criterion (r c n : Nat) : Prop :=
  (4*r + 5 + 15*n) * 2^c ≤ 5*2^(r+n)

private theorem first_exists (r c : Nat) : ∃ n, 2 ≤ n ∧ criterion r c n := by
  let n := 2*c+r+8
  refine ⟨n,by dsimp [n]; omega,?_⟩
  have big : c+2*r+4 < 2^(c+2*r+4) := Nat.lt_pow_self (by decide)
  have lin : 4*r+5+15*n ≤ 5*16*2^(c+2*r+4) := by dsimp [n]; omega
  unfold criterion
  have he : r+n=c+(c+2*r+4)+4 := by dsimp [n]; omega
  rw [he,Nat.pow_add,Nat.pow_add]
  calc
    _ ≤ (5*16*2^(c+2*r+4))*2^c := Nat.mul_le_mul_right _ lin
    _ = _ := by ring

private theorem diagonal (r c n : Nat) (hn : 2 ≤ n) (base : criterion r c n)
    (j : Nat) : (4*r+5 + 5*(j+3)*(n+j)) * 2^c ≤ 5*2^(r+(n+j)) := by
  induction j with
  | zero => simpa [criterion] using base
  | succ j ih =>
    have a : (j+4)*(n+j+1) ≤ 2*((j+3)*(n+j)) := by
      have hn' : 2 ≤ n+j := by omega
      have := Nat.mul_le_mul_left (j+2) hn'
      have id₁ : (j+4)*(n+j+1) = (j+3)*(n+j)+(n+j)+(j+4) := by ring
      have id₂ : (j+3)*(n+j) = (j+2)*(n+j)+(n+j) := by ring
      omega
    have scale := Nat.mul_le_mul_right (2^c)
      (show 4*r+5+5*((j+4)*(n+j+1)) ≤ 2*(4*r+5+5*((j+3)*(n+j))) by omega)
    have ih' := Nat.mul_le_mul_left 2 ih
    rw [show r+(n+(j+1))=(r+(n+j))+1 by omega, Nat.pow_succ]
    change _ ≤ _
    calc
      _ = (4*r+5+5*((j+4)*(n+j+1)))*2^c := by ring
      _ ≤ _ := scale
      _ = 2*((4*r+5+5*(j+3)*(n+j))*2^c) := by ring
      _ ≤ _ := ih'
      _ = _ := by ring

/-- Equation (3) written with denominators cleared. -/
def countsPossible (r c : Nat) (gs : List Nat) : Prop :=
  ∀ j, 1 ≤ j → ∀ t, t ≤ (gs.filter (· ≤ j)).length →
    2^(r+t) < (H r * (if j=1 then 6 else 2^(j+2))^t + 1).log2 * 2^c

private theorem coarse {gs : List Nat} {r c : Nat} (ne : r≠1)
    (counts : countsPossible r c gs) {j t : Nat} (positive : 1≤j)
    (allowed : t ≤ (gs.filter (· ≤ j)).length) :
    5*2^(r+t) < (4*r+5+5*(j+2)*t)*2^c := by
  have F : (if j=1 then 6 else 2^(j+2)) ≤ 2^(j+2) := by
    split
    next h => subst j; decide
    next => omega
  have hi := log_width r j t F
  have rank := H_width ne
  have lo := counts j positive t allowed
  have cap := Nat.mul_le_mul_right (2^c) (show
    5*(H r * (if j=1 then 6 else 2^(j+2))^t + 1).log2 ≤ 4*r+5+5*((j+2)*t) by omega)
  have := Nat.mul_lt_mul_of_pos_left lo (by decide : 0 < 5)
  calc
    _ < _ := this
    _ = _ := Nat.mul_assoc .. |>.symm
    _ ≤ _ := cap
    _ = _ := by ring

private theorem count_limit {r c n : Nat} {gs : List Nat}
    (ne : r ≠ 1) (counts : countsPossible r c gs) (base : criterion r c n)
    (hn : 2 ≤ n) (j : Nat) (positive : 1 ≤ j) :
    (gs.filter (· ≤ j)).length ≤ n+j-2 := by
  obtain ⟨i, rfl⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
  by_contra bad
  have a := coarse ne counts (j := i+1) (t := n+i) (by omega) (by omega)
  have b := diagonal r c n hn base i
  rw [show i+1+2=i+3 by omega] at a
  omega

private theorem mass_to_ratio {gs : List Nat} {r c k : Nat}
    (mass : 2^c * 2^gs.sum ≤ H r * (gs.map (fun w => 2^w+1)).prod)
    (envelope : 3 * 2^k * (gs.map (fun w => 2^w+1)).prod ≤ 5*3^k*2^gs.sum) :
    3*2^(c+k) ≤ H r * 3^k * 5 := by
  apply (Nat.mul_le_mul_right_iff (Nat.two_pow_pos gs.sum)).mp
  calc
    3*2^(c+k)*2^gs.sum = (3*2^k)*(2^c*2^gs.sum) := by rw [Nat.pow_add]; ring
    _ ≤ (3*2^k)*(H r*(gs.map (fun w => 2^w+1)).prod) := Nat.mul_le_mul_left _ mass
    _ = H r*(3*2^k*(gs.map (fun w => 2^w+1)).prod) := by ring
    _ ≤ H r*(5*3^k*2^gs.sum) := Nat.mul_le_mul_left _ envelope
    _ = _ := by ring

private theorem linear_cost {r c k : Nat} (ne : r ≠ 1)
    (ratio : 3*2^(c+k) ≤ H r * 3^k * 5) : 20*c ≤ 16*r + 12*k + 15 := by
  have a := Nat.pow_le_pow_left (packing_fifth r ne) 4
  simp only [← Nat.pow_mul] at a
  have a' : H r ^20 ≤ 2^(16*r) := by
    simpa only [show 4*r*4=16*r by omega] using a
  have b := Nat.pow_le_pow_left (by decide : (3:Nat)^20 ≤ 2^32) k
  simp only [←Nat.pow_mul] at b
  have d : (5:Nat)^20 ≤ 3^20*2^15 := by decide
  have upper := Nat.mul_le_mul (Nat.mul_le_mul a' b) d
  have low := Nat.pow_le_pow_left ratio 20
  simp only [Nat.mul_pow, ←Nat.pow_mul] at low
  rw [Nat.mul_comm k 20] at low
  have cost : 2^((c+k)*20) ≤ 2^(16*r+32*k+15) := by
    apply (Nat.mul_le_mul_left_iff (by decide : 0 < 3^20)).mp
    calc
      _ ≤ _ := low
      _ ≤ _ := upper
      _ = _ := by rw [Nat.pow_add,Nat.pow_add]; ring
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp cost
  omega

private theorem escape_power {x y c z pad : Nat} (step : 2^x < y*2^c)
    (bound : z+20*c ≤ 20*x+pad) : 2^z < 2^pad * y^20 := by
  have low := Nat.pow_lt_pow_left step (by decide : 20 ≠ 0)
  simp only [Nat.mul_pow,←Nat.pow_mul] at low
  apply (Nat.mul_lt_mul_right (Nat.two_pow_pos (20*c))).mp
  calc
    2^z * 2^(20*c) = 2^(z+20*c) := (Nat.pow_add ..).symm
    _ ≤ 2^(20*x+pad) := Nat.pow_le_pow_right (by decide) bound
    _ = 2^pad*2^(x*20) := by rw [Nat.mul_comm 20 x,Nat.add_comm,Nat.pow_add]
    _ < 2^pad*(y^20*2^(c*20)) := Nat.mul_lt_mul_of_pos_left low (Nat.two_pow_pos _)
    _ = _ := by rw [Nat.mul_comm c 20]; ring

private theorem one_from_counts {r c k : Nat} {gs : List Nat} (ne : r≠1)
    (counts : countsPossible r c gs) (linear : 20*c ≤ 16*r+12*k+15) (one : k=1) :
    2^(4*r) < 2^27*(1+r)^20 := by
  have zero := counts 1 (by decide) 0 (by omega)
  simp only [Nat.add_zero, Nat.pow_zero, Nat.mul_one] at zero
  have width := log_width r 1 0 (F := 6) (by decide)
  simp only [Nat.pow_zero,Nat.mul_one,Nat.mul_zero,Nat.add_zero] at width
  have h := H_width ne
  apply escape_power (x := r) (c := c) _ (by omega)
  exact zero.trans_le (Nat.mul_le_mul_right _ (by omega))

private theorem many_from_minimal {r c k : Nat} (prev : ¬criterion r c k)
    (linear : 20*c ≤ 16*r+12*k+15) :
    2^(4*(r+2*k)+5) < (2+3*(r+2*k))^20 := by
  have h := Nat.lt_of_not_ge prev
  change 5*2^(r+k) < (4*r+5+15*k)*2^c at h
  have step : 2^(r+k+1) < (2+3*(r+2*k))*2^c := by
    rw [Nat.pow_succ]
    apply (Nat.mul_lt_mul_left (by decide : 0 < 5)).mp
    calc
      _ = 2*(5*2^(r+k)) := by ring
      _ < 2*((4*r+5+15*k)*2^c) := Nat.mul_lt_mul_of_pos_left h (by decide)
      _ = (2*(4*r+5+15*k))*2^c := by ring
      _ ≤ (5*(2+3*(r+2*k)))*2^c := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  simpa using escape_power (z := 4*(r+2*k)+5) (pad := 0) step (by omega)

/-- The first failed coarse diagonal determines all cumulative count bounds.
A larger k additionally supplies the strict inequality one rank earlier. -/
private theorem choose_k {r c : Nat} {gs : List Nat}
    (ne : r ≠ 1) (counts : countsPossible r c gs) :
    ∃ k, 1 ≤ k ∧ (∀ j, 1 ≤ j → (gs.filter (fun w => decide (w≤j))).length ≤ k+j-1) ∧
      (2 ≤ k → ¬criterion r c k) := by
  classical
  let n := Nat.find (first_exists r c)
  have atN : 2 ≤ n ∧ criterion r c n := Nat.find_spec (first_exists r c)
  let k := n-1
  have arith : n=k+1 := by dsimp [k]; omega
  refine ⟨k,by omega,?_,?_⟩
  · intro j hj
    have := count_limit ne counts atN.2 atN.1 j hj
    omega
  · intro hk hk'
    exact (Nat.find_min (first_exists r c) (show k<n by omega)) ⟨hk,hk'⟩

/-- The two global inequalities suffice to force the finite rectangle once
the cumulative grade bound has been converted into its product envelope. -/
theorem rectangle_from_envelope {gs : List Nat} {r c : Nat} (ne : r ≠ 1)
    (mass : 2^c * 2^gs.sum ≤ H r * (gs.map (fun w => 2^w+1)).prod)
    (counts : countsPossible r c gs)
    (envelope : ∀ k, 1 ≤ k →
      (∀ j, 1 ≤ j → (gs.filter (fun w => decide (w≤j))).length ≤ k+j-1) →
      3 * 2^k * (gs.map (fun w => 2^w+1)).prod ≤ 5*3^k*2^gs.sum) :
    ∃ k, 1≤k ∧ k≤15 ∧ r≤31 ∧ c≤26 ∧
      ∀ j, 1≤j → (gs.filter (fun w => decide (w≤j))).length ≤ k+j-1 := by
  obtain ⟨k,hk,grades,prev⟩ := choose_k ne counts
  have linear := linear_cost ne (mass_to_ratio mass (envelope k hk grades))
  have bounds := KS.Rectangle.finite_rectangle hk linear (one_from_counts ne counts linear)
    (fun two => many_from_minimal (prev two) linear)
  exact ⟨k,hk,bounds.2.1,bounds.1,bounds.2.2,grades⟩

/-- For any finite list of positive grades, the manuscript's product and
population conditions imply the finite rectangle and the bound at all
grades, including those beyond the checker cutoff. -/
theorem grade_rectangle {gs : List Nat} {r c : Nat} (ne : r ≠ 1)
    (positive : ∀ w ∈ gs, 1 ≤ w)
    (mass : 2^c * 2^gs.sum ≤ H r * (gs.map (fun w => 2^w+1)).prod)
    (counts : countsPossible r c gs) :
    ∃ k, 1≤k ∧ k≤15 ∧ r≤31 ∧ c≤26 ∧
      ∀ j, 1≤j → (gs.filter (fun w => decide (w≤j))).length ≤ k+j-1 :=
  rectangle_from_envelope ne mass counts
    (fun k _ => KS.GradeProduct.product_of_cumulative gs k positive)

open KS.PrefixMass KS.PortGeometry KS.GraphRank KS.Propagation
open KS.Grades (grade)

/-- A violation in the specified interval realization lies in the finite
rectangle. The assumptions are about the actual graph and its total mass;
none refer to scalar admissibility, rank tests, or the rectangle. -/
theorem graph_rectangle (g : Graph V A) (p : V → P × Interval) (z : A → P × Interval)
    (u rs : List V) (nd : u.Nodup) (hz : cost g rs=0) (ne : rs.length ≠ 1)
    (as : g.anchors.Pairwise (fun a b => ¬locatedMeet (z a) (z b)))
    (rep : ∀ v a, g.touches v a ↔ locatedMeet (p v) (z a))
    (conflict : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → locatedMeet (p i) (p j) → g.rules.conflict i j)
    {C : Nat} (cap : residualCount g rs ≤ H rs.length)
    (zero : ∀ v ∈ u, g.raw v = 0 → 3 ≤ KS.GradeCounts.degree g v)
    (binade : 2^(C+cost g (u++rs)) ≤ tightMass g (u++rs))
    (viol : 2^(u.length+rs.length) < population (tightMass g (u++rs))*2^C) :
    ∃ k, 1≤k ∧ k≤15 ∧ rs.length≤31 ∧ C≤26 ∧ ∀ j, 1≤j →
      ((u.map (grade g)).filter (fun w => decide (w≤j))).length ≤ k+j-1 := by
  have pos (w) (hw : w ∈ u.map (grade g)) : 1 ≤ w := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    unfold grade
    by_cases e : g.raw v = 0
    · have h := zero v hv e
      unfold KS.GradeCounts.degree at h
      omega
    · omega
  have mass := KS.Grades.product_bound g p z u rs nd hz as rep conflict cap binade
  apply grade_rectangle ne pos (by simpa [List.map_map, Function.comp_def] using mass)
  intro j hj t ht
  exact KS.GradeCounts.all_grade_counts g u rs hz cap zero viol j hj t ht

open KS.ZeroCore KS.FactorMap

private theorem number_of_embedding [Fintype U] (g : Graph V A) (x : V)
    (f : U ↪ A) (lands : ∀ i, f i ∈ g.anchors ∧ g.touches x (f i)) :
    Fintype.card U ≤ KS.GradeCounts.degree g x := by
  classical
  let hits := g.anchors.filter (fun a => decide (g.touches x a))
  have inc : Finset.univ.map f ⊆ hits.toFinset := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨(lands i).1,decide_eq_true (lands i).2⟩)
  have cap := (Finset.card_le_card inc).trans hits.toFinset_card_le
  simp only [Finset.card_map,Finset.card_univ] at cap
  unfold KS.GradeCounts.degree
  have eq (xs : List A) : (xs.filter (fun a => decide (g.touches x a))).length =
      number (g.touches x) xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih => by_cases yes : g.touches x a <;> simp [number,yes,ih,Nat.add_comm]
  exact cap.trans_eq (eq g.anchors)

/-- An actual optimizing deletion supplies all three numerical graph inputs.
Each vertex of the lifted zero separator carries the labels of its own
neighboring isolated anchors injectively into the geometric graph. Distinct
separator vertices may touch the same anchor. -/
theorem optimized_inputs {V A : Type} [Fintype V] [DecidableEq V]
    (g : Graph V A) (N : V → Finset V)
    (symm : ∀ x y, y ∈ N x → x ∈ N y) (loopless : ∀ x, x ∉ N x)
    {S : Finset V} (opt : Optimal N S) (u rs : List V)
    (distinct : rs.Nodup) (listed : rs.toFinset = residual N S)
    (edges : ∀ x ∈ rs, ∀ y ∈ rs, y ∈ N x → g.rules.conflict x y)
    (source : ∀ v ∈ u, g.raw v = 0 → v ∈ S)
    (anchors : ∀ x ∈ S, ∃ label : ↥(isolated N S ∩ N x) ↪ A,
      ∀ a, label a ∈ g.anchors ∧ g.touches x (label a)) :
    rs.length ≠ 1 ∧ residualCount g rs ≤ H rs.length ∧
      ∀ v ∈ u, g.raw v = 0 → 3 ≤ KS.GradeCounts.degree g v := by
  classical
  let R := residual N S
  let M := induced N R
  have criterion := residual_criterion N symm opt
  obtain ⟨bs,_,hsize,_,_⟩ := KS.FactorCover.isolated_factor M
    (fun x y h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,symm _ _ (Finset.mem_filter.mp h).2⟩)
    (fun x h => loopless _ (Finset.mem_filter.mp h).2) criterion
  have size : Fintype.card R = rs.length := by
    rw [Fintype.card_coe,show R = rs.toFinset from listed.symm,List.toFinset_card_of_nodup distinct]
  have ne : rs.length ≠ 1 := by rw [←size,hsize]; omega
  refine ⟨ne,KS.ResidualBridge.actual_residual_bound g N symm loopless opt rs distinct listed edges,?_⟩
  intro v hv isZero
  have inS := source v hv isZero
  obtain ⟨f,hf⟩ := anchors v inS
  have big := deleted_vertex_touches_three N symm opt inS
  have pay := number_of_embedding g v f hf
  exact big.trans (by simpa only [Fintype.card_coe] using pay)

end KS.Escape
