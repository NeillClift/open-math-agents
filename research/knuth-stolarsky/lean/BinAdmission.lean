import Scalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Order

/-! Universal coverage of the scalar binade admission test. -/
namespace KS.BinAdmission

def activity (j : Nat) : ℚ := (1/2 : ℚ)^j
def factor (j : Nat) : ℚ := 1 + activity j

private theorem act_pos (j : Nat) : 0 < activity j := pow_pos (by norm_num) _
private theorem fac_one (j : Nat) : 1 ≤ factor j := by unfold factor; linarith [act_pos j]
private theorem fac_pos (j : Nat) : 0 < factor j := lt_of_lt_of_le zero_lt_one (fac_one j)
private theorem act_succ (j : Nat) : activity (j+1) = activity j / 2 := by
  simp [activity,pow_succ,div_eq_mul_inv]
private theorem fac_mono (j : Nat) : factor (j+1) ≤ factor j := by
  simp only [factor,act_succ]; linarith [act_pos j]
private theorem act_cancel (j : Nat) : activity j * (2:ℚ)^j = 1 := by
  rw [activity,←mul_pow]; norm_num

/-- Counts are cumulative strictly before j, matching the state immediately
before processing grade j. -/
def before (ws : List Nat) (j : Nat) := (ws.filter (fun x => decide (x < j))).length

private theorem before_step (ws : List Nat) (j : Nat) :
    before ws (j+1) = before ws j + ws.count j := by
  induction ws with
  | nil => simp [before]
  | cons x xs ih =>
    by_cases hj : x = j
    · subst x; simp [before] at *; omega
    · by_cases low : x < j
      · have hl : x < j+1 := by omega
        simp [before,hj,low,hl] at *; omega
      · have hl : ¬ x < j+1 := by omega
        simp [before,hj,low,hl] at *; omega

def belowProduct (ws : List Nat) (j : Nat) : ℚ :=
  (ws.map (fun x => if x < j then factor x else 1)).prod

def aboveProduct (ws : List Nat) (j : Nat) : ℚ :=
  (ws.map (fun x => if j ≤ x then factor x else 1)).prod

def aboveSum (ws : List Nat) (j : Nat) : ℚ :=
  (ws.map (fun x => if j ≤ x then activity x else 0)).sum

private theorem below_pos (ws : List Nat) (j : Nat) : 0 < belowProduct ws j := by
  induction ws with
  | nil => simp [belowProduct]
  | cons x xs ih =>
    change 0 < (if x < j then factor x else 1) * belowProduct xs j
    split
    · exact mul_pos (fac_pos _) ih
    · simpa using ih

private theorem above_pos (ws : List Nat) (j : Nat) : 0 < aboveProduct ws j := by
  induction ws with
  | nil => simp [aboveProduct]
  | cons x xs ih =>
    change 0 < (if j ≤ x then factor x else 1) * aboveProduct xs j
    split
    · exact mul_pos (fac_pos _) ih
    · simpa using ih

private theorem above_sum_nonneg (ws : List Nat) (j : Nat) : 0 ≤ aboveSum ws j := by
  induction ws with
  | nil => simp [aboveSum]
  | cons x xs ih =>
    change 0 ≤ (if j ≤ x then activity x else 0) + aboveSum xs j
    split
    · exact add_nonneg (act_pos _).le ih
    · simpa using ih

private theorem below_step (ws : List Nat) (j : Nat) :
    belowProduct ws (j+1) = belowProduct ws j * (factor j)^ws.count j := by
  induction ws with
  | nil => simp [belowProduct]
  | cons x xs ih =>
    change (if x < j+1 then factor x else 1) * belowProduct xs (j+1) =
      ((if x < j then factor x else 1) * belowProduct xs j) * factor j ^ (x::xs).count j
    rw [ih,List.count_cons]
    by_cases h : x = j
    · subst x; simp [pow_succ]; ring
    · have eq : x < j+1 ↔ x < j := by omega
      simp [eq,h,mul_assoc]

private theorem above_step (ws : List Nat) (j : Nat) :
    aboveSum ws j = ws.count j * activity j + aboveSum ws (j+1) := by
  induction ws with
  | nil => simp [aboveSum]
  | cons x xs ih =>
    change (if j ≤ x then activity x else 0) + aboveSum xs j = (↑((x::xs).count j):ℚ)*activity j +
      ((if j+1 ≤ x then activity x else 0) + aboveSum xs (j+1))
    rw [ih,List.count_cons]
    by_cases h : x = j
    · subst x; simp; ring
    · have eq : j+1 ≤ x ↔ j ≤ x := by omega
      simp [eq,h,add_comm,add_left_comm,add_assoc]

private theorem above_empty (ws : List Nat) (j : Nat) (h : ∀ x ∈ ws, x < j) : aboveSum ws j = 0 := by
  induction ws with
  | nil => simp [aboveSum]
  | cons x xs ih =>
    have hx : ¬ j ≤ x := Nat.not_le.mpr (h _ (by simp))
    change (if j ≤ x then activity x else 0) + aboveSum xs j = 0
    rw [if_neg hx, ih (fun y hy => h y (by simp [hy]))]; simp

/-- The finite dyadic bound is exact with arbitrary multiplicities up to j+14.
The potential 2(j+15)·2⁻ʲ decreases by (j+14)·2⁻ʲ in one grade. -/
theorem tail_activity_sum (ws : List Nat) (j fuel : Nat)
    (ends : ∀ x ∈ ws, x < j+fuel) (counts : ∀ i, j ≤ i → ws.count i ≤ i+14) :
    aboveSum ws j ≤ (2*((j:ℚ)+15))*activity j := by
  induction fuel generalizing j with
  | zero =>
    rw [above_empty ws j (by simpa using ends)]
    exact mul_nonneg (by linarith [Nat.cast_nonneg (α:=ℚ) j]) (act_pos _).le
  | succ fuel ih =>
    have inductiveBound := ih (j+1) (fun x hx => by have := ends x hx; omega)
      (fun i hi => counts i (by omega))
    rw [above_step]
    have hh : (ws.count j : ℚ) ≤ j + 14 := by exact_mod_cast counts j (by omega)
    have step := mul_le_mul_of_nonneg_right hh (act_pos j).le
    rw [act_succ] at inductiveBound
    push_cast at inductiveBound
    linarith

private theorem tail_deficit (ws : List Nat) (j : Nat) :
    aboveProduct ws j * (1-aboveSum ws j) ≤ 1 := by
  induction ws with
  | nil => simp [aboveProduct,aboveSum]
  | cons x xs ih =>
    by_cases h : j ≤ x
    · change ((if j ≤ x then factor x else 1)*aboveProduct xs j)*
        (1-((if j≤x then activity x else 0)+aboveSum xs j)) ≤ 1
      simp only [if_pos h,factor]
      have d : (1+activity x)*(1-(activity x+aboveSum xs j)) ≤ 1-aboveSum xs j := by
        nlinarith [mul_nonneg (act_pos x).le (above_sum_nonneg xs j),sq_nonneg (activity x)]
      calc
        _ = aboveProduct xs j * ((1+activity x)*(1-(activity x+aboveSum xs j))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left d (above_pos _ _).le
        _ ≤ _ := ih
    · simpa [aboveSum,aboveProduct,h] using ih

/-- The factor 2^48/(2^48−64) for all the omitted grades, with no bound on
their number or largest grade. Only the per-grade multiplicity bound is used. -/
theorem tail48 (ws : List Nat) (counts : ∀ i, 49 ≤ i → ws.count i ≤ i+14) :
    aboveProduct ws 49 * ((2:ℚ)^48-64) ≤ 2^48 := by
  have bounded : ∃ n, ∀ x ∈ ws, x < n := by
    induction ws with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨n,h⟩ := ih (fun i hi => by have ht := counts i hi; simp [List.count_cons] at ht; omega)
      exact ⟨max n (x+1),fun y hy => by rcases List.mem_cons.mp hy with rfl|hy; omega; have := h y hy; omega⟩
  obtain ⟨n,h⟩ := bounded
  have sum := tail_activity_sum ws 49 n (fun x hx => by have := h x hx; omega) counts
  have d := tail_deficit ws 49
  have P := above_pos ws 49
  norm_num [activity] at sum ⊢
  nlinarith [mul_le_mul_of_nonneg_left sum P.le]

private theorem product_split (ws : List Nat) (j : Nat) :
    (ws.map factor).prod = belowProduct ws j * aboveProduct ws j := by
  induction ws with
  | nil => simp [belowProduct,aboveProduct]
  | cons x xs ih =>
    change factor x * (xs.map factor).prod =
      ((if x<j then factor x else 1)*belowProduct xs j) *
      ((if j≤x then factor x else 1)*aboveProduct xs j)
    rw [ih]
    by_cases lt : x < j
    · simp only [lt,Nat.not_le.mpr lt,↓reduceIte,one_mul]; ring
    · simp only [lt,Nat.le_of_not_lt lt,↓reduceIte,one_mul]; ring

private theorem scaled_factor (j : Nat) : factor j * (2:ℚ)^j = (2:ℚ)^j+1 := by
  unfold factor; rw [add_mul,one_mul,act_cancel]

private theorem scaled_product (ws : List Nat) :
    (ws.map factor).prod * (2:ℚ)^ws.sum = ↑((ws.map (fun w => 2^w+1)).prod : Nat) := by
  induction ws with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,Nat.cast_mul,Nat.cast_add,
      Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,pow_add]
    rw [←scaled_factor,←ih]; ring

private theorem initial_grade (ws : List Nat) (positive : ∀ w ∈ ws, 1 ≤ w) :
    before ws 1 = 0 ∧ belowProduct ws 1 = 1 := by
  induction ws with
  | nil => simp [before,belowProduct]
  | cons x xs ih =>
    have hx : ¬ x < 1 := Nat.not_lt.mpr (positive _ (by simp))
    have h := ih (fun a ha => positive a (by simp [ha]))
    have nz : x ≠ 0 := by omega
    simpa [before,belowProduct,nz] using h

def bitsAt (h j n : Nat) : Nat :=
  if j = 1 then Nat.log2 (h*6^n+1) else Nat.log2 h+(j+2)*n

private theorem grade_count_covers {h r c j d : Nat}
    (must : ∀ n, 1 ≤ n → n ≤ d → Scalar.pow2 (r+n) < bitsAt h j n <<< c)
    (fuel prev n : Nat) (returns : Scalar.gradeCount h r c j fuel prev = some n) :
    prev ≤ n ∧ d ≤ n := by
  induction fuel generalizing prev with
  | zero => simp [Scalar.gradeCount] at returns
  | succ fuel ih =>
    change (if bitsAt h j (prev+1) <<< c ≤ Scalar.pow2 (r+prev+1) then some prev else Scalar.gradeCount h r c j fuel (prev+1)) = some n at returns
    split at returns <;> rename_i test
    · have eq := Option.some.inj returns
      subst n
      refine ⟨le_rfl,?_⟩
      by_contra! bad
      have contra := must (prev+1) (by omega) (by omega)
      simp only [Nat.add_assoc] at test contra
      omega
    · exact ⟨by have := (ih (prev+1) returns).1; omega,(ih (prev+1) returns).2⟩

/-- The filled low-grade slots pay for the true factors already seen, with
all spare slots valued at the next grade. This invariant permits dropping
the order of the vertex list completely. -/
def prefixPaid (h : Nat) (ws : List Nat) (j prev top den : Nat) : Prop :=
  before ws j ≤ prev ∧
  (h:ℚ)*belowProduct ws j*(factor j)^(prev-before ws j)*(2:ℚ)^den ≤ top

private theorem pay_step (h : Nat) (ws : List Nat) (j prev top den n : Nat)
    (old : prefixPaid h ws j prev top den) (up : prev ≤ n) (enough : before ws (j+1) ≤ n) :
    prefixPaid h ws (j+1) n (top*(Scalar.pow2 j+1)^(n-prev)) (den+j*(n-prev)) := by
  refine ⟨enough,?_⟩
  have seen := before_step ws j
  have free : ws.count j + (n-before ws (j+1)) = (prev-before ws j)+(n-prev) := by
    have := old.1; omega
  have mono := pow_le_pow_left₀ (fac_pos (j+1)).le (fac_mono j) (n-before ws (j+1))
  have mult := mul_le_mul_of_nonneg_left mono
    (mul_nonneg (Nat.cast_nonneg (α:=ℚ) h) (below_pos ws (j+1)).le)
  have keep := mul_le_mul_of_nonneg_right mult (pow_nonneg (by norm_num : (0:ℚ) ≤ 2) (den+j*(n-prev)))
  apply le_trans keep
  have price : factor j^(n-prev)*(2:ℚ)^(j*(n-prev)) = ((2:ℚ)^j+1)^(n-prev) := by
    rw [pow_mul,←mul_pow,scaled_factor]
  have eq : (h:ℚ)*belowProduct ws (j+1)*factor j^(n-before ws (j+1))*(2:ℚ)^(den+j*(n-prev)) =
      ((h:ℚ)*belowProduct ws j*factor j^(prev-before ws j)*(2:ℚ)^den) * ((2:ℚ)^j+1)^(n-prev) := by
    rw [below_step,pow_add,←price]
    calc
      _ = ((h:ℚ)*belowProduct ws j*(factor j)^(ws.count j+(n-before ws (j+1))))*
          ((2:ℚ)^den*2^(j*(n-prev))) := by rw [pow_add]; ring
      _ = _ := by rw [free,pow_add]; ring
  rw [eq]
  have mul := mul_le_mul_of_nonneg_right old.2
    (pow_nonneg (by linarith [pow_nonneg (by norm_num : (0:ℚ) ≤ 2) j] : 0 ≤ (2:ℚ)^j+1) (n-prev))
  simpa [Scalar.pow2,Nat.one_shiftLeft] using mul

private theorem paid_unscaled (h : Nat) (ws : List Nat) (j prev top den : Nat)
    (old : prefixPaid h ws j prev top den) :
    (h:ℚ)*belowProduct ws j*(2:ℚ)^den ≤ top := by
  have lb := one_le_pow₀ (fac_one j) (n:=prev-before ws j)
  have l := mul_le_mul_of_nonneg_left lb (mul_nonneg (Nat.cast_nonneg (α:=ℚ) h) (below_pos ws j).le)
  exact le_trans (by simpa using mul_le_mul_of_nonneg_right l (pow_nonneg (by norm_num : (0:ℚ) ≤ 2) den)) old.2

private theorem visit_admits (h r c : Nat) (ws : List Nat)
    (entrance : (2:ℚ)^c ≤ (h:ℚ)*(ws.map factor).prod)
    (counts : ∀ i, 49 ≤ i → ws.count i ≤ i+14)
    (need : ∀ j, 1 ≤ j → j ≤ 48 → ∀ n, 1 ≤ n → n ≤ before ws (j+1) →
      Scalar.pow2 (r+n) < bitsAt h j n <<< c)
    (fuel j prev top den : Nat) (pos : 1 ≤ j) (end_ : j+fuel=49)
    (paid : prefixPaid h ws j prev top den) :
    Scalar.candidateVisit r c h (List.range' j fuel) prev top den = true := by
  induction fuel generalizing j prev top den with
  | zero =>
    have e : j=49 := by omega
    subst j
    have A := paid_unscaled h ws 49 prev top den paid
    have T := tail48 ws counts
    rw [product_split ws 49] at entrance
    have B := mul_le_mul_of_nonneg_right entrance (by norm_num : (0:ℚ) ≤ 2^48-64)
    have D := mul_le_mul_of_nonneg_left T (mul_nonneg (Nat.cast_nonneg (α:=ℚ) h) (below_pos ws 49).le)
    have E : (2:ℚ)^c*(2^48-64) ≤ h*belowProduct ws 49*2^48 := by
      apply le_trans B
      simpa [mul_assoc] using D
    have F := mul_le_mul_of_nonneg_right E (pow_nonneg (by norm_num : (0:ℚ) ≤ 2) den)
    have G := mul_le_mul_of_nonneg_right A (pow_nonneg (by norm_num : (0:ℚ) ≤ 2) 48)
    have rr : ((2:ℚ)^48-64)*2^(c+den) ≤ top*(2:ℚ)^48 := by
      rw [pow_add]
      calc
        _ = _ := (show ((2:ℚ)^48-64)*(2^c*2^den) = 2^c*(2^48-64)*2^den by ring)
        _ ≤ _ := F
        _ ≤ _ := (by simpa only [mul_right_comm] using G)
    simp only [List.range'_zero,Scalar.candidateVisit,decide_eq_true_eq,Scalar.pow2,Nat.shiftLeft_eq,one_mul]
    norm_num at rr ⊢
    exact_mod_cast rr
  | succ fuel ih =>
    simp only [List.range'_succ,Scalar.candidateVisit]
    split <;> rename_i he
    · rfl
    · rename_i n
      have grad := grade_count_covers (need j pos (by omega)) 40 prev n he
      exact ih (j+1) n _ _ (by omega) (by omega) (pay_step h ws j prev top den n paid grad.1 grad.2)

/-- Any finite positive grade list satisfying the grade mass inequality,
the population necessity at every admissible prefix count, and the linear
high-grade frequency bound passes the program's exact binade test. -/
theorem candidate_of_grade_data (r c : Nat) (ws : List Nat)
    (positive : ∀ w ∈ ws, 1 ≤ w)
    (mass : 2^c*2^ws.sum ≤ Scalar.packing r * (ws.map (fun w => 2^w+1)).prod)
    (empty : Scalar.pow2 r < Nat.log2 (Scalar.packing r+1) <<< c)
    (need : ∀ j, 1 ≤ j → j ≤ 48 → ∀ n, 1 ≤ n → n ≤ before ws (j+1) →
      Scalar.pow2 (r+n) < bitsAt (Scalar.packing r) j n <<< c)
    (counts : ∀ i, 49 ≤ i → ws.count i ≤ i+14) :
    Scalar.candidate r c = true := by
  have rat : (2:ℚ)^c * (2:ℚ)^ws.sum ≤ (Scalar.packing r:ℚ)* ↑((ws.map (fun w => 2^w+1)).prod : Nat) := by exact_mod_cast mass
  rw [← scaled_product ws,←mul_assoc] at rat
  have en := le_of_mul_le_mul_right rat (pow_pos (by norm_num : (0:ℚ)<2) _)
  have init := initial_grade ws positive
  have paid : prefixPaid (Scalar.packing r) ws 1 0 (Scalar.packing r) 0 := by simp [prefixPaid,init.1,init.2]
  simp only [Scalar.candidate,not_le.mpr empty,↓reduceIte]
  rw [show ((List.range 48).map (·+1)) = List.range' 1 48 by decide]
  exact visit_admits _ _ _ _ en counts need 48 1 0 _ 0 (by decide) (by decide) paid

end KS.BinAdmission
