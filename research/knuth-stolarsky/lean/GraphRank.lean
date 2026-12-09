import PrefixMass
import Scalar

/-! Equation (6) for a fixed set of light vertices and arbitrary outside choices. -/
namespace KS.GraphRank
open KS.PrefixMass
open KS.Propagation (population)
noncomputable section
open Classical

private def sumOn {X : Type} (xs : List X) (f : X → Nat) := (xs.map f).sum
private theorem sum_plus {X : Type} (xs : List X) (f h : X → Nat) :
    sumOn xs (fun x => f x + h x) = sumOn xs f + sumOn xs h := by
  induction xs with
  | nil => simp [sumOn]
  | cons a xs ih => simp only [sumOn,List.map_cons,List.sum_cons] at *; omega

private theorem sum_le {X : Type} (xs : List X) {f h : X → Nat} (bound : ∀ x ∈ xs, f x ≤ h x) :
    sumOn xs f ≤ sumOn xs h := by
  induction xs with
  | nil => simp [sumOn]
  | cons a xs ih =>
    exact Nat.add_le_add (bound a (by simp)) (ih (fun x hx => bound x (by simp [hx])))

private theorem sum_mul {X : Type} (xs : List X) (f : X → Nat) (K : Nat) :
    sumOn xs (fun x => f x*K) = sumOn xs f*K := by
  induction xs with
  | nil => simp [sumOn]
  | cons a xs ih => simpa only [sumOn, List.map_cons,List.sum_cons,Nat.add_mul] using congrArg (f a*K + ·) ih

private theorem sum_choice_append {V : Type} (xs ys : List V) (f : List V → Nat) :
    sumOn (choices (xs++ys)) f =
      sumOn (choices xs) (fun s => sumOn (choices ys) (fun t => f (s++t))) := by
  induction xs generalizing f with
  | nil => simp [choices,sumOn]
  | cons a xs ih =>
    simp only [List.cons_append, choices,List.map_append,List.sum_append,List.map_map, List.cons_append, sumOn,Function.comp_def] at *
    rw [ih f, ih (fun s => f (a::s))]

private theorem arities (vs : List V) : (choices vs).length = 2^vs.length := by
  induction vs with
  | nil => simp [choices]
  | cons a vs ih => simp [choices, ih,Nat.pow_succ]; omega

private def rawSum (g : Graph V A) (vs : List V) := (vs.map g.raw).sum
def touched (g : Graph V A) (vs : List V) := number (hit g vs) g.anchors

private theorem touched_append (g : Graph V A) (x y : List V) :
    touched g x ≤ touched g (x++y) ∧ touched g (x++y) ≤ touched g x+touched g y := by
  have h (s : List A) : number (hit g x) s ≤ number (hit g (x++y)) s ∧
      number (hit g (x++y)) s ≤ number (hit g x) s+number (hit g y) s := by
    induction s with
    | nil => simp [number]
    | cons a s ih =>
      have ij : hit g (x++y) a ↔ hit g x a ∨ hit g y a := by simp [hit,List.mem_append]; grind
      simp only [number,ij]
      by_cases l : hit g x a <;> by_cases r : hit g y a <;> simp [l,r] <;> omega
  exact h g.anchors

private theorem append_range (g : Graph V A) (x y : List V) :
    cost g x + rawSum g y ≤ cost g (x++y) ∧ cost g (x++y) ≤ cost g x + cost g y := by
  have := touched_append g x y
  simp only [cost,rawSum,List.map_append,List.sum_append,touched] at *
  omega

private theorem sub_sum {x y : List Nat} (h : x.Sublist y) : x.sum ≤ y.sum := by
  induction h with
  | slnil => simp
  | cons a _ ih => simp; omega
  | cons_cons a _ ih => simp; omega

private theorem subsetProduct (g : Graph V A) (xs : List V) :
    sumOn (choices xs) (fun l => 2^(rawSum g xs - rawSum g l)) =
      (xs.map (fun v => 2^(g.raw v)+1)).prod := by
  induction xs with
  | nil => simp [sumOn,choices,rawSum]
  | cons v xs ih =>
    have hle {l : List V} (hl : l ∈ choices xs) : rawSum g l ≤ rawSum g xs := by
      have sub := (sublist_of_choice hl).map g.raw
      exact sub_sum sub
    have om : sumOn (choices xs) (fun l => 2^(rawSum g (v::xs) - rawSum g l)) =
        sumOn (choices xs) (fun l => 2^(rawSum g xs - rawSum g l)) * 2^(g.raw v) := by
      rw [← sum_mul]
      apply Nat.le_antisymm <;> apply sum_le <;> intro l hl
      all_goals
        have b := hle hl
        have e : rawSum g (v::xs) - rawSum g l = (rawSum g xs-rawSum g l)+g.raw v := by
          change g.raw v + rawSum g xs - rawSum g l = _; omega
        rw [e,Nat.pow_add]
        exact Nat.le_refl _
    have take_ : sumOn (choices xs) (fun l => 2^(rawSum g (v::xs)-rawSum g (v::l))) =
        sumOn (choices xs) (fun l => 2^(rawSum g xs-rawSum g l)) := by
      simp [rawSum,sumOn,Nat.add_sub_add_left]
    change sumOn ((choices xs)++(choices xs).map (v::·)) _ = _
    simp only [sumOn,List.map_append,List.sum_append,List.map_map,Function.comp_def] at om take_ ⊢
    rw [om,take_]
    unfold sumOn at ih
    rw [ih]
    simp [Nat.add_mul,Nat.mul_comm]

/-- Number of ordinary independent selections from the residual zero graph.
Extra root requirements are allowed in the full graph and can only remove rows. -/
def residualCount (g : Graph V A) (rs : List V) : Nat :=
  sumOn (choices rs) fun s => if ∀ i ∈ s, ∀ j ∈ s, ¬g.rules.conflict i j then 1 else 0

/-- Count the residual selections in any equivalent Boolean representation. -/
theorem residualCount_filter (g : Graph V A) (rs : List V) (ok : List V → Bool)
    (correct : ∀ s, ok s = true ↔ ∀ i ∈ s, ∀ j ∈ s, ¬g.rules.conflict i j) :
    residualCount g rs = ((choices rs).filter ok).length := by
  unfold residualCount sumOn
  generalize choices rs = ls
  induction ls with
  | nil => rfl
  | cons s ls ih =>
    by_cases h : ok s = true
    · rw [List.map_cons,List.sum_cons,if_pos ((correct s).mp h),ih,List.filter_cons_of_pos h,List.length_cons,Nat.add_comm]
    · rw [List.map_cons,List.sum_cons,if_neg (mt (correct s).mpr h),ih,Nat.zero_add,List.filter_cons_of_neg h]

theorem residualCount_mass (g : Graph V A) (rs : List V) (zero : cost g rs = 0)
    (free : ∀ x ∈ rs, ∀ y ∈ rs, ¬g.rules.requires x y) :
    residualCount g rs = tightMass g rs := by
  unfold residualCount sumOn tightMass mass
  rw [zero]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  have sub := sublist_of_choice hs
  have eq : relaxed g rs s ↔ ∀ i ∈ s, ∀ j ∈ s, ¬g.rules.conflict i j :=
    ⟨And.left, fun h => ⟨h,fun x hx y hy owed => False.elim (free x (sub.mem hx) y hy owed)⟩⟩
  simp only [term,eq,KS.Propagation.units,Nat.zero_sub,Nat.pow_zero]

/-- Numerator after fixing the outside selection. Its denominator before
restoring that selection's common factor is 2^(cost g light). -/
def conditional (g : Graph V A) (full light rs o : List V) : Nat :=
  sumOn (choices light) fun l => sumOn (choices rs) fun z =>
    term g (cost g o + cost g light) full (o++(l++z))

private theorem cost_limits (g : Graph V A) {light rs l z : List V} (o : List V)
    (hzero : cost g rs = 0) (hl : l ∈ choices light) (hz : z ∈ choices rs) :
    cost g o + rawSum g l ≤ cost g (o++(l++z)) ∧ cost g (o++(l++z)) ≤ cost g o + cost g light := by
  have sub := cost_mono g (sublist_of_choice hl)
  have zeros := cost_mono g (sublist_of_choice hz)
  have first := append_range g o (l++z)
  have second := append_range g l z
  simp only [rawSum,List.map_append,List.sum_append] at *
  omega

/-- Exact graph version of the manuscript's conditional numerator bound (6). -/
theorem conditional_bound (g : Graph V A) (full light rs o : List V) (hzero : cost g rs = 0) :
    conditional g full light rs o ≤
      residualCount g rs * 2^(touched g light) * (light.map (fun v => 2^(g.raw v)+1)).prod := by
  let K := residualCount g rs*2^(touched g light)
  have each (l : List V) (hl : l ∈ choices light) :
      sumOn (choices rs) (fun z => term g (cost g o+cost g light) full (o++(l++z))) ≤
        2^(rawSum g light-rawSum g l)*K := by
    let independent := fun (s : List V) => ∀ i ∈ s, ∀ j ∈ s, ¬g.rules.conflict i j
    let E := 2^(rawSum g light-rawSum g l)*2^(touched g light)
    have bound := sum_le (choices rs) (f:=fun z => term g (cost g o+cost g light) full (o++(l++z)))
      (h:=fun (z : List V) => (if independent z then 1 else 0)*E) (by
        intro z hz
        have clo := (cost_limits g o hzero hl hz).1
        have rawLe : rawSum g l ≤ rawSum g light := sub_sum ((sublist_of_choice hl).map g.raw)
        have total : cost g light = rawSum g light+touched g light := rfl
        unfold term
        by_cases ok : relaxed g full (o++(l++z))
        · have iok : independent z := by
            intro i hi j hj; exact ok.1 i (by simp [hi]) j (by simp [hj])
          simp only [ok,iok,if_true,Nat.one_mul]
          unfold KS.Propagation.units E
          rw [←Nat.pow_add]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        · simp [ok])
    rw [sum_mul] at bound
    simpa [K,E,independent,residualCount,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using bound
  have bound := sum_le (choices light) each
  rw [sum_mul, subsetProduct] at bound
  exact Nat.le_trans bound (Nat.le_of_eq (Nat.mul_comm _ _))

private theorem sum_eq {X : Type} (xs : List X) {f h : X → Nat} (eq : ∀ x ∈ xs, f x = h x) :
    sumOn xs f = sumOn xs h := Nat.le_antisymm (sum_le xs (fun x hx => Nat.le_of_eq (eq x hx)))
        (sum_le xs (fun x hx => Nat.le_of_eq (eq x hx).symm))

/-- Disjoint outside assignments give the exact integer mass. The complete
grid is chosen deliberately wide so that even mutually conflicting sets can
be evaluated. Each group is only a binary shift of its conditional numerator. -/
theorem outside_split (g : Graph V A) (outside light rs : List V) (hzero : cost g rs = 0) :
    mass g (cost g outside + cost g light) (outside++(light++rs)) =
      sumOn (choices outside) (fun o => conditional g (outside++(light++rs)) light rs o *
        2^(cost g outside - cost g o)) := by
  let full := outside++(light++rs)
  change sumOn (choices (outside++(light++rs))) (term g _ full) = _
  rw [sum_choice_append]
  apply sum_eq
  intro o ho
  have outBound := cost_mono g (sublist_of_choice ho)
  rw [sum_choice_append]
  unfold conditional
  rw [←sum_mul]
  apply sum_eq
  intro l hl
  rw [←sum_mul]
  apply sum_eq
  intro z hz
  have fit := (cost_limits g o hzero hl hz).2
  unfold term
  split
  · unfold KS.Propagation.units
    rw [←Nat.pow_add]
    congr 1
    omega
  · simp

private theorem population_of_shifted_sum {X : Type} (xs : List X) (f k : X → Nat) {B : Nat}
    (bound : ∀ x ∈ xs, f x ≤ B) :
    population (sumOn xs (fun x => f x * 2^(k x))) ≤ xs.length * Nat.log2 (B+1) := by
  induction xs with
  | nil => simp [sumOn]
  | cons x xs ih =>
    have sub := ih (fun x hx => bound x (by simp [hx]))
    have one : population (f x) ≤ Nat.log2 (B+1) :=
      (Nat.le_log2 (by omega)).mpr (Nat.le_trans (KS.Propagation.ones_lower_bound _) (by have := bound x (by simp); omega))
    have add := KS.Propagation.population_add_le ((f x)*2^(k x)) (sumOn xs (fun y => f y*2^(k y)))
    rw [Nat.mul_comm (f x),KS.Propagation.population_scale] at add
    change population (f x * 2^(k x) + sumOn xs (fun y => f y*2^(k y))) ≤ (xs.length+1)*_
    rw [Nat.add_mul,Nat.one_mul]
    rw [Nat.mul_comm (f x)]
    omega

/-- Whole-graph population bound from (6) with exactly 2^outside.length
possible outside assignments. This statement includes all conflicts and
dependencies of the full graph. -/
theorem outside_population (g : Graph V A) (outside light rs : List V) (hzero : cost g rs = 0)
    {M : Nat} (hM : residualCount g rs ≤ M) :
    population (tightMass g (outside++(light++rs))) ≤ 2^outside.length *
      Nat.log2 (M * 2^(touched g light) * (light.map (fun v => 2^(g.raw v)+1)).prod + 1) := by
  let full := outside++(light++rs)
  let B := cost g outside+cost g light
  have fit : cost g full ≤ B := by
    have x := (append_range g outside (light++rs)).2
    have y := (append_range g light rs).2
    dsimp [full,B]; omega
  have lift := mass_scale g full (B-cost g full) (Nat.le_refl _)
  rw [show cost g full+(B-cost g full)=B by omega] at lift
  have unshift : population (mass g B full) = population (tightMass g full) := by
    rw [lift,Nat.mul_comm,KS.Propagation.population_scale]; rfl
  change population (tightMass g full) ≤ _
  rw [←unshift]
  change population (mass g _ (outside++(light++rs))) ≤ _
  rw [outside_split g _ _ _ hzero,←arities outside]
  apply population_of_shifted_sum
  intro o _
  exact Nat.le_trans (conditional_bound g full light rs o hzero)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hM))

/-- Every genuine violation passes the executable scalar stage's exact
enough-ones test, for any choice of light positives. -/
theorem enoughOnes_of_violation (g : Graph V A) (outside light rs : List V) (hzero : cost g rs = 0)
    {M C : Nat} (hM : residualCount g rs ≤ M)
    (viol : 2^(outside.length+light.length+rs.length) <
      population (tightMass g (outside++(light++rs))) * 2^C) :
    KS.Scalar.enoughOnes (M*2^(touched g light)*(light.map (fun v => 2^(g.raw v)+1)).prod)
      rs.length light.length C = true := by
  apply (KS.Scalar.enoughOnes_spec _ _ _ _).mpr
  simp only [KS.Scalar.pow2, Nat.shiftLeft_eq, Nat.one_mul]
  have pop := outside_population g outside light rs hzero hM
  have b := Nat.lt_of_lt_of_le viol (Nat.mul_le_mul_right (2^C) pop)
  rw [show outside.length+light.length+rs.length=outside.length+(rs.length+light.length) by omega,
      Nat.pow_add,Nat.mul_assoc] at b
  exact (Nat.mul_lt_mul_left (Nat.two_pow_pos _)).mp b
private theorem product_le (g : Graph V A) (vs : List V) (w : Nat)
    (bound : ∀ v ∈ vs, g.raw v ≤ w) :
    (vs.map (fun v => 2^g.raw v+1)).prod ≤ 2^((w+1)*vs.length) := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have x := Nat.pow_le_pow_right (n:=2) (by decide) (bound v (by simp))
    have y := Nat.two_pow_pos w
    have a : 2^(g.raw v)+1 ≤ 2^(w+1) := by rw [Nat.pow_succ]; omega
    have tail := ih (fun z hz => bound z (by simp [hz]))
    simpa only [List.map_cons,List.prod_cons,List.length_cons,Nat.mul_add,Nat.mul_one,
      Nat.pow_add,Nat.mul_comm] using Nat.mul_le_mul a tail

private theorem product_lt (g : Graph V A) (vs : List V) {w : Nat} (pos : 1 ≤ w)
    (has : 0 < vs.length) (bound : ∀ v ∈ vs, g.raw v ≤ w) :
    (vs.map (fun v => 2^g.raw v+1)).prod < 2^((w+1)*vs.length) := by
  cases vs with
  | nil => simp at has
  | cons v vs =>
    have x := Nat.pow_le_pow_right (n:=2) (by decide) (bound v (by simp))
    have y := Nat.pow_le_pow_right (n:=2) (by decide) pos
    have a : 2^(g.raw v)+1 < 2^(w+1) := by rw [Nat.pow_succ]; omega
    have tail := product_le g vs w (fun z hz => bound z (by simp [hz]))
    have one := Nat.mul_le_mul_left (2^g.raw v + 1) tail
    have two := Nat.mul_lt_mul_of_pos_right a (Nat.two_pow_pos ((w+1)*vs.length))
    simpa only [List.map_cons,List.prod_cons,List.length_cons,Nat.mul_add,Nat.mul_one,
      Nat.pow_add,Nat.mul_comm] using Nat.lt_of_le_of_lt one two

private theorem anchor_cap (g : Graph V A) (vs : List V)
    (two : ∀ v ∈ vs, number (g.touches v) g.anchors ≤ 2) : touched g vs ≤ 2*vs.length := by
  induction vs with
  | nil =>
    have z (as : List A) : number (hit g []) as = 0 := by
      induction as with
      | nil => rfl
      | cons a as ih => simp [number,hit,ih]
    simp [touched,z]
  | cons v vs ih =>
    have one : touched g [v] ≤ 2 := by
      have eq : hit g [v] = g.touches v := funext (fun a => propext (by simp [hit]))
      unfold touched
      rw [eq]
      exact two v (by simp)
    have tail := ih (fun i hi => two i (by simp [hi]))
    have all := (touched_append g [v] vs).2
    simp only [List.singleton_append,List.length_cons] at *
    omega

private def ell (M : Nat) := if M ≤ 1 then 0 else (M-1).log2+1

private theorem ell_cap (M : Nat) : M ≤ 2^(ell M) := by
  unfold ell
  split
  next h => simp; omega
  next h =>
    have b : M-1 < 2^((M-1).log2+1) :=
      (Nat.log2_lt (n:=M-1) (by omega)).mp (by omega)
    omega

/-- Graph-to-executable rank inequality (7). If the light set is the first t
vertices in raw-weight order, w can be its largest raw weight. -/
theorem rankBound_of_violation (g : Graph V A) (outside light rs : List V) (hzero : cost g rs = 0)
    {C w : Nat} (pos : 1 ≤ w) (has : 0 < light.length)
    (rawBound : ∀ v ∈ light, g.raw v ≤ w)
    (two : ∀ v ∈ light, number (g.touches v) g.anchors ≤ 2)
    (hM : residualCount g rs ≤ KS.Scalar.massFloor rs.length C)
    (viol : 2^(outside.length+light.length+rs.length) <
      population (tightMass g (outside++(light++rs))) * 2^C) :
    KS.Scalar.rankBound rs.length C light.length ≤ w := by
  let M := KS.Scalar.massFloor rs.length C
  let L := ell M
  let B := M*2^(touched g light)*(light.map (fun v => 2^g.raw v+1)).prod
  have en := (KS.Scalar.enoughOnes_spec _ _ _ _).mp (enoughOnes_of_violation g outside light rs hzero hM viol)
  change KS.Scalar.pow2 (rs.length+light.length) < (B+1).log2 <<< C at en
  simp only [KS.Scalar.pow2,Nat.shiftLeft_eq,Nat.one_mul] at en
  have first := Nat.mul_le_mul (ell_cap M) (Nat.pow_le_pow_right (n:=2) (by decide) (anchor_cap g light two))
  have prod := product_lt g light pos has rawBound
  have bb := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ first)
    (Nat.mul_lt_mul_of_pos_left prod (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)))
  change B < 2^L * 2^(2*light.length) * 2^((w+1)*light.length) at bb
  rw [←Nat.pow_add,←Nat.pow_add] at bb
  have E : L+2*light.length+(w+1)*light.length = L+(w+3)*light.length := by grind
  rw [E] at bb
  have small : (B+1).log2 ≤ L+(w+3)*light.length := by
    have lower := (Nat.le_log2 (n:=B+1) (k:=(B+1).log2) (by omega)).mp (Nat.le_refl _)
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    omega
  have lim := Nat.lt_of_lt_of_le en (Nat.mul_le_mul_right (2^C) small)
  rw [Nat.add_mul,Nat.mul_assoc] at lim
  have den := Nat.mul_pos has (Nat.two_pow_pos C)
  have div : (2^(rs.length+light.length)-L*2^C)/(light.length*2^C) < w+3 :=
    (Nat.div_lt_iff_lt_mul den).mpr (by
      have positive := Nat.mul_pos (by omega : 0 < w+3) den
      omega)
  change max 1 (((KS.Scalar.pow2 (rs.length+light.length) - (L <<< C)) / (light.length <<< C))-2) ≤ w
  simp only [KS.Scalar.pow2,Nat.shiftLeft_eq,Nat.one_mul]
  omega
end
end KS.GraphRank
