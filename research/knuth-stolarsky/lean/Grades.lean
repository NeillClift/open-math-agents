import Absorption
import GraphRank

/-! # Charging shared anchors without ordering the chosen intervals

Charge an anchor to a selected interval whenever the anchor's left endpoint
belongs to that interval. A selected interval misses at most one incidence,
and an anchor is charged at most once. Endpoints are closed, and each site
carries its component label, so collisions of numerical coordinates across
different components have no effect.
-/
namespace KS.Grades
open KS.PrefixMass
open KS.PortGeometry (Interval meet locatedMeet)
noncomputable section
open Classical
variable {V A P : Type}

private def bit (p : Prop) : Nat := if p then 1 else 0
private def sumOn {X : Type} (xs : List X) (f : X → Nat) := (xs.map f).sum

private theorem count_eq {X : Type} (f : X → Prop) (xs : List X) :
    number f xs = sumOn xs (fun x => bit (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumOn,bit,number] at *; omega

private theorem plusOn {X : Type} (xs : List X) (f h : X → Nat) :
    sumOn xs (fun x => f x + h x) = sumOn xs f + sumOn xs h := by
  induction xs with
  | nil => simp [sumOn]
  | cons a xs ih => simp only [sumOn,List.map_cons,List.sum_cons] at *; omega

private theorem leOn {X : Type} (xs : List X) {f h : X → Nat} (bound : ∀ x ∈ xs, f x ≤ h x) :
    sumOn xs f ≤ sumOn xs h := by
  induction xs with
  | nil => simp [sumOn]
  | cons a xs ih => exact Nat.add_le_add (bound _ (by simp)) (ih (fun x hx => bound x (by simp [hx])))

private theorem sum_zero {X : Type} (xs : List X) : sumOn xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all [sumOn]

private theorem transposeSum (xs : List V) (ys : List A) (f : V → A → Nat) :
    sumOn xs (fun v => sumOn ys (f v)) = sumOn ys (fun a => sumOn xs (fun v => f v a)) := by
  induction xs with
  | nil => simpa only [sumOn,List.map_nil,List.sum_nil] using (sum_zero ys).symm
  | cons x xs ih =>
    change sumOn ys (f x) + sumOn xs (fun v => sumOn ys (f v)) =
      sumOn ys (fun a => f x a + sumOn xs (fun v => f v a))
    rw [plusOn,ih]

/-- The left endpoint of a lies in b, on their common component. -/
def leftInside (a b : P × Interval) : Prop :=
  a.1=b.1 ∧ b.2.lo ≤ a.2.lo ∧ a.2.lo ≤ b.2.hi

private theorem inside_meets {a b : P × Interval} (h : leftInside a b) : locatedMeet b a :=
  ⟨h.1.symm, by have := a.2.ordered; unfold meet; obtain ⟨_,_,_⟩ := h; omega⟩

private theorem endpoint_or {a b : P × Interval} (m : locatedMeet a b) :
    leftInside a b ∨ leftInside b a := by
  obtain ⟨lab,c,d⟩ := m
  unfold leftInside
  by_cases h : b.2.lo ≤ a.2.lo
  · exact .inl ⟨lab,h,c⟩
  · exact .inr ⟨lab.symm,by omega,d⟩

private theorem disjoint_at_site (p : V → P × Interval) (vs : List V) (x : P × Interval)
    (pair : vs.Pairwise (fun i j => ¬locatedMeet (p i) (p j))) :
    number (fun v => leftInside x (p v)) vs ≤ 1 := by
  induction vs with
  | nil => simp [number]
  | cons v vs ih =>
    obtain ⟨separate,ind⟩ := List.pairwise_cons.mp pair
    by_cases h : leftInside x (p v)
    · have none : ∀ j ∈ vs, ¬leftInside x (p j) := by
        intro j hj h'
        apply separate j hj
        exact ⟨h.1.symm.trans h'.1,by unfold meet; obtain ⟨_,_,_⟩ := h; obtain ⟨_,_,_⟩ := h'; omega⟩
      have zero : number (fun j => leftInside x (p j)) vs ≤ 0 := by
        rw [count_eq,←sum_zero vs]
        apply leOn
        intro j hj
        simp [bit,none j hj]
      simp [number,h]; omega
    · simpa [h,number] using ih ind

private theorem single_bound (v : P × Interval) (z : A → P × Interval) (as : List A)
    (pair : as.Pairwise (fun a b => ¬locatedMeet (z a) (z b))) :
    number (fun a => locatedMeet v (z a)) as - 1 ≤ number (fun a => leftInside (z a) v) as := by
  have overlap := disjoint_at_site z as v pair
  have cap : number (fun a => locatedMeet v (z a)) as ≤
      number (fun a => leftInside (z a) v) as + number (fun a => leftInside v (z a)) as := by
    simp only [count_eq]
    rw [←plusOn]
    apply leOn
    intro a _
    by_cases h : locatedMeet v (z a)
    · rcases endpoint_or h with q | q <;> simp [bit,q,h]
    · simp [bit,h]
  omega

/-- Each disjoint selected interval is paid all but at most one of its
incidences. There is no order assumption on either input list. -/
theorem charge_touched (p : V → P × Interval) (z : A → P × Interval)
    (vs : List V) (as : List A)
    (ind : vs.Pairwise (fun i j => ¬locatedMeet (p i) (p j)))
    (anchors : as.Pairwise (fun a b => ¬locatedMeet (z a) (z b))) :
    ((vs.map fun v => number (fun a => locatedMeet (p v) (z a)) as - 1).sum) ≤
      number (fun a => ∃ v ∈ vs, locatedMeet (p v) (z a)) as := by
  have left := leOn vs (f:=fun v => number (fun a => locatedMeet (p v) (z a)) as - 1) (h:=fun v => number (fun a => leftInside (z a) (p v)) as) (fun v _ => single_bound (p v) z as anchors)
  simp only [count_eq] at left ⊢
  change sumOn vs _ ≤ _
  rw [transposeSum] at left
  apply Nat.le_trans left
  apply leOn
  intro a _
  have b := disjoint_at_site p vs (z a) ind
  rw [count_eq] at b
  by_cases hit : ∃ v ∈ vs, locatedMeet (p v) (z a)
  · simpa [bit,hit] using b
  · have none : ∀ v ∈ vs, ¬leftInside (z a) (p v) :=
      fun v h i => hit ⟨v,h,inside_meets i⟩
    simp only [bit,hit,if_false]
    rw [←sum_zero vs]
    apply leOn
    intro v hv
    simp [none v hv,sum_zero]

def grade (g : Graph V A) (v : V) := g.raw v + (number (g.touches v) g.anchors-1)

/-- Actual cost from PrefixMass controls the sum of the interval grades.
The graph can have arbitrary additional conflict and prerequisite edges. -/
theorem grade_cost (g : Graph V A) (p : V → P × Interval) (z : A → P × Interval)
    (as : g.anchors.Pairwise (fun a b => ¬locatedMeet (z a) (z b)))
    (rep : ∀ v a, g.touches v a ↔ locatedMeet (p v) (z a)) (s : List V)
    (ind : s.Pairwise (fun i j => ¬locatedMeet (p i) (p j))) :
    (s.map (grade g)).sum ≤ cost g s := by
  have touches : ∀ v, g.touches v = fun a => locatedMeet (p v) (z a) :=
    fun v => funext fun a => propext (rep v a)
  have touched : hit g s = (fun a => ∃ v ∈ s, locatedMeet (p v) (z a)) := by
    funext a; apply propext; simp [hit,rep]
  have ch := charge_touched p z s g.anchors ind as
  unfold cost grade
  change sumOn s (fun v => g.raw v + (number (g.touches v) g.anchors - 1)) ≤ _
  rw [plusOn,touched]; simp only [touches]
  exact Nat.add_le_add_left ch _

private theorem out_empty (g : Graph V A) :
    KS.GraphRank.touched g [] = 0 := by
  unfold KS.GraphRank.touched
  induction g.anchors with
  | nil => simp [number]
  | cons a as ih => simp [number,hit,ih]

private theorem empty_cost (g : Graph V A) : cost g [] = 0 := by
  simpa [cost,KS.GraphRank.touched] using out_empty g

private theorem residual_cost (g : Graph V A) (u rs : List V) (hz : cost g rs=0) :
    cost g (u++rs)=cost g u := by
  have sub (as : List A) : number (hit g (u++rs)) as ≤ number (hit g u) as+number (hit g rs) as := by
    induction as with
    | nil => simp [number]
    | cons a as ih =>
      have m : hit g (u++rs) a ↔ hit g u a ∨ hit g rs a := by simp [hit]; grind
      simp only [number,m]
      by_cases x : hit g u a <;> by_cases y : hit g rs a <;> simp [x,y] <;> omega
  have le := sub g.anchors
  have ge := cost_mono g (List.sublist_append_left u rs)
  simp only [cost,List.map_append,List.sum_append] at *
  omega

private theorem sumTimes {X : Type} (xs : List X) (f : X → Nat) (K : Nat) :
    sumOn xs (fun x => f x*K) = sumOn xs f*K := by
  induction xs with
  | nil => simp [sumOn]
  | cons a xs ih => simpa only [sumOn,List.map_cons,List.sum_cons,Nat.add_mul] using congrArg (f a*K + ·) ih

private theorem sub_sum {a b : List Nat} (h : a.Sublist b) : a.sum ≤ b.sum := by
  induction h with
  | slnil => simp
  | cons _ _ ih => simp; omega
  | cons_cons _ _ ih => simp; omega

private theorem weightedProduct (f : V → Nat) (vs : List V) :
    sumOn (choices vs) (fun s => 2^((vs.map f).sum-(s.map f).sum)) =
        (vs.map (fun i => 2^(f i)+1)).prod := by
  induction vs with
  | nil => simp [sumOn,choices]
  | cons v vs ih =>
    have point {s : List V} (h : s ∈ choices vs) : (s.map f).sum ≤ (vs.map f).sum := by
      have sub := (sublist_of_choice h).map f
      exact sub_sum sub
    have scale : sumOn (choices vs) (fun s => 2^(f v+(vs.map f).sum-(s.map f).sum)) =
        sumOn (choices vs) (fun s => 2^((vs.map f).sum-(s.map f).sum))*2^(f v) := by
      rw [←sumTimes]
      apply Nat.le_antisymm <;> apply leOn <;> intro s hs
      all_goals
        have := point hs
        rw [show f v+(vs.map f).sum-(s.map f).sum = ((vs.map f).sum-(s.map f).sum)+f v by omega,Nat.pow_add]
        exact Nat.le_refl _
    simp only [choices,sumOn,List.map_append,List.sum_append,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,
      Nat.add_sub_add_left,List.prod_cons] at scale ih ⊢
    rw [scale,ih]; simp [Nat.add_mul,Nat.mul_comm]

/-- Equation (2), with all denominators cleared. The binade condition refers
to the numerator of the actual graph on all positives and all residual zeros.
The interval realization is required only on U and the independent anchors.
Extra conflicts and activation prerequisites may delete further selections. -/
theorem product_bound (g : Graph V A) (p : V → P × Interval) (z : A → P × Interval)
    (u rs : List V) (nd : u.Nodup) (hz : cost g rs=0)
    (as : g.anchors.Pairwise (fun a b => ¬locatedMeet (z a) (z b)))
    (rep : ∀ v a, g.touches v a ↔ locatedMeet (p v) (z a))
    (conflict : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → locatedMeet (p i) (p j) → g.rules.conflict i j)
    {C H : Nat} (cap : KS.GraphRank.residualCount g rs ≤ H)
    (binade : 2^(C+cost g (u++rs)) ≤ tightMass g (u++rs)) :
    2^C * 2^((u.map (grade g)).sum) ≤ H * (u.map (fun v => 2^(grade g v)+1)).prod := by
  let B := cost g u
  let W := (u.map (grade g)).sum
  let mult := KS.GraphRank.conditional g (u++rs) [] rs
  have splitting := KS.GraphRank.outside_split g u [] rs hz
  simp only [List.nil_append,empty_cost,Nat.add_zero] at splitting
  change mass g B (u++rs) = sumOn (choices u) (fun s => mult s * 2^(B-cost g s)) at splitting
  have cmp {s : List V} (hs : s ∈ choices u) :
      (mult s * 2^(B-cost g s))*2^W ≤ 2^(W-(s.map (grade g)).sum)*(H*2^B) := by
    have sm := KS.GraphRank.conditional_bound g (u++rs) [] rs s hz
    simp only [out_empty,Nat.pow_zero,Nat.mul_one,List.map_nil,List.prod_nil] at sm
    have small : mult s ≤ H := Nat.le_trans sm cap
    have sub := sublist_of_choice hs
    have fit : cost g s ≤ B := cost_mono g sub
    by_cases live : mult s = 0
    · simp [live]
    have ok : s.Pairwise (fun i j => ¬locatedMeet (p i) (p j)) := by
      apply List.Pairwise.imp_of_mem (R:=fun x y : V => x≠y) _ (sub.nodup nd)
      intro i j hi hj ne inter
      have bans := conflict i (sub.mem hi) j (sub.mem hj) ne inter
      have dead (zz : List V) : term g (cost g s+cost g []) (u++rs) (s++zz)=0 := by
        unfold term
        have bad : ¬relaxed g (u++rs) (s++zz) :=
          fun h => h.1 i (by simp [hi]) j (by simp [hj]) bans
        simp [bad]
      apply live
      change sumOn (choices ([] : List V)) (fun l => sumOn (choices rs) (fun zz =>
        term g (cost g s + cost g []) (u++rs) (s++(l++zz)))) = 0
      change sumOn (choices rs) _ + 0 = 0
      simpa [sumOn,dead] using sum_zero (choices rs)
    have gbound := grade_cost g p z as rep s ok
    have exp : B-cost g s + W ≤ W-(s.map (grade g)).sum + B := by omega
    have shift := Nat.pow_le_pow_right (n:=2) (by decide) exp
    rw [Nat.pow_add,Nat.pow_add] at shift
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul small shift
  have total := leOn (choices u) (fun s hs => cmp hs)
  rw [sumTimes,sumTimes,weightedProduct,←splitting] at total
  unfold tightMass at binade
  rw [residual_cost g u rs hz] at binade
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos B)
  have lower := Nat.le_trans (Nat.mul_le_mul_right (2^W) binade) total
  simpa only [Nat.pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using lower
end
end KS.Grades
