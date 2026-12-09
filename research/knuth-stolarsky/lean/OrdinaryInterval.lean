import OrdinaryMinimal
import OrdinaryPositive

/-! The weighted independence-polynomial bound for ordinary interval graphs.
The induction is on vertex count; smoothing may change the weights. -/
namespace KS.OrdinaryInterval
open KS.PrefixMass KS.Simplicial KS.DeletionLinks KS.PortGeometry KS.OrdinaryMinimal
open KS.Propagation (population)
noncomputable section
open Classical

private theorem sum_at_most_one (w : V → Nat) (vs : List V) (ones : ∀ x∈vs, w x ≤ 1) :
    (vs.map w).sum ≤ vs.length := by
  induction vs with
  | nil => simp
  | cons x xs ih =>
    have h := ih (fun v hv => ones v (List.mem_cons_of_mem _ hv))
    have k := ones x (by simp)
    simp; omega

private theorem holds (p : V → P × Interval) [Fintype V] [DecidableEq V] (r : Rules V)
    (w : V → Nat) (vs : List V) (nd : vs.Nodup) (free : NoReq r vs)
    (rep : ∀ x ∈ vs, ∀ y ∈ vs, x ≠ y → (r.conflict x y ↔ locatedMeet (p x) (p y))) :
    Holds vs.length (cost (ordinary r w) vs) (tightMass (ordinary r w) vs) := by
  induction k : vs.length using Nat.strong_induction_on generalizing vs w with
  | h k ih =>
    rw [←k]
    by_cases empty : vs=[]
    · subst vs
      intro c lo _
      have mass1 : tightMass (ordinary r w) [] = 1 := by
        simp [tightMass,mass,choices,term,relaxed,ordinary,cost,number,KS.Propagation.units]
      rw [mass1] at lo ⊢
      have base : cost (ordinary r w) [] = 0 := rfl
      rw [base,Nat.zero_add] at lo
      have pop : population 1 = 1 := by rw [KS.Propagation.population_step 1]; simp
      simpa [pop] using lo
    have smaller (ys : List V) (w' : V → Nat) (nodup : ys.Nodup)
        (incl : ∀ x∈ys, x∈vs) (lt : ys.length<vs.length) :
        Holds ys.length (cost (ordinary r w') ys) (tightMass (ordinary r w') ys) := by
      exact ih ys.length (by omega) w' ys nodup (free.restrict incl)
        (fun x hx y hy => rep x (incl x hx) y (incl y hy)) rfl
    by_cases pos : ∃ v ∈ vs, w v ≠ 0
    · intro c lo hi
      by_contra! bad
      have proper := proper_subfamily r w vs nd free (fun ys => smaller ys w) bad
      have bound := KS.OrdinaryPositive.population_bound p r w vs nd free rep pos c proper
        (by simpa only [Nat.add_comm c] using lo)
        (by simpa only [Nat.add_comm (c+1)] using hi)
      omega
    · have zeros : ∀ v∈vs, w v=0 := by simpa using pos
      let B := vs.length+1
      have fit : cost (ordinary r w) vs < B := by
        have h₁ := sum_at_most_one w vs (fun x hx => (zeros x hx).le.trans (by decide))
        simpa only [ordinary,cost,number,Nat.add_zero,B,Nat.lt_succ_iff] using h₁
      apply (grid_iff (ordinary r w) vs fit.le).mpr
      intro c lo hi
      by_contra! bad
      obtain ⟨z,_,tail,c',pm,_,lo',hi',bad'⟩ := all_zero_violation_descends p r w vs
        empty nd zeros free rep fit lo (by simpa only [←Nat.add_assoc,Nat.pow_succ] using hi) bad
      have incl (x) (hx : x ∈ tail) := pm.mem_iff.mpr (List.mem_cons_of_mem z hx)
      have sz := pm.length_eq
      simp only [List.length_cons] at sz
      have h₁ := smaller tail (raised r z w) (List.nodup_cons.mp (pm.nodup_iff.mp nd)).2 incl (by omega)
      have f₁ : cost (ordinary r (raised r z w)) tail ≤ B := by
        have bound := sum_at_most_one (raised r z w) tail (by
          intro x hx; rw [raised,zeros x (incl x hx)]; split <;> decide)
        change (tail.map (raised r z w)).sum + 0 ≤ vs.length+1
        omega
      have result := grid_good _ _ f₁ h₁ c' lo' (by simpa [Nat.pow_add,Nat.mul_assoc] using hi')
      omega

/-- Every finite ordinary interval graph with nonnegative integral vertex
weights satisfies the binary-population inequality in its attained binade. -/
theorem population_bound (p : V → P × Interval) [Fintype V] [DecidableEq V] (r : Rules V)
    (w : V → Nat) (vs : List V) (nd : vs.Nodup) (free : NoReq r vs)
    (rep : ∀ x ∈ vs, ∀ y ∈ vs, x ≠ y → (r.conflict x y ↔ locatedMeet (p x) (p y)))
    (C : Nat) (lower : 2^(C+cost (ordinary r w) vs) ≤ tightMass (ordinary r w) vs)
    (upper : tightMass (ordinary r w) vs < 2^((C+1)+cost (ordinary r w) vs)) :
    population (tightMass (ordinary r w) vs)*2^C ≤ 2^vs.length := by
  exact holds p r w vs nd free rep C (by simpa only [Nat.add_comm C] using lower)
    (by simpa only [Nat.add_comm (C+1)] using upper)

end
end KS.OrdinaryInterval
