import MarkedClass
import MarkedPositive

/-! The marked interval graph theorem, with induction on the number of
labels displayed. Unary forks and free children can occur in the subproblems.
All restrictions inherit their ordinary interval representation. -/
namespace KS.MarkedInterval
open KS.PrefixMass KS.Simplicial KS.DeletionLinks KS.OrdinaryMinimal KS.MarkedClass
open KS.PortGeometry KS.Propagation
noncomputable section
open Classical

/-- Reduce a marked interval population bound to its positive, proper-prefix
case. When no active prerequisite survives, apply the ordinary theorem even
if an isolated former child or root is still listed. -/
theorem of_positive [Fintype V] [DecidableEq V] (p : V → P × Interval) (r : Rules V)
    (w : V → Nat) (vertices : List V) (nd : vertices.Nodup) (geo : Geometry r w vertices)
    (rep : ∀ x∈vertices, ∀ y∈vertices, x≠y → (r.conflict x y ↔ locatedMeet (p x) (p y)))
    (positive : ∀ ys : List V, ys⊆vertices → ys.Nodup → Geometry r w ys →
      (∀ x∈ys, ∀ y∈ys, x≠y → (r.conflict x y ↔ locatedMeet (p x) (p y))) →
      (∃ x∈ys, w x≠0) → ∀ C,
      (∀ missing chosen : List V, (missing++chosen).Perm ys → missing≠[] →
        tightMass (ordinary r w) chosen < 2^(C+cost (ordinary r w) chosen)) →
      2^(C+cost (ordinary r w) ys) ≤ tightMass (ordinary r w) ys →
      tightMass (ordinary r w) ys < 2^((C+1)+cost (ordinary r w) ys) →
      population (tightMass (ordinary r w) ys)*2^C ≤ 2^ys.length) :
    Holds vertices.length (cost (ordinary r w) vertices) (tightMass (ordinary r w) vertices) := by
  suffices all : ∀ n (ys : List V), n=ys.length → ys⊆vertices → ys.Nodup →
      Holds ys.length (cost (ordinary r w) ys) (tightMass (ordinary r w) ys) by
    exact all _ _ rfl (fun _ h => h) nd
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ys size inc nodup C lo hi
    let g := geo.restrict inc
    have geom (x) (hx : x∈ys) (y) (hy : y∈ys) := rep x (inc hx) y (inc hy)
    have lower : 2^(C+cost (ordinary r w) ys) ≤ tightMass (ordinary r w) ys := by
      simpa only [Nat.add_comm C] using lo
    have upper : tightMass (ordinary r w) ys < 2^((C+1)+cost (ordinary r w) ys) := by
      simpa only [Nat.add_comm (C+1)] using hi
    by_cases active : ∃ x∈ys, ∃ z∈ys, r.requires x z
    · obtain ⟨x,hx,z,hz,req⟩ := active
      have h := (g.weights x hx z hz req).1
      by_contra! bad
      have proper := KS.MarkedMinimal.proper_tight r w ys nodup g.roots (fun zs un sub lt =>
        ih zs.length (by omega) zs rfl (fun _ hx => inc (sub hx)) un) bad
      exact (Nat.not_lt_of_ge (positive ys inc nodup g geom ⟨x,hx,by omega⟩ C proper lower upper)) bad
    · exact KS.OrdinaryInterval.population_bound p r w ys nodup
        (fun x hx z hz req => active ⟨x,hx,z,hz,req⟩) geom C lower upper

/-- Every weighted interval conflict graph in the hereditary marked class
satisfies the population bound in its attained binade.
The statement places no bound on the number of marked roots. -/
theorem population_bound [Fintype V] [DecidableEq V] (p : V → P × Interval) (r : Rules V)
    (w : V → Nat) (vs : List V) (nd : vs.Nodup) (geo : Geometry r w vs)
    (rep : ∀ x∈vs, ∀ y∈vs, x≠y → (r.conflict x y ↔ locatedMeet (p x) (p y)))
    (C : Nat) (lower : 2^(C+cost (ordinary r w) vs) ≤ tightMass (ordinary r w) vs)
    (upper : tightMass (ordinary r w) vs < 2^((C+1)+cost (ordinary r w) vs)) :
    population (tightMass (ordinary r w) vs)*2^C ≤ 2^vs.length := by
  have all := of_positive p r w vs nd geo rep (fun ys _ nd' geo' rep' pos c =>
    KS.MarkedPositive.population_bound p r w ys nd' geo' rep' pos c)
  exact all C (by simpa only [Nat.add_comm C] using lower)
    (by simpa only [Nat.add_comm (C+1)] using upper)

end
end KS.MarkedInterval
