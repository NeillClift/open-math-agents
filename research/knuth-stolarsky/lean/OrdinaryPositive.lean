import OrdinarySplit
import OrdinaryCoverage
import LayoutMarginal

/-! The positive case for an ordinary interval graph. Starting with the
given unpartitioned graph, optimize the zero partition, integrate the
independent anchors, transfer every proper-subfamily bound, and apply the
finite layout theorem to the actual remaining graph. -/
namespace KS.OrdinaryPositive
open KS.PrefixMass KS.DeletionLinks KS.PortGeometry KS.Simplicial KS.LayoutMarginal KS.GradeCounts
noncomputable section
open Classical

private theorem number_congr (xs : List X) (p q : X→Prop)
    (h : ∀ x∈xs, p x ↔ q x) : number p xs = number q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [number,h x (by simp),ih (fun y hy => h y (by simp [hy]))]

theorem population_bound {V P : Type} [Fintype V] [DecidableEq V]
    (p : V → P × Interval) (r : Rules V) (w : V → Nat) (vs : List V) (nd : vs.Nodup)
    (free : ∀ x∈vs, ∀ y∈vs, ¬r.requires x y)
    (rep : ∀ x∈vs, ∀ y∈vs, x≠y → (r.conflict x y ↔ locatedMeet (p x) (p y)))
    (has : ∃ x∈vs, w x≠0) (C : Nat)
    (proper : ∀ missing chosen : List V, (missing++chosen).Perm vs → missing≠[] →
      tightMass (ordinary r w) chosen < 2^(C+cost (ordinary r w) chosen))
    (enters : 2^(C+cost (ordinary r w) vs) ≤ tightMass (ordinary r w) vs)
    (upper : tightMass (ordinary r w) vs < 2^((C+1)+cost (ordinary r w) vs)) :
    Propagation.population (tightMass (ordinary r w) vs)*2^C ≤ 2^vs.length := by
  apply Nat.le_of_not_gt
  intro viol
  obtain ⟨u,rs,az,parts⟩ := OrdinarySplit.exists_parts r w vs nd
  let t := fun x y => locatedMeet (p x) (p y)
  let g := integrated r w az t
  have whole := parts.cover
  have unique := whole.nodup_iff.mpr nd
  obtain ⟨nde,nda,disj⟩ := List.nodup_append.mp unique
  have member {x} (hx : x∈u++rs) : x∈vs := whole.mem_iff.mp (List.mem_append_left _ hx)
  have anchor {a} (ha : a∈az) : a∈vs := whole.mem_iff.mp (List.mem_append_right _ ha)
  have inc (x) (hx : x∈u++rs) (a) (ha : a∈az) : t x a ↔ r.conflict x a :=
    (rep x (member hx) a (anchor ha) (disj x hx a ha)).symm
  have free' (x) (hx : x∈(u++rs)++az) (y) (hy : y∈(u++rs)++az) : ¬r.requires x y :=
    free x (whole.mem_iff.mp hx) y (whole.mem_iff.mp hy)
  have costs := cost_perm (ordinary r w) whole
  have masses := tightMass_perm (ordinary r w) whole
  have sizes := whole.length_eq
  simp only [List.length_append] at sizes
  obtain ⟨c,scale,lo,hi,bad⟩ := LayoutMarginal.violation_descends r w az (u++rs) t
    parts.anchor_zero parts.independent inc free' C
    (by simpa only [←costs,←masses,Nat.add_comm] using enters)
    (by simpa only [←costs,←masses,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using upper)
    (by simpa only [List.length_append,sizes,←masses] using viol)
  have ur (x) (hx : x∈u) : x∈u++rs := List.mem_append_left _ hx
  have rr (x) (hx : x∈rs) : x∈u++rs := List.mem_append_right _ hx
  have nonempty : u≠[] := by
    obtain ⟨x,hx,wx⟩ := has
    exact List.ne_nil_of_mem (parts.positive x hx wx)
  have zero : cost g rs=0 := by
    have no (as : List V) (sub : ∀ a∈as, a∈az) : number (hit g rs) as=0 := by
      induction as with
      | nil => rfl
      | cons a as ih =>
        have n : ¬hit g rs a := fun ⟨x,hx,edge⟩ =>
          parts.separate x hx a (sub a (by simp)) ((inc x (rr x hx) a (sub a (by simp))).mp edge)
        simp [number,n,ih (fun y hy => sub y (by simp [hy]))]
    change (rs.map w).sum + number (hit g rs) az = 0
    rw [no az (fun _ h => h),Nat.add_zero]
    apply List.sum_eq_zero_iff_forall_eq_nat.mpr
    intro n hn
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
    exact parts.residual_zero x hx
  have minimal (missing chosen : List V) (order : (missing++chosen).Perm u) (ne : missing≠[]) :
      tightMass g (chosen++rs) < 2^(c+cost g (chosen++rs)) := by
    have sub (x) (hx : x∈chosen++rs) : x∈u++rs := by
      rcases List.mem_append.mp hx with h|h
      · exact ur x (order.mem_iff.mp (List.mem_append_right _ h))
      · exact rr x h
    have z : (missing++((chosen++rs)++az)).Perm vs :=
      (by simpa only [List.append_assoc] using ((order.append_right rs).append_right az).trans whole)
    have raw := proper missing _ z ne
    have cutFree (x) (hx : x∈(chosen++rs)++az) : x∈vs := z.mem_iff.mp (List.mem_append_right _ hx)
    have eq := binade_enters_iff r w az (chosen++rs) t parts.anchor_zero parts.independent
      (fun x hx => inc x (sub x hx)) (fun x hx y hy => free x (cutFree x hx) y (cutFree y hy)) c
    apply Nat.lt_of_not_ge; intro enters'
    have crossed := eq.mpr (by simpa only [Nat.add_comm] using enters')
    rw [scale] at raw
    simp only [Nat.add_assoc,Nat.add_comm] at raw crossed
    omega
  have settled := OrdinaryCoverage.population_bound g p p u rs nde nonempty zero parts.ne_one
    parts.packing (fun v hv h => by
      have deg := parts.three v hv h
      change 3≤number (t v) az
      rw [number_congr az _ _ (inc v (ur v hv))]
      exact deg)
    (fun x hx y hy => free x (member hx) y (member hy))
    (nda.imp_of_mem (fun ha hb ne h => parts.independent _ ha _ hb ((rep _ (anchor ha) _ (anchor hb) ne).mpr h)))
    (fun _ _ => Iff.rfl) (fun i h j k ne => (rep i (member (ur i h)) j (member (ur j k)) ne).mpr)
    c minimal (by simpa only [Nat.add_comm] using lo)
    (by simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hi)
  exact (Nat.not_lt_of_ge settled) (by simpa using bad)

end
end KS.OrdinaryPositive
