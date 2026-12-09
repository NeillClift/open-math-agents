import Coverage
import MarkedOwnership

/-! The marked graph before absorption satisfies its population
inequality provided its proper positive subfamilies are below the full binade. -/
namespace KS.MarkedCoverage
open KS.PrefixMass KS.PortGeometry KS.AbsorbedMass KS.GraphRank KS.GradeCounts
open KS.Propagation (population)
noncomputable section
open Classical

theorem population_bound (g : Graph V A) (p : V → P × Interval) (z : A → P × Interval)
    (u rs : List V) (nd : (u++rs).Nodup) (has : u ≠ []) (hz : cost g rs=0)
    (ne : rs.length ≠ 1) (pack : residualCount g rs ≤ KS.ZeroPacking.H rs.length)
    (zero : ∀ v ∈ u, g.raw v=0 → 3 ≤ degree g v)
    (forks : KS.MarkedOwnership.Forks g u rs)
    (quiet : KS.MarkedLayoutStep.SilentResidual g u rs)
    (as : g.anchors.Pairwise (fun a b => ¬locatedMeet (z a) (z b)))
    (rep : ∀ v a, g.touches v a ↔ locatedMeet (p v) (z a))
    (conflict : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → locatedMeet (p i) (p j) → g.rules.conflict i j)
    (C : Nat)
    (proper : ∀ missing chosen : List V, (missing++chosen).Perm u → missing ≠ [] →
      tightMass g (chosen++rs) < 2^(C+cost g (chosen++rs)))
    (enters : 2^(C+cost g (u++rs)) ≤ tightMass g (u++rs))
    (upper : tightMass g (u++rs) < 2^((C+1)+cost g (u++rs))) :
    population (tightMass g (u++rs))*2^C ≤ 2^(u.length+rs.length) := by
  by_contra! viol
  let move := containedIn g p z u
  let g' := absorb g move
  obtain ⟨light,heavy,order,sorted,_,high,listed⟩ :=
    KS.Coverage.interval_graph_trace g p z u rs nd has hz ne pack zero
      (fun x hx y hy => (quiet x hx y (List.mem_append_right _ hy)).1)
      as rep conflict C proper enters upper viol
  have valid := valid_arena g p z u rs hz (fun v _ a _ => rep v a) conflict
  have complete := order.append_right rs
  have postCut (missing chosen : List V) (eq : (missing++chosen).Perm (light++heavy)) (hm : missing ≠ []) :
      tightMass g' (chosen++rs) < 2^(C+cost g' (chosen++rs)) := by
    have q : (missing++(chosen++rs)).Perm (u++rs) := by
      simpa only [List.append_assoc] using (eq.trans order).append_right rs
    have sub := List.sublist_append_right missing (chosen++rs)
    have within : ∀ v ∈ chosen++rs, v ∈ u++rs := fun v hv => q.mem_iff.mp (sub.mem hv)
    have ok : Valid g move (chosen++rs) :=
      ⟨fun v hv => valid.touched v (within v hv),fun v hv w hw => valid.exclusive v (within v hv) w (within w hw)⟩
    exact (proper_iff g move _ ok ((q.nodup_iff.mpr nd).sublist sub) C).mp (proper _ _ (eq.trans order) hm)
  have lite : ∀ v ∈ light++rs, v ∈ u++rs := by
    intro v hv; rcases List.mem_append.mp hv with hv|hv
    · exact List.mem_append_left _ (order.mem_iff.mp (List.mem_append_left _ hv))
    · exact List.mem_append_right _ hv
  have structure' := forks.absorb move (light++heavy) rs (fun _ h => order.mem_iff.mp h) (fun _ h => h)
  apply KS.MarkedOwnership.exclude g' light heavy rs C structure' (fun x hx y hy => quiet x hx y (lite y hy)) listed
  · exact residual_zero g p z u rs (fun v hr hu => (List.nodup_append.mp nd).2.2 _ hu _ hr rfl) hz
  · change residualCount g rs ≤ KS.Scalar.packing rs.length
    simpa [KS.Scalar.packing,KS.ZeroPacking.H] using pack
  · exact complete.nodup_iff.mpr nd
  · intro v hv
    have mem := order.mem_iff.mp hv
    exact positive_after g p z u mem as (fun a _ => rep v a) (zero v mem)
  · exact sorted
  · exact high
  · exact fun v hv => at_most_two g p z u (order.mem_iff.mp hv) as (fun a _ => rep v a)
  · exact postCut
  · rw [cost_perm g' complete,tightMass_perm g' complete]
    exact (crosses_iff g move _ valid nd C).mp enters
  · rw [cost_perm g' complete,tightMass_perm g' complete]
    exact (proper_iff g move _ valid nd (C+1)).mp upper
  · rw [order.length_eq,tightMass_perm g' complete,←population_eq g move _ valid nd]
    exact viol

end
end KS.MarkedCoverage
