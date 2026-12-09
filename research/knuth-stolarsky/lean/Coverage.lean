import TraceAdmission
import ProperCuts
import AbsorbedMass

/-! Admission of the original weighted interval graph to the verified table.
All binade and minimality assumptions below concern its pre-absorption masses. -/
namespace KS.Coverage
open KS.PrefixMass KS.PortGeometry KS.AbsorbedMass KS.GraphRank KS.GradeCounts
open KS.Propagation (population)

/-- Start before absorption and before choosing an order. Every graph in
this class gives one of the 27 traces, with its actual vertex weights and
numbers of newly touched anchors. Heavy vertices have no length bound. -/
theorem interval_graph_trace (g : Graph V A) (p : V → P × Interval) (z : A → P × Interval)
    (u rs : List V) (nd : (u++rs).Nodup) (has : u ≠ []) (hz : cost g rs=0)
    (ne : rs.length ≠ 1) (pack : residualCount g rs ≤ KS.ZeroPacking.H rs.length)
    (zero : ∀ v ∈ u, g.raw v=0 → 3 ≤ degree g v)
    (free : ∀ x ∈ rs, ∀ y ∈ rs, ¬g.rules.requires x y)
    (as : g.anchors.Pairwise (fun a b => ¬locatedMeet (z a) (z b)))
    (rep : ∀ v a, g.touches v a ↔ locatedMeet (p v) (z a))
    (conflict : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → locatedMeet (p i) (p j) → g.rules.conflict i j)
    (C : Nat)
    (proper : ∀ missing chosen : List V, (missing++chosen).Perm u → missing ≠ [] →
      tightMass g (chosen++rs) < 2^(C+cost g (chosen++rs)))
    (enters : 2^(C+cost g (u++rs)) ≤ tightMass g (u++rs))
    (upper : tightMass g (u++rs) < 2^((C+1)+cost g (u++rs)))
    (viol : 2^(u.length+rs.length) < population (tightMass g (u++rs))*2^C) :
    let g' := absorb g (containedIn g p z u)
    ∃ light heavy : List V, (light++heavy).Perm u ∧
      ((light++heavy).map g'.raw).Pairwise (· ≤ ·) ∧
      (∀ v ∈ light, g'.raw v < 8) ∧ (∀ v ∈ heavy, 8 ≤ g'.raw v) ∧
      (⟨rs.length,C,KS.AnchorAdmission.placements g' rs light⟩ : KS.Marked.Trace) ∈ KS.Marked.traces := by
  let move := containedIn g p z u
  let g' := absorb g move
  have valid := valid_arena g p z u rs hz (fun v _ a _ => rep v a) conflict
  have bin := KS.Admission.graph_in_bins g p z u rs (List.nodup_append.mp nd).1 hz ne as rep conflict pack zero enters viol
  obtain ⟨light,heavy,order,sort0,small,high⟩ := KS.TraceAdmission.sorted_light_heavy g' u
  have sorted : ((light++heavy).map g'.raw).Pairwise (· ≤ ·) := List.pairwise_map.mpr sort0
  refine ⟨light,heavy,order,sorted,small,high,?_⟩
  have complete := order.append_right rs
  have perm : (heavy++light.reverse).Perm (light++heavy) :=
    (List.Perm.append_left heavy (List.reverse_perm light)).trans List.perm_append_comm
  have orig := perm.trans order
  have selValid (av : List V) (within : ∀ v ∈ av, v ∈ u++rs) : Valid g move av :=
    ⟨fun v hv a => valid.touched v (within v hv) a,
     fun v hv w hw => valid.exclusive v (within v hv) w (within w hw)⟩
  have postEntry : 2^(C+cost g' (u++rs)) ≤ tightMass g' (u++rs) :=
    (crosses_iff g move _ valid nd C).mp enters
  have postUpper : tightMass g' (u++rs) < 2^((C+1)+cost g' (u++rs)) :=
    Nat.lt_of_not_ge (fun h => (Nat.not_le_of_lt upper) ((crosses_iff g move _ valid nd (C+1)).mpr h))
  have postViol : 2^(u.length+rs.length) < population (tightMass g' (u++rs))*2^C := by
    rw [←population_eq g move _ valid nd]; exact viol
  have preCut (missing chosen : List V) (eq : (missing++chosen).Perm u) (unavailable : missing ≠ []) :
      tightMass g' (chosen++rs) < 2^(C+cost g' (chosen++rs)) := by
    have q : (missing++(chosen++rs)).Perm (u++rs) := by simpa only [List.append_assoc] using eq.append_right rs
    have sub := List.sublist_append_right missing (chosen++rs)
    have ok := selValid _ (fun v hv => q.mem_iff.mp (sub.mem hv))
    have unique := (q.nodup_iff.mpr nd).sublist sub
    exact Nat.lt_of_not_ge (fun h => (Nat.not_le_of_lt (proper _ _ eq unavailable))
      ((crosses_iff g move _ ok unique C).mpr h))
  have two (v) (hv : v ∈ u) : number (g'.touches v) g'.anchors ≤ 2 :=
    at_most_two g p z u hv as (fun a _ => rep v a)
  have positive (v) (hv : v ∈ u) : 1 ≤ g'.raw v :=
    positive_after g p z u hv as (fun a _ => rep v a) (zero v hv)
  have eqPower (a : Nat) : 2^((C+1)+a) = 2^(C+a)*2 := by rw [show C+1+a=C+a+1 by omega,Nat.pow_succ]
  rw [eqPower] at postUpper
  have whole := orig.append_right rs
  have cuts := KS.ProperCuts.of_minimal g' light heavy rs C (whole.nodup_iff.mpr nd)
    (fun v hv => two v (orig.mem_iff.mp hv)) (fun m s q => preCut m s (q.trans orig))
    (by simpa only [cost_perm g' whole,tightMass_perm g' whole] using postEntry)
    (by simpa only [cost_perm g' whole,tightMass_perm g' whole,Nat.mul_two] using postUpper)
    (by simpa only [tightMass_perm g' whole,←order.length_eq,List.length_append,Nat.add_comm light.length heavy.length] using postViol)
  apply KS.TraceAdmission.graph_in_traces g' light heavy rs bin
  · exact residual_zero g p z u rs (fun v hrs hu => (List.nodup_append.mp nd).2.2 v hu v hrs rfl) hz
  · change residualCount g rs ≤ KS.Scalar.packing rs.length
    simpa [KS.Scalar.packing,KS.ZeroPacking.H] using pack
  · exact free
  · exact complete.nodup_iff.mpr nd
  · have h : 0 < u.length := List.length_pos_iff.mpr has
    simpa only [←order.length_eq,List.length_append] using h
  · exact fun v hv => positive v (order.mem_iff.mp hv)
  · exact sorted
  · exact small
  · exact high
  · exact fun v hv => two v (order.mem_iff.mp hv)
  · exact cuts
  · simpa only [tightMass_perm g' complete,cost_perm g' complete] using postEntry
  · simpa only [tightMass_perm g' complete,cost_perm g' complete] using postUpper
  · simpa only [tightMass_perm g' complete,order.length_eq] using postViol

/-- With a zero-graph decomposition supplied, prove the residual packing
bound and the three-anchor condition from the optimizing deletion itself. -/
theorem optimized_interval_graph_trace {V A P : Type} [Fintype V] [DecidableEq V]
    (g : Graph V A) (N : V → Finset V)
    (symm : ∀ x y, y ∈ N x → x ∈ N y) (loopless : ∀ x, x ∉ N x)
    {S : Finset V} (opt : KS.ZeroCore.Optimal N S)
    (p : V → P × Interval) (z : A → P × Interval) (u rs : List V)
    (listed : rs.toFinset = KS.ZeroCore.residual N S)
    (edges : ∀ x ∈ rs, ∀ y ∈ rs, y ∈ N x → g.rules.conflict x y)
    (source : ∀ v ∈ u, g.raw v=0 → v ∈ S)
    (anchors : ∀ x ∈ S, ∃ label : ↥(KS.FactorMap.isolated N S ∩ N x) ↪ A,
      ∀ a, label a ∈ g.anchors ∧ g.touches x (label a))
    (nd : (u++rs).Nodup) (has : u ≠ []) (hz : cost g rs=0)
    (free : ∀ x ∈ rs, ∀ y ∈ rs, ¬g.rules.requires x y)
    (disjoint : g.anchors.Pairwise (fun a b => ¬locatedMeet (z a) (z b)))
    (rep : ∀ v a, g.touches v a ↔ locatedMeet (p v) (z a))
    (conflict : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → locatedMeet (p i) (p j) → g.rules.conflict i j)
    (C : Nat)
    (proper : ∀ missing chosen : List V, (missing++chosen).Perm u → missing ≠ [] →
      tightMass g (chosen++rs) < 2^(C+cost g (chosen++rs)))
    (enters : 2^(C+cost g (u++rs)) ≤ tightMass g (u++rs))
    (upper : tightMass g (u++rs) < 2^((C+1)+cost g (u++rs)))
    (viol : 2^(u.length+rs.length) < population (tightMass g (u++rs))*2^C) :
    let g' := absorb g (containedIn g p z u)
    ∃ light heavy : List V, (light++heavy).Perm u ∧
      ((light++heavy).map g'.raw).Pairwise (· ≤ ·) ∧
      (∀ v ∈ light, g'.raw v < 8) ∧ (∀ v ∈ heavy, 8 ≤ g'.raw v) ∧
      (⟨rs.length,C,KS.AnchorAdmission.placements g' rs light⟩ : KS.Marked.Trace) ∈ KS.Marked.traces := by
  obtain ⟨ne,pack,three⟩ := KS.Escape.optimized_inputs g N symm loopless opt u rs
    (List.nodup_append.mp nd).2.1 listed edges source anchors
  exact interval_graph_trace g p z u rs nd has hz ne pack three free disjoint rep conflict
    C proper enters upper viol

end KS.Coverage
