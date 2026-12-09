import LayoutDescent
import LayoutStep
import LayoutExtremal
import LayoutRows
import TraceAdmission

/-! Exclusion of an ordinary, absorbed interval-graph candidate at the
literal checker. Every row, numerator and extension of the layout comes from
the same weighted graph. Only the light and residual vertices must be free
of active prerequisites. The heavy suffix may be arbitrarily long. -/
namespace KS.LayoutExclusion
open KS.PrefixMass KS.AnchorAdmission KS.LayoutLabels KS.GradeCounts
open KS.Propagation (population)
noncomputable section
open Classical

private theorem trace_bin {t : KS.Marked.Trace} (h : t ∈ KS.Marked.traces) :
    (t.residual,t.binade) ∈ KS.Scalar.bins := by
  have all : KS.Marked.traces.all (fun s => decide ((s.residual,s.binade) ∈ KS.Scalar.bins))=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp all _ h)

theorem exclude [DecidableEq V] (g : Graph V A) (light heavy rs : List V) (C : Nat)
    (listed : (⟨rs.length,C,placements g rs light⟩ : KS.Marked.Trace) ∈ KS.Marked.traces)
    (zero : cost g rs=0) (pack : KS.GraphRank.residualCount g rs ≤ KS.Scalar.packing rs.length)
    (free : ∀ x∈light++rs, ∀ y∈light++rs, ¬g.rules.requires x y)
    (nd : ((light++heavy)++rs).Nodup) (positive : ∀ v∈light++heavy, 1 ≤ g.raw v)
    (sorted : ((light++heavy).map g.raw).Pairwise (· ≤ ·)) (high : ∀ v∈heavy, 8 ≤ g.raw v)
    (two : ∀ v∈light++heavy, number (g.touches v) g.anchors ≤ 2)
    (proper : ∀ missing chosen : List V, (missing++chosen).Perm (light++heavy) → missing ≠ [] →
      tightMass g (chosen++rs)<2^(C+cost g (chosen++rs)))
    (entry : 2^(C+cost g ((light++heavy)++rs)) ≤ tightMass g ((light++heavy)++rs))
    (upper : tightMass g ((light++heavy)++rs) < 2^((C+1)+cost g ((light++heavy)++rs)))
    (viol : 2^((light++heavy).length+rs.length) < population (tightMass g ((light++heavy)++rs))*2^C) :
    False := by
  let t : KS.Marked.Trace := ⟨rs.length,C,placements g rs light⟩
  have width : t.light.length=light.length := KS.LayoutVerdict.placement_length _ _ _
  have bin : (rs.length,C) ∈ KS.Scalar.bins := trace_bin listed
  have has : light++heavy ≠ [] := by
    have hl := (KS.TraceAdmission.actual_trace_shape g light rs C listed).2.2.1
    intro h
    have hh := congrArg List.length h
    simp only [List.length_append,List.length_nil] at hh; omega
  have below := proper (light++heavy) [] (by simp) has
  simp only [List.nil_append,zero,Nat.add_zero] at below
  rw [←KS.GraphRank.residualCount_mass g rs zero (fun x hx y hy =>
    free x (List.mem_append_right _ hx) y (List.mem_append_right _ hy))] at below
  have bounded : KS.GraphRank.residualCount g rs ≤ KS.Scalar.massFloor rs.length C :=
    Nat.le_min.mpr ⟨pack,by simpa [KS.Scalar.pow2,Nat.one_shiftLeft] using Nat.le_pred_of_lt below⟩
  have cap := KS.LayoutVerdict.heavy_cap_of_graph g light heavy rs listed bin zero bounded positive sorted high two viol
  obtain ⟨other,rp,order,ms,size⟩ := KS.LayoutRows.sorted_rows g light rs
  let rows := 0::other
  have allowed := KS.LayoutExtremal.actual_rows_eligible g light rs t rows rp rfl width
  have wordSize : other.length < min (KS.Layouts.packing t.residual) (2^t.binade-1) := by
    have h : other.length < KS.Scalar.massFloor rs.length C := by omega
    simpa only [t,KS.Scalar.massFloor,KS.Scalar.pow2,Nat.one_shiftLeft,KS.Layouts.packing,KS.Scalar.packing,beq_iff_eq] using h
  have root := KS.Layouts.all_eligible_trees listed wordSize order (fun x hx => width ▸ ms x hx) allowed
  have reorder : (heavy++light.reverse).Perm (light++heavy) :=
    (List.Perm.append_left heavy (List.reverse_perm light)).trans List.perm_append_comm
  have allp := reorder.append_right rs
  have hnd := allp.nodup_iff.mpr nd
  have en := (show 2^(C+cost g ((heavy++light.reverse)++rs)) ≤ tightMass g ((heavy++light.reverse)++rs) from
    by simpa only [cost_perm g allp,tightMass_perm g allp] using entry)
  have u' := upper
  rw [show (C+1)+cost g ((light++heavy)++rs)=(C+cost g ((light++heavy)++rs))+1 by omega,Nat.pow_succ,Nat.mul_two] at u'
  have vi : 2^(heavy.length+light.length+rs.length) <
      population (tightMass g ((heavy++light.reverse)++rs))*2^C := by
    simpa only [tightMass_perm g allp,List.length_append,Nat.add_comm light.length heavy.length] using viol
  have cuts := KS.ProperCuts.of_minimal g light heavy rs C hnd
    (fun v hv => two v (reorder.mem_iff.mp hv)) (fun m s p => proper m s (p.trans reorder)) en
    (by simpa only [cost_perm g allp,tightMass_perm g allp] using u') vi
  apply KS.LayoutDescent.close g light.idxOf light heavy rs rows zero hnd cuts en vi cap _ _ root
  · intro pre todo split old seen
    have ins (v) (hv : v∈pre) : v∈light := by simp [split,hv]
    have cover (v) (hv : v∈pre++rs) : v∈light++rs := by
      rcases List.mem_append.mp hv with h | h
      · exact List.mem_append_left _ (ins _ h)
      · exact List.mem_append_right _ h
    rw [KS.LayoutDescent.prefix_precision g pre rs old seen zero]
    exact KS.LayoutRows.terms_value_eq_tightMass g light pre rs old seen ins rows rp zero
      (fun x hx y hy => free _ (cover _ hx) _ (cover _ hy))
  · exact KS.LayoutStep.children g light rs (List.nodup_append.mp (List.nodup_append.mp nd).1).1
      (fun v hv => two v (List.mem_append_left _ hv))

end
end KS.LayoutExclusion
