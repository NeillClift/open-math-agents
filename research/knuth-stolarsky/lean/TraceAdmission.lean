import Admission
import WeightAdmission
import AnchorAdmission
import GraphWords

/-! How the actual scalar survivor table applies to vertex-labelled graphs. -/
namespace KS.TraceAdmission
open KS.PrefixMass KS.Scalar KS.Marked

/-- The two word lists retain vertex identities, including when raw weights tie. -/
theorem sorted_light_heavy (g : Graph V A) (vs : List V) :
    ∃ light heavy : List V, (light++heavy).Perm vs ∧
      (light++heavy).Pairwise (fun x y => g.raw x ≤ g.raw y) ∧
      (∀ v ∈ light, g.raw v < 8) ∧ (∀ v ∈ heavy, 8 ≤ g.raw v) := by
  let cmp := fun x y : V => decide (g.raw x ≤ g.raw y)
  let ws := vs.mergeSort cmp
  have sorted : ws.Pairwise (fun x y => g.raw x ≤ g.raw y) := by
    have h := List.pairwise_mergeSort (le:=cmp)
      (by intro a b c h₁ h₂; simp [cmp] at *; omega)
      (by intro a b; simp [cmp]; omega) vs
    simpa only [cmp,decide_eq_true_eq] using h
  suffices split : ∀ ys : List V, ys.Pairwise (fun x y => g.raw x ≤ g.raw y) →
      ∃ l h, l++h=ys ∧ (∀ v ∈ l, g.raw v < 8) ∧ (∀ v ∈ h, 8 ≤ g.raw v) by
    obtain ⟨l,h,eq,lo,hi⟩ := split ws sorted
    exact ⟨l,h,eq ▸ List.mergeSort_perm _ _,eq ▸ sorted,lo,hi⟩
  intro ys order
  induction ys with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons v tail ih =>
    by_cases small : g.raw v < 8
    · obtain ⟨l,h,eq,lo,hi⟩ := ih (List.pairwise_cons.mp order).2
      exact ⟨v::l,h,by simp [eq],by simpa using And.intro small lo,hi⟩
    · refine ⟨[],v::tail,rfl,by simp,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact Nat.le_trans (by omega) ((List.pairwise_cons.mp order).1 x hx)

/-- A trace returned in a retained bin is one of the 27 published triples. -/
theorem listed {r c : Nat} {t : Trace} (bin : (r,c) ∈ bins)
    (h : t ∈ survivors r c) : t ∈ traces := by
  obtain ⟨rect,good⟩ := List.mem_filter.mp bin
  obtain ⟨a,ha,hpair⟩ := List.mem_flatMap.mp rect
  obtain ⟨b,hb,eq⟩ := List.mem_map.mp hpair
  cases eq
  have cutoff := List.mem_filter.mp ha
  have row : r ≠ 1 := by simpa using cutoff.2
  apply ((scalar_survivor_iff (List.mem_range.mp cutoff.1) row (List.mem_range.mp hb) t).mp _).1
  simpa [reported,good] using h

/-- In a retained binade, a violating graph with ordinary residual zeros and
the two proper-prefix conditions has one of the 27 literal traces. No rank
bound, maximum light length, or membership in either search is assumed. -/
theorem graph_in_traces (g : Graph V A) (light heavy rs : List V) {C : Nat}
    (bin : (rs.length,C) ∈ bins) (hz : cost g rs = 0)
    (pack : KS.GraphRank.residualCount g rs ≤ packing rs.length)
    (free : ∀ x ∈ rs, ∀ y ∈ rs, ¬g.rules.requires x y)
    (nd : ((light++heavy)++rs).Nodup) (has : 0 < light.length+heavy.length)
    (positive : ∀ v ∈ light++heavy, 1 ≤ g.raw v)
    (sorted : ((light++heavy).map g.raw).Pairwise (· ≤ ·))
    (small : ∀ v ∈ light, g.raw v < 8) (high : ∀ v ∈ heavy, 8 ≤ g.raw v)
    (two : ∀ v ∈ light++heavy, number (g.touches v) g.anchors ≤ 2)
    (cuts : KS.AnchorAdmission.ProperCuts g light heavy rs C)
    (entry : 2^(C+cost g ((light++heavy)++rs)) ≤ tightMass g ((light++heavy)++rs))
    (upper : tightMass g ((light++heavy)++rs) < 2^(C+cost g ((light++heavy)++rs)) * 2)
    (viol : 2^((light++heavy).length+rs.length) <
      KS.Propagation.population (tightMass g ((light++heavy)++rs))*2^C) :
    (⟨rs.length,C,KS.AnchorAdmission.placements g rs light⟩ : Trace) ∈ traces := by
  have nz : heavy ≠ [] ∨ light ≠ [] := by
    by_contra! both
    simp [both.1,both.2] at has
  have below := cuts.below [] light (by simp) nz
  simp only [List.nil_append,hz,Nat.add_zero] at below
  rw [← KS.GraphRank.residualCount_mass g rs hz free] at below
  have cap : KS.GraphRank.residualCount g rs ≤ massFloor rs.length C :=
    Nat.le_min.mpr ⟨pack,by simpa [pow2,Nat.one_shiftLeft] using Nat.le_pred_of_lt below⟩
  have rank (i) (hi : i < (heavy.map g.raw).length) :
      max 8 (rankBound rs.length C (light.length+i+1)) ≤ (heavy.map g.raw)[i] := by
    have fits : light.length+i < ((light++heavy).map g.raw).length := by simp at *; omega
    have ord := KS.GraphWords.rank_all g (light++heavy) rs hz cap positive sorted two viol
      (light.length+i) fits
    simp only [List.map_append,List.getElem_append_right (by simp : (light.map g.raw).length ≤ light.length+i),
      List.length_map,Nat.add_sub_cancel_left] at ord
    exact Nat.max_le.mpr ⟨by simpa only [List.getElem_map] using high _ (List.getElem_mem (l:=heavy) (by simpa using hi)),ord⟩
  have rearrange : ((heavy++light.reverse)++rs).Perm ((light++heavy)++rs) :=
    ((List.Perm.append_left heavy (List.reverse_perm light)).trans List.perm_append_comm).append_right rs
  have mass := KS.GradeCounts.tightMass_perm g rearrange
  have scale := KS.GradeCounts.cost_perm g rearrange
  have anchor := KS.AnchorAdmission.anchor_search_admits g light heavy rs bin cap hz free
    (fun v hv => two v (List.mem_append_left _ hv)) rank (rearrange.nodup_iff.mpr nd) has cuts
    (by simpa only [mass,scale] using entry)
    (by simpa only [mass,scale,Nat.mul_two] using upper)
    (by simpa only [mass,List.length_append,Nat.add_comm heavy.length light.length] using viol)
  apply listed bin
  apply KS.GraphWords.graph_word_survives g light heavy rs bin hz cap free nd positive sorted small high two entry viol
  simpa only [KS.AnchorAdmission.rawProduct,KS.AnchorAdmission.rawWeight,KS.WeightAdmission.num,
    List.map_map,Function.comp_def] using anchor

/-- Concrete restrictions read off the classified traces. The weights come
from the vertices themselves, even when several placements have equal cost. -/
theorem actual_trace_shape (g : Graph V A) (light rs : List V) (C : Nat)
    (listed : (⟨rs.length,C,KS.AnchorAdmission.placements g rs light⟩ : Trace) ∈ traces) :
    rs.length ≤ 6 ∧ C ≤ 5 ∧ 1 ≤ light.length ∧ light.length ≤ 4 ∧
      ∀ v ∈ light, g.raw v ≤ 3 := by
  have cert : traces.all (fun t => decide (t.residual ≤ 6 ∧ t.binade ≤ 5 ∧
      1 ≤ t.light.length ∧ t.light.length ≤ 4) && t.light.all (fun e => decide (e.1 ≤ 3))) = true := by decide
  have val := Bool.and_eq_true_iff.mp (List.all_eq_true.mp cert _ listed)
  have proj (av xs : List V) :
      (KS.AnchorAdmission.placements g av xs).map Prod.fst = xs.map g.raw := by
    induction xs generalizing av with
    | nil => rfl
    | cons x xs ih => simp [KS.AnchorAdmission.placements,ih]
  have len := congrArg List.length (proj rs light)
  simp only [List.length_map] at len
  obtain ⟨a,b,c,d⟩ := of_decide_eq_true val.1
  refine ⟨a,b,by simpa only [←len] using c,by simpa only [←len] using d,?_⟩
  intro v hv
  have inMap : g.raw v ∈ (KS.AnchorAdmission.placements g rs light).map Prod.fst := by
    rw [proj]; exact List.mem_map_of_mem hv
  obtain ⟨e,he,eq⟩ := List.mem_map.mp inMap
  exact eq ▸ of_decide_eq_true (List.all_eq_true.mp val.2 e he)

end KS.TraceAdmission
