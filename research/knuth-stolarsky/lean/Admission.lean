import Escape
import BinAdmission

/-! From the actual weighted interval graph to a specific member of the finite
binade table. Covers arbitrarily many positive intervals and grades. -/
namespace KS.Admission
open KS.PrefixMass KS.PortGeometry KS.GraphRank KS.Propagation
open KS.Grades (grade)
open KS.ZeroPacking (H)

private theorem packing_eq (r : Nat) : Scalar.packing r = H r := by
  simp [Scalar.packing,H]

/-- Every violating graph in the pre-absorption interval realization passes
the executable grade-frequency checks and belongs to one of the 64 binades.
The hypotheses involve the graph's mass, incidence, and residual budget. -/
theorem graph_in_bins (g : Graph V A) (p : V → P × Interval) (z : A → P × Interval)
    (u rs : List V) (nd : u.Nodup) (hz : cost g rs=0) (ne : rs.length ≠ 1)
    (as : g.anchors.Pairwise (fun a b => ¬locatedMeet (z a) (z b)))
    (rep : ∀ v a, g.touches v a ↔ locatedMeet (p v) (z a))
    (conflict : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → locatedMeet (p i) (p j) → g.rules.conflict i j)
    {C : Nat} (cap : residualCount g rs ≤ H rs.length)
    (zero : ∀ v ∈ u, g.raw v = 0 → 3 ≤ KS.GradeCounts.degree g v)
    (binade : 2^(C+cost g (u++rs)) ≤ tightMass g (u++rs))
    (viol : 2^(u.length+rs.length) < population (tightMass g (u++rs))*2^C) :
    (rs.length,C) ∈ Scalar.bins := by
  obtain ⟨k,_,hk,hr,hc,grades⟩ :=
    KS.Escape.graph_rectangle g p z u rs nd hz ne as rep conflict cap zero binade viol
  let ws := u.map (grade g)
  have positive (w) (hw : w ∈ ws) : 1 ≤ w := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    unfold grade
    by_cases e : g.raw v = 0
    · have h := zero v hv e
      unfold KS.GradeCounts.degree at h
      omega
    · omega
  have mass := KS.Grades.product_bound g p z u rs nd hz as rep conflict cap binade
  have good : Scalar.candidate rs.length C = true := by
    apply KS.BinAdmission.candidate_of_grade_data _ _ ws positive
    · simpa [ws,packing_eq,List.map_map,Function.comp_def] using mass
    · simpa [Scalar.pow2,packing_eq,Nat.one_shiftLeft] using KS.GradeCounts.empty_grade_test g u rs hz cap zero viol
    · intro j lo _ n pos hn
      have h := KS.GradeCounts.executable_grade_test g u rs hz cap zero viol lo pos
        (j:=j) (n:=n) (by simpa [KS.BinAdmission.before,ws,Nat.lt_succ_iff] using hn)
      simpa [KS.BinAdmission.bitsAt,Scalar.pow2,packing_eq,Nat.one_shiftLeft] using h
    · intro i hi
      have upper := grades i (by omega)
      have sub : ws.count i ≤ (ws.filter (fun w => decide (w≤i))).length := by
        have : ws.count i = (ws.filter (fun w => decide (w≤i))).count i := by simp
        rw [this]; exact List.count_le_length
      dsimp [ws] at sub ⊢
      omega
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨rs.length,?_,List.mem_map.mpr ⟨C,List.mem_range.mpr (by omega),rfl⟩⟩,good⟩
  simp [ne,show rs.length < 32 by omega]

/-- The same conclusion for the actual optimizing deletion of the zero graph.
The distinct anchor labels of each separator vertex suffice; labels need not
be disjoint between different separator vertices. -/
theorem optimized_graph_in_bins {V A P : Type} [Fintype V] [DecidableEq V]
    (g : Graph V A) (N : V → Finset V)
    (symm : ∀ x y, y ∈ N x → x ∈ N y) (loopless : ∀ x, x ∉ N x)
    {S : Finset V} (opt : KS.ZeroCore.Optimal N S)
    (p : V → P × Interval) (z : A → P × Interval) (u rs : List V)
    (distinct : rs.Nodup) (listed : rs.toFinset = KS.ZeroCore.residual N S)
    (edges : ∀ x ∈ rs, ∀ y ∈ rs, y ∈ N x → g.rules.conflict x y)
    (source : ∀ v ∈ u, g.raw v = 0 → v ∈ S)
    (anchors : ∀ x ∈ S, ∃ label : ↥(KS.FactorMap.isolated N S ∩ N x) ↪ A,
      ∀ a, label a ∈ g.anchors ∧ g.touches x (label a))
    (nd : u.Nodup) (hz : cost g rs=0)
    (as : g.anchors.Pairwise (fun a b => ¬locatedMeet (z a) (z b)))
    (rep : ∀ v a, g.touches v a ↔ locatedMeet (p v) (z a))
    (conflict : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → locatedMeet (p i) (p j) → g.rules.conflict i j)
    {C : Nat} (binade : 2^(C+cost g (u++rs)) ≤ tightMass g (u++rs))
    (viol : 2^(u.length+rs.length) < population (tightMass g (u++rs))*2^C) :
    (rs.length,C) ∈ Scalar.bins := by
  obtain ⟨ne,cap,zero⟩ := KS.Escape.optimized_inputs g N symm loopless opt u rs distinct listed edges source anchors
  exact graph_in_bins g p z u rs nd hz ne as rep conflict cap zero binade viol

end KS.Admission
