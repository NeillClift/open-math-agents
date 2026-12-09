import MarkedVerdicts
import MarkedUnary
import MarkedPrefixCases
import LayoutExclusion
import AbsorbedMass

/-! Extract named light roles from actual child-to-root edges. Each pair of
overlapping position sets in the finite classification is interpreted back on
the same label list. Only local star-fork hypotheses appear below. -/
namespace KS.MarkedOwnership
open KS.PrefixMass KS.AnchorAdmission KS.Marked KS.MarkedPrefixCases KS.MarkedLayoutStep
noncomputable section
open Classical

/-- A child requires its unique root and has one private ordinary port.
The bounds on the number of anchors are taken on the graph being examined. -/
structure Forks (g : Graph V A) (pos rs : List V) : Prop where
  unique : ∀ x∈pos, ∀ r∈pos, ∀ s∈pos, g.rules.requires x r → g.rules.requires x s → r=s
  noChain : ∀ x∈pos, ∀ y∈pos, ∀ z∈pos, g.rules.requires x y → g.rules.requires y z → False
  shape : ∀ x ∈ pos, ∀ r ∈ pos, g.rules.requires x r →
    2 ≤ g.raw r ∧ number (g.touches r) g.anchors = 0 ∧ number (g.touches x) g.anchors ≤ 1
  port : ∀ x ∈ pos, ∀ r ∈ pos, g.rules.requires x r →
    ∃ mark, ∀ v∈rs, g.rules.conflict x v → v=mark

/-- Restrict/reorder the labels and absorb any chosen anchor incidences.
The raw root weight only increases and the number of remaining anchors
at either endpoint only decreases. The prerequisite and conflict relations
are identical before and after this change. -/
theorem Forks.absorb {g : Graph V A} {pos rs : List V} (f : Forks g pos rs)
    (move : V → A → Prop) (pos' rs' : List V)
    (pin : ∀ x∈pos', x∈pos) (rin : ∀ x∈rs', x∈rs) :
    Forks (KS.AbsorbedMass.absorb g move) pos' rs' := by
  refine ⟨fun x hx r hr s hs => f.unique x (pin _ hx) r (pin _ hr) s (pin _ hs),
    fun x hx y hy z hz => f.noChain x (pin _ hx) y (pin _ hy) z (pin _ hz),?_,?_⟩
  · intro x hx r hr rq
    obtain ⟨w,a,b⟩ := f.shape x (pin _ hx) r (pin _ hr) rq
    have fewer (v : V) := number_mono (p:=fun a => g.touches v a ∧ ¬move v a)
      (q:=g.touches v) (fun _ h => h.1) g.anchors
    have fr := fewer r
    have fx := fewer x
    simp only [KS.AbsorbedMass.absorb]
    omega
  · intro x hx r hr rq
    obtain ⟨m,h⟩ := f.port x (pin _ hx) r (pin _ hr) rq
    exact ⟨m,fun y hy => h y (rin _ hy)⟩

private abbrev tr (g : Graph V A) (light rs : List V) (C : Nat) : Trace :=
  ⟨rs.length,C,placements g rs light⟩

private theorem stats (g : Graph V A) (light av : List V) (C i : Nat) (hi : i<light.length) :
    (entry (tr g light av C) i).1 = g.raw light[i] ∧
    (entry (tr g light av C) i).2 ≤ number (g.touches light[i]) g.anchors := by
  induction light generalizing av i with
  | nil => simp at hi
  | cons v tail ih =>
    cases i with
    | zero =>
      exact ⟨rfl,number_mono (p:=fun a => g.touches v a ∧ ¬hit g av a)
        (q:=g.touches v) (fun _ h => h.1) _⟩
    | succ i => exact ih (v::av) i (by simpa using hi)

private theorem edgeRole (g : Graph V A) (light heavy rs : List V) (C : Nat)
    (f : Forks g (light++heavy) rs) {i j : Nat} (hi : i<light.length) (hj : j<light.length)
    (req : g.rules.requires light[i] light[j]) :
    Admissible (tr g light rs C) ⟨j,i,none⟩ := by
  have h := f.shape _ (List.mem_append_left _ (List.getElem_mem hi)) _
    (List.mem_append_left _ (List.getElem_mem hj)) req
  have child := stats g light rs C i hi
  have root := stats g light rs C j hj
  have ne : i≠j := by
    rintro rfl
    have mem := List.mem_append_left heavy (List.getElem_mem hi)
    exact f.noChain _ mem _ mem _ mem req req
  refine ⟨?_,?_,by simp,?_⟩
  · simpa only [tr,KS.LayoutVerdict.placement_length] using hj
  · simpa only [tr,KS.LayoutVerdict.placement_length] using hi
  · simp only [permitted, Bool.and_true,decide_eq_true_eq]
    omega

/-- Two different roots would already yield two disjoint one-child roles.
Root/child crossover is impossible by the no-chain rule, and a shared child
has a unique prerequisite. The table proves that any two roles overlap. -/
theorem root_owns_light (g : Graph V A) (light heavy rs : List V) (C : Nat)
    (f : Forks g (light++heavy) rs) (ht : tr g light rs C ∈ traces)
    (nd : light.Nodup) {i j : Nat} (hi : i<light.length) (hj : j<light.length)
    (req : g.rules.requires light[i] light[j]) : OwnedRoot g light j := by
  intro k l hk hl rq
  have overlap' := any_two_overlap ht (edgeRole g light heavy rs C f hi hj req)
    (edgeRole g light heavy rs C f hk hl rq)
  have mem (n) (in_ : n<light.length) : light[n]∈light++heavy := List.mem_append_left _ (List.getElem_mem in_)
  have notJK : j ≠ k := by rintro rfl; exact f.noChain _ (mem _ hi) _ (mem _ hj) _ (mem _ hl) req rq
  have notIL : i ≠ l := by rintro rfl; exact f.noChain _ (mem _ hk) _ (mem _ hi) _ (mem _ hj) rq req
  have ifIK : i=k → l=j := by
    rintro rfl
    have eq := f.unique _ (mem _ hi) _ (mem _ hl) _ (mem _ hj) rq req
    have mapped := congrArg (fun x => light.idxOf x) eq
    simpa only [nd.idxOf_getElem] using mapped
  simp only [overlap,Role.slots,List.any_cons,List.contains_cons,List.contains_nil,
    List.any_nil,Bool.or_false,beq_iff_eq,Bool.or_eq_true,Option.toList_none] at overlap'
  grind

/-- A unary role suffices to use the finite classification: keeping only the
named implication relaxes all other actual child constraints. -/
theorem active_seed [DecidableEq V] (g : Graph V A) (light heavy rs : List V) (C : Nat)
    (f : Forks g (light++heavy) rs) (ht : tr g light rs C ∈ traces)
    (quiet : SilentResidual g light rs) (nd : ((light++heavy)++rs).Nodup)
    (zero : cost g rs=0) (cuts : ProperCuts g light heavy rs C)
    {i j : Nat} (hi : i<light.length) (hj : j<light.length)
    (req : g.rules.requires light[i] light[j]) :
    Admissible (tr g light rs C) ⟨j,i,none⟩ ∧ heavyChild (tr g light rs C) ⟨j,i,none⟩=true := by
  let p : Role := ⟨j,i,none⟩
  have adm := edgeRole g light heavy rs C f hi hj req
  refine ⟨adm,?_⟩
  rcases marked_classification ht adm with h|h|h|h
  · exact h
  · simp [oneRemaining] at h
  · exact False.elim (twoSingletons_role g light heavy rs C p cuts adm h
      (root_owns_light g light heavy rs C f ht (List.nodup_append.mp (List.nodup_append.mp nd).1).1 hi hj req))
  · apply False.elim
    refine firstOnEdge_role g light heavy rs C p cuts adm h (List.nodup_append.mp nd).2.1 zero quiet ?_
    intro v hv
    have eq : light[i]=v := by simpa [p,List.getElem?_eq_getElem hi] using hv
    exact eq ▸ f.port _ (List.mem_append_left _ (List.getElem_mem hi)) _
      (List.mem_append_left _ (List.getElem_mem hj)) req

private theorem properCuts (g : Graph V A) (light heavy rs : List V) (C : Nat)
    (unique : ((light++heavy)++rs).Nodup)
    (two : ∀ v∈light++heavy, number (g.touches v) g.anchors ≤ 2)
    (proper : ∀ missing chosen : List V, (missing++chosen).Perm (light++heavy) → missing ≠ [] →
      tightMass g (chosen++rs)<2^(C+cost g (chosen++rs)))
    (entry : 2^(C+cost g ((light++heavy)++rs)) ≤ tightMass g ((light++heavy)++rs))
    (upper : tightMass g ((light++heavy)++rs) < 2^((C+1)+cost g ((light++heavy)++rs)))
    (viol : 2^((light++heavy).length+rs.length) <
      KS.Propagation.population (tightMass g ((light++heavy)++rs))*2^C) : ProperCuts g light heavy rs C := by
  open KS.GradeCounts in
    have reorder : (heavy++light.reverse).Perm (light++heavy) :=
      (List.Perm.append_left heavy (List.reverse_perm light)).trans List.perm_append_comm
    have allp := reorder.append_right rs
    apply KS.ProperCuts.of_minimal g light heavy rs C (allp.nodup_iff.mpr unique)
      (fun v hv => two v (reorder.mem_iff.mp hv)) (fun m s q => proper m s (q.trans reorder))
    · simpa only [cost_perm g allp,tightMass_perm g allp] using entry
    · rw [show (C+1)+cost g ((light++heavy)++rs)=(C+cost g ((light++heavy)++rs))+1 by omega,
        Nat.pow_succ,Nat.mul_two] at upper
      simpa only [cost_perm g allp,tightMass_perm g allp] using upper
    · simpa only [tightMass_perm g allp,List.length_append,Nat.add_comm light.length heavy.length] using viol

/-- After the ordinary-layout theorem has ruled out no active edges, extract
an actual light child and its late or early light root. The supporting trace
was obtained from the same graph and its shared anchors. -/
theorem extract_seed [DecidableEq V] (g : Graph V A) (light heavy rs : List V) (C : Nat)
    (forks : Forks g (light++heavy) rs) (quiet : SilentResidual g light rs)
    (listed : tr g light rs C ∈ traces)
    (zero : cost g rs=0) (pack : KS.GraphRank.residualCount g rs ≤ KS.Scalar.packing rs.length)
    (nd : ((light++heavy)++rs).Nodup) (positive : ∀ v∈light++heavy, 1 ≤ g.raw v)
    (sorted : ((light++heavy).map g.raw).Pairwise (· ≤ ·)) (high : ∀ v∈heavy, 8 ≤ g.raw v)
    (two : ∀ v∈light++heavy, number (g.touches v) g.anchors ≤ 2)
    (proper : ∀ missing chosen : List V, (missing++chosen).Perm (light++heavy) → missing ≠ [] →
      tightMass g (chosen++rs)<2^(C+cost g (chosen++rs)))
    (entry : 2^(C+cost g ((light++heavy)++rs)) ≤ tightMass g ((light++heavy)++rs))
    (upper : tightMass g ((light++heavy)++rs) < 2^((C+1)+cost g ((light++heavy)++rs)))
    (viol : 2^((light++heavy).length+rs.length) < KS.Propagation.population (tightMass g ((light++heavy)++rs))*2^C) :
    ∃ (i j : Nat) (hi : i<light.length) (hj : j<light.length), g.rules.requires light[i] light[j] ∧
      Admissible (tr g light rs C) ⟨j,i,none⟩ ∧ heavyChild (tr g light rs C) ⟨j,i,none⟩=true := by
  by_cases edges : ∃ x∈light, ∃ y∈light, g.rules.requires x y
  · obtain ⟨x,hx,y,hy,h⟩ := edges
    let i := light.idxOf x
    let j := light.idxOf y
    have hi : i<light.length := List.idxOf_lt_length_of_mem hx
    have hj : j<light.length := List.idxOf_lt_length_of_mem hy
    have req : g.rules.requires light[i] light[j] := by simpa [i,j] using h
    exact ⟨i,j,hi,hj,req,active_seed g light heavy rs C forks listed quiet nd zero
      (properCuts g light heavy rs C nd two proper entry upper viol) hi hj req⟩
  · apply False.elim
    apply KS.LayoutExclusion.exclude g light heavy rs C listed zero pack _ nd positive sorted high two proper entry upper viol
    intro x hx y hy rq
    rcases List.mem_append.mp hx with lx|rx
    · rcases List.mem_append.mp hy with ly|ry
      · exact edges ⟨x,lx,y,ly,rq⟩
      · exact (quiet _ ry _ hx).2 rq
    · exact (quiet _ rx _ hy).1 rq

/-- A least violating absorbed graph with private-port prerequisites cannot
survive the scalar trace classification. Covers zero, one or arbitrarily
many active or inactive forks; every hypothesis is local to the graph lists. -/
theorem exclude [DecidableEq V] (g : Graph V A) (light heavy rs : List V) (C : Nat)
    (forks : Forks g (light++heavy) rs) (quiet : SilentResidual g light rs)
    (listed : (⟨rs.length,C,placements g rs light⟩ : Trace) ∈ traces)
    (zero : cost g rs=0) (pack : KS.GraphRank.residualCount g rs ≤ KS.Scalar.packing rs.length)
    (nd : ((light++heavy)++rs).Nodup) (positive : ∀ v∈light++heavy, 1 ≤ g.raw v)
    (sorted : ((light++heavy).map g.raw).Pairwise (· ≤ ·)) (high : ∀ v∈heavy, 8 ≤ g.raw v)
    (two : ∀ v∈light++heavy, number (g.touches v) g.anchors ≤ 2)
    (proper : ∀ missing chosen : List V, (missing++chosen).Perm (light++heavy) → missing ≠ [] →
      tightMass g (chosen++rs)<2^(C+cost g (chosen++rs)))
    (en : 2^(C+cost g ((light++heavy)++rs)) ≤ tightMass g ((light++heavy)++rs))
    (upper : tightMass g ((light++heavy)++rs) < 2^((C+1)+cost g ((light++heavy)++rs)))
    (viol : 2^((light++heavy).length+rs.length) < KS.Propagation.population (tightMass g ((light++heavy)++rs))*2^C) :
    False := by
  obtain ⟨i,j,hi,hj,req,adm,h⟩ := extract_seed g light heavy rs C forks quiet listed zero pack nd
    positive sorted high two proper en upper viol
  exact KS.MarkedUnary.seeded_role g light heavy rs C ⟨j,i,none⟩ light[i] listed adm
    (properCuts g light heavy rs C nd two proper en upper viol) zero
    (by simpa [KS.Scalar.packing,KS.Layouts.packing] using pack)
    (List.nodup_append.mp (List.nodup_append.mp nd).1).1 quiet en
    (by simpa [KS.MarkedVerdicts.atPos,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using req) h

end
end KS.MarkedOwnership
