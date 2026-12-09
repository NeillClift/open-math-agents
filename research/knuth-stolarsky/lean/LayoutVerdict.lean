import Layouts
import GraphWords
import ProperCuts

/-! Arithmetic soundness of the ordinary layout checker at an arbitrary light
prefix. Actual light insertions pay for all their fresh anchors. An arbitrarily
long heavy suffix contributes at most the independently certified 51/50. -/
namespace KS.LayoutVerdict
open KS.PrefixMass KS.Propagation KS.AnchorAdmission
noncomputable section
open Classical

theorem placement_length (g : Graph V A) (av ls : List V) :
    (placements g av ls).length = ls.length := by
  induction ls generalizing av with
  | nil => rfl
  | cons v ls ih => simp [placements,ih]

/-- The tail at every retained ordinary trace has the rational majorant used
by the layout code. Ranks refer to the original light-then-heavy ordering. -/
theorem heavy_cap (g : Graph V A) (light heavy rs : List V) {C : Nat}
    (listed : (⟨rs.length,C,placements g rs light⟩ : KS.Marked.Trace) ∈ KS.Marked.traces)
    (bin : (rs.length,C) ∈ KS.Scalar.bins)
    (ranks : ∀ i (hi : i<(heavy.map g.raw).length),
      max 8 (KS.Scalar.rankBound rs.length C (light.length+i+1)) ≤ (heavy.map g.raw)[i]) :
    50*rawProduct g heavy ≤ 51*2^rawWeight g heavy := by
  have cap := KS.HeavyRanks.heavy_continuation_bound bin light.length _ ranks
  have tail := KS.Scalar.trace_tail_bound listed
  simp only [placement_length] at tail
  change 0 < (KS.Scalar.tailBound rs.length C light.length).bottom ∧
    50*(KS.Scalar.tailBound rs.length C light.length).top ≤
        51*(KS.Scalar.tailBound rs.length C light.length).bottom at tail
  simp only [List.map_map,Function.comp_def] at cap
  apply Nat.le_of_mul_le_mul_right _ tail.1
  calc
    _ = 50 * ((KS.Scalar.tailBound rs.length C light.length).bottom * rawProduct g heavy) := by ac_rfl
    _ ≤ 50 * ((KS.Scalar.tailBound rs.length C light.length).top * 2^rawWeight g heavy) :=
      Nat.mul_le_mul_left _ cap
    _ ≤ _ := by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
      (Nat.mul_le_mul_right (2^rawWeight g heavy) tail.2)

/-- The 51/50 cap follows from the real graph even when there are arbitrarily
many heavy vertices. All rank hypotheses are obtained from its cost, residual
count bound and population violation. -/
theorem heavy_cap_of_graph (g : Graph V A) (light heavy rs : List V) {C : Nat}
    (listed : (⟨rs.length,C,placements g rs light⟩ : KS.Marked.Trace) ∈ KS.Marked.traces)
    (bin : (rs.length,C) ∈ KS.Scalar.bins)
    (hz : cost g rs=0) (bounded : KS.GraphRank.residualCount g rs ≤ KS.Scalar.massFloor rs.length C)
    (positive : ∀ v ∈ light++heavy, 1 ≤ g.raw v)
    (sorted : ((light++heavy).map g.raw).Pairwise (· ≤ ·))
    (high : ∀ v ∈ heavy, 8 ≤ g.raw v)
    (two : ∀ v ∈ light++heavy, number (g.touches v) g.anchors ≤ 2)
    (viol : 2^((light++heavy).length+rs.length) <
      population (tightMass g ((light++heavy)++rs))*2^C) :
    50*rawProduct g heavy ≤ 51*2^rawWeight g heavy := by
  apply heavy_cap g light heavy rs listed bin
  intro i hi
  have fit : light.length+i < ((light++heavy).map g.raw).length := by simp at *; omega
  have ord := KS.GraphWords.rank_all g (light++heavy) rs hz bounded positive sorted two viol
    (light.length+i) fit
  simp only [List.map_append,List.getElem_append_right (by simp : (light.map g.raw).length ≤ light.length+i),
    List.length_map,Nat.add_sub_cancel_left] at ord
  exact Nat.max_le.mpr ⟨by simpa only [List.getElem_map] using high _ (List.getElem_mem (l:=heavy) (by simpa using hi)),ord⟩

/-- If the real endpoint reaches the binade, its light-prefix numerator must
survive the strict product test, even when every remaining light adds fresh
anchor denominators. Equality consequently survives too. -/
theorem product_needed (g : Graph V A) (todo heavy av : List V) (C : Nat)
    (nd : (heavy++(todo.reverse++av)).Nodup)
    (entry : 2^(C+cost g (heavy++(todo.reverse++av))) ≤ tightMass g (heavy++(todo.reverse++av)))
    (cap : 50*rawProduct g heavy ≤ 51*2^rawWeight g heavy) :
    2^(C+cost g av)*(KS.Layouts.factor (placements g av todo)).2 ≤
      tightMass g av*(KS.Layouts.factor (placements g av todo)).1 := by
  induction todo generalizing av with
  | nil =>
    have cont := continuation_needed g heavy [] av (C:=C) (U:=tightMass g av)
      ⟨51,50⟩ (by simpa using nd) (by simpa using entry) (Nat.le_refl _) cap
    simpa [placements,KS.Layouts.factor,rawWeight,rawProduct] using cont
  | cons v todo ih =>
    have step := ih (v::av) (by simpa [List.append_assoc] using nd)
      (by simpa [List.append_assoc] using entry)
    have nd' : ((heavy++todo.reverse)++(v::av)).Nodup := by simpa [List.append_assoc] using nd
    have nv := (List.nodup_cons.mp (List.nodup_append.mp nd').2.1).1
    let w := g.raw v + fresh g v av
    let q := KS.Layouts.factor (placements g (v::av) todo)
    have weight : 2^(C+cost g (v::av)) = 2^(C+cost g av)*2^w := by
      rw [cost_cons,←Nat.add_assoc,Nat.pow_add]
    rw [weight] at step
    have next := next_numerator g nv
    change 2^(C+cost g av)*(2^w*q.2) ≤ tightMass g av*((2^w+1)*q.1)
    calc
      _ = (2^(C+cost g av)*2^w)*q.2 := by ac_rfl
      _ ≤ tightMass g (v::av)*q.1 := step
      _ ≤ (tightMass g av*(2^w+1))*q.1 := Nat.mul_le_mul_right _ next
      _ = _ := by ac_rfl

/-- With a binade and population violation at the actual full endpoint no
checker verdict accepts this prefix. Only the equalities that identify the
layout state with the graph prefix are assumed about rows, terms, W and D. -/
theorem actual_prefix (g : Graph V A) (light heavy rs : List V) {C : Nat}
    (nd : ((heavy++light.reverse)++rs).Nodup)
    (cuts : ProperCuts g light heavy rs C)
    (entry : 2^(C+cost g ((heavy++light.reverse)++rs)) ≤ tightMass g ((heavy++light.reverse)++rs))
    (viol : 2^(heavy.length+light.length+rs.length) <
      population (tightMass g ((heavy++light.reverse)++rs))*2^C)
    (cap : 50*rawProduct g heavy ≤ 51*2^rawWeight g heavy)
    (pre todo : List V) (split : light=pre.reverse++todo)
    (rows : List Nat) (terms : List KS.Layouts.Term) (W D : Nat)
    (prec : W+D=cost g (pre++rs))
    (num : KS.Layouts.value rows (W+D) terms=tightMass g (pre++rs)) :
    KS.Layouts.verdict rows rs.length C pre.length W D terms (placements g (pre++rs) todo) ≠ some true := by
  let av := pre++rs
  have whole : (heavy++light.reverse)++rs = heavy++(todo.reverse++av) := by
    simp [av,split,List.append_assoc]
  have prod := product_needed g todo heavy av C (whole ▸ nd) (whole ▸ entry) cap
  have E : W+D+C = C+cost g av := by dsimp [av]; omega
  have num' : KS.Layouts.value rows (W+D) terms=tightMass g av := num
  change KS.Layouts.verdict rows rs.length C pre.length W D terms (placements g av todo) ≠ some true
  by_cases more : heavy ≠ [] ∨ todo ≠ []
  · have below := cuts.below pre todo split more
    have seed := cuts.noSeed pre todo split more
    change tightMass g av < 2^(C+cost g av) at below
    change ¬(6≤C+cost g av ∧ (C+cost g av)*2^C ≤ 2^(rs.length+pre.length+1)) at seed
    simp only [KS.Layouts.verdict,num',E,Nat.not_le_of_lt below,↓reduceIte,
      Bool.and_eq_true,decide_eq_true_eq,Nat.shiftLeft_eq,seed,Nat.not_lt_of_ge prod]
    decide
  · have hn : heavy=[] := Classical.byContradiction (fun h => more (.inl h))
    have tn : todo=[] := Classical.byContradiction (fun h => more (.inr h))
    subst heavy; subst todo
    have eq : light.reverse=pre := by simp [split]
    have len : light.length=pre.length := by simp [split]
    have en : 2^(C+cost g av) ≤ tightMass g av := by simpa [eq,av] using entry
    have bad : 2^(rs.length+pre.length) < population (tightMass g av)*2^C := by
      simpa [eq,av,len,Nat.add_comm pre.length rs.length] using viol
    simp only [KS.Layouts.verdict,num',E,en,↓reduceIte,placements,List.isEmpty_nil,
      Bool.not_true,Bool.false_or,Nat.shiftLeft_eq,Nat.not_le_of_lt bad,decide_false]
    decide

end
end KS.LayoutVerdict
