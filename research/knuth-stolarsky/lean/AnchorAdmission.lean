import GradeCounts
import HeavyRanks

/-! Exact scalar upper envelopes for an ordered list of light positives.
All numerators are measured on the actual tight lattice of the current graph.
The graph may have prerequisites that become active only when a root enters. -/
namespace KS.AnchorAdmission
open KS.PrefixMass KS.GraphRank KS.Propagation KS.Scalar
noncomputable section
open Classical

def rawWeight (g : Graph V A) (vs : List V) := (vs.map g.raw).sum
def rawProduct (g : Graph V A) (vs : List V) := (vs.map (fun v => 2^g.raw v+1)).prod

theorem clipped_step (g : Graph V A) {v : V} {av : List V} {C U : Nat}
    (new_ : v ∉ av) (upper : tightMass g av ≤ U)
    (proper : tightMass g av < 2^(C + cost g av)) :
    tightMass g (v::av) ≤ min U (2^(C+cost g av)-1) * (2^(g.raw v+fresh g v av)+1) :=
  Nat.le_trans (next_numerator g new_)
    (Nat.mul_le_mul_right _ (Nat.le_min.mpr ⟨upper,by omega⟩))

/-- Drop anchor payments for all remaining vertices in their *normalized*
activity. A later activated prerequisite may shrink the numerator. -/
theorem suffix_raw_upper (g : Graph V A) (vs av : List V)
    (unique : (vs++av).Nodup) :
    tightMass g (vs++av) * 2^(rawWeight g vs) ≤
      tightMass g av * rawProduct g vs * 2^(cost g (vs++av) - cost g av) := by
  induction vs with
  | nil => simp [rawWeight,rawProduct]
  | cons v vs ih =>
    obtain ⟨new_,nd⟩ := List.nodup_cons.mp unique
    have next := next_numerator g new_
    have tail := ih nd
    let w := g.raw v
    let s := w+fresh g v (vs++av)
    have powOrder : 2^w ≤ 2^s := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
    have ratio : (2^s+1)*2^w ≤ (2^w+1)*2^s := by
      rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.one_mul,Nat.mul_comm (2^s)]; omega
    have ge := cost_mono g (List.sublist_append_right vs av)
    have costNext : cost g (v::(vs++av))-cost g av = (cost g (vs++av)-cost g av)+s := by
      rw [cost_cons]; dsimp [s,w]; omega
    change tightMass g (v::(vs++av)) * 2^(w+rawWeight g vs) ≤
      tightMass g av * ((2^w+1)*rawProduct g vs) * 2^(cost g (v::(vs++av))-cost g av)
    rw [Nat.pow_add,costNext,Nat.pow_add]
    calc
      _ ≤ (tightMass g (vs++av)*(2^s+1))*(2^w*2^rawWeight g vs) :=
        Nat.mul_le_mul_right _ next
      _ = (tightMass g (vs++av)*2^rawWeight g vs)*((2^s+1)*2^w) := by ac_rfl
      _ ≤ _ := by
        simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul tail ratio

/-- An actual final binade forces enough raw activity from *every* suffix. -/
theorem suffix_product_needed (g : Graph V A) (vs av : List V) (C : Nat)
    (unique : (vs++av).Nodup) (enters : 2^(C+cost g (vs++av)) ≤ tightMass g (vs++av)) :
    2^(C+cost g av) * 2^(rawWeight g vs) ≤ tightMass g av * rawProduct g vs := by
  have ge := cost_mono g (List.sublist_append_right vs av)
  let d := cost g (vs++av) - cost g av
  have split : C+cost g (vs++av) = (C+cost g av)+d := by dsimp [d]; omega
  have bound := Nat.le_trans (Nat.mul_le_mul_right (2^rawWeight g vs) enters) (suffix_raw_upper g vs av unique)
  rw [split,Nat.pow_add] at bound
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos d)
  simpa only [d,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using bound

/-- The exact partial light-product cutoff, including an arbitrary heavy
tail ratio matched to the real heavy weights. The same result with no
remaining light vertices supplies the final node's mass cutoff. -/
theorem continuation_needed (g : Graph V A) (heavy light av : List V) {C U : Nat}
    (ratio : Ratio) (unique : ((heavy++light)++av).Nodup)
    (enters : 2^(C+cost g ((heavy++light)++av)) ≤ tightMass g ((heavy++light)++av))
    (upper : tightMass g av ≤ U)
    (cap : ratio.bottom*rawProduct g heavy ≤ ratio.top*2^rawWeight g heavy) :
    2^(C+cost g av) * 2^(rawWeight g light) * ratio.bottom ≤ U * rawProduct g light * ratio.top := by
  have b := suffix_product_needed g (heavy++light) av C unique enters
  have raw : rawWeight g (heavy++light) = rawWeight g heavy + rawWeight g light := by simp [rawWeight]
  have prod : rawProduct g (heavy++light) = rawProduct g heavy * rawProduct g light := by simp [rawProduct]
  rw [raw,Nat.pow_add 2 (rawWeight g heavy),prod] at b
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (rawWeight g heavy))
  calc
    _ = (2^(C+cost g av) * (2^rawWeight g heavy * 2^rawWeight g light)) * ratio.bottom := by ac_rfl
    _ ≤ (tightMass g av*(rawProduct g heavy*rawProduct g light))*ratio.bottom := Nat.mul_le_mul_right _ b
    _ = (tightMass g av * rawProduct g light) * (ratio.bottom*rawProduct g heavy) := by ac_rfl
    _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul (Nat.mul_le_mul_right _ upper) cap

/-- If the full endpoint enters exactly the stated binade, bounding its
integer excess bounds its population. This is the endpoint test of anchorSearch. -/
theorem endpoint_excess {whole U e : Nat} (en : 2^e ≤ whole) (upper : whole ≤ U)
    (binade : whole < 2^e + 2^e) : population whole ≤ 1+(U-2^e+1).log2 := by
  let excess := whole-2^e
  have split : 2^e+excess = whole := by dsimp [excess]; omega
  have leading := population_leading e excess (by dsimp [excess]; omega)
  rw [split] at leading
  have bits : population excess ≤ (U-2^e+1).log2 :=
    (Nat.le_log2 (by omega)).mpr (Nat.le_trans (ones_lower_bound excess) (by dsimp [excess]; omega))
  omega

/-- Insertion order: the next light is prepended to the available set. -/
def placements (g : Graph V A) (av : List V) : List V → List (Nat × Nat)
  | [] => []
  | v::vs => (g.raw v, fresh g v av) :: placements g (v::av) vs

/-- Two proper-prefix properties of a hypothesized least violation.
The seed inequality in the second field is precluded by suffix propagation
when the suffix is ordered for that prefix. -/
structure ProperCuts (g : Graph V A) (light heavy rs : List V) (C : Nat) : Prop where
  below : ∀ pre todo : List V, light = pre.reverse ++ todo → heavy ≠ [] ∨ todo ≠ [] →
    tightMass g (pre++rs) < 2^(C+cost g (pre++rs))
  noSeed : ∀ pre todo : List V, light = pre.reverse ++ todo → heavy ≠ [] ∨ todo ≠ [] →
    ¬ (6 ≤ C+cost g (pre++rs) ∧
      (C+cost g (pre++rs))*2^C ≤ 2^(rs.length+pre.length+1))

private theorem rawWeight_reverse (g : Graph V A) (ls : List V) :
    rawWeight g ls.reverse = rawWeight g ls := by simp [rawWeight,List.map_reverse]

private theorem rawProduct_reverse (g : Graph V A) (ls : List V) :
    rawProduct g ls.reverse = rawProduct g ls := by simp [rawProduct,List.map_reverse]

private theorem touched_below (g : Graph V A) (pre rs : List V) :
    rawWeight g pre + touched g pre ≤ cost g (pre++rs) :=
  cost_mono g (List.sublist_append_left pre rs)

private theorem enough_mono {B B' r t C : Nat} (b : B ≤ B') (h : enoughOnes B r t C = true) :
    enoughOnes B' r t C = true := by
  apply (enoughOnes_spec _ _ _ _).2
  have base := (enoughOnes_spec _ _ _ _).1 h
  have lo := (Nat.le_log2 (n:=B'+1) (by omega)).mpr (Nat.le_trans
      (Nat.log2_self_le (n:=B+1) (by omega)) (by omega : B+1 ≤ B'+1))
  rw [Nat.shiftLeft_eq] at base ⊢
  exact Nat.lt_of_lt_of_le base (Nat.mul_le_mul_right _ lo)

private theorem complete_prefix {g : Graph V A} {light heavy rs : List V} {C M : Nat}
    (ratio : Ratio) (rcap : residualCount g rs ≤ M) (hz : cost g rs=0)
    (two : ∀ v ∈ light, number (g.touches v) g.anchors ≤ 2)
    (cap : ratio.bottom * rawProduct g heavy ≤ ratio.top * 2^rawWeight g heavy)
    (allNodes : ((heavy++light.reverse)++rs).Nodup)
    (pos : 0 < light.length+heavy.length)
    (cuts : ProperCuts g light heavy rs C)
    (en : 2^(C+cost g ((heavy++light.reverse)++rs)) ≤ tightMass g ((heavy++light.reverse)++rs))
    (hi : tightMass g ((heavy++light.reverse)++rs) < 2^(C+cost g ((heavy++light.reverse)++rs))
       + 2^(C+cost g ((heavy++light.reverse)++rs)))
    (viol : 2^(heavy.length+light.length+rs.length) <
       population (tightMass g ((heavy++light.reverse)++rs))*2^C)
    (todo pre : List V) (split : light=pre.reverse++todo) (chosen : List (Nat×Nat))
    (d U prev : Nat)
    (prec : cost g (pre++rs) = rawWeight g pre+d)
    (upper : tightMass g (pre++rs) ≤ U)
    (before : pre≠[] → prev=C+cost g (pre.tail++rs)) :
    ⟨rs.length,C,chosen.reverse++placements g (pre++rs) todo⟩ ∈
      anchorSearch rs.length C M (rawProduct g light) (rawWeight g light) ratio
        (todo.map g.raw) chosen pre.length (rawWeight g pre) (rawProduct g pre) d U prev := by
  induction todo generalizing pre chosen d U prev with
  | nil =>
    have shape : light.reverse = pre := by simp [split]
    have full : (heavy++light.reverse)++rs = heavy++(pre++rs) := by rw [shape,List.append_assoc]
    have len : light.length=pre.length := by rw [split]; simp
    have lexp : C+rawWeight g pre+d = C+cost g (pre++rs) := by rw [prec]; omega
    let scaled := 2^(C+cost g (pre++rs))
    have actual : 2^(heavy.length+pre.length+rs.length) < population (tightMass g (heavy++(pre++rs)))*2^C := by
      simpa only [full,len] using viol
    have e := enoughOnes_of_violation g heavy pre rs hz rcap actual
    have le := touched_below g pre rs
    rw [prec] at le
    have lp : 2^(touched g pre) ≤ 2^d := Nat.pow_le_pow_right (by decide) (by omega)
    have ee : enoughOnes (M*rawProduct g pre <<< d) rs.length pre.length C = true := by
      apply enough_mono _ e
      rw [Nat.shiftLeft_eq]
      unfold rawProduct
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left
        (M*(pre.map (fun v => 2^g.raw v+1)).prod) lp
    have cont := continuation_needed g heavy [] (pre++rs) ratio (by simpa [full] using allNodes)
      (by simpa [full] using en) upper cap
    have mass : ¬ U*ratio.top < scaled*ratio.bottom := by
      simpa [scaled,rawWeight,rawProduct] using Nat.not_lt.mpr cont
    have safe : ¬ ((6 ≤ C+cost g (pre++rs) ∧ (C+cost g (pre++rs))*2^C ≤ 2^(rs.length+pre.length+1)) ∧
      (pre.length=0 ∨ U<scaled ∨ (1+(U-scaled+1).log2)*2^C ≤ 2^(rs.length+pre.length) ∨
        prev*2^C ≤ 2^(rs.length+pre.length))) := by
      rintro ⟨seed,danger⟩
      by_cases present : heavy = []
      · subst heavy
        have non : pre ≠ [] := by intro h; simp [h,len] at pos
        have sc : scaled ≤ tightMass g (pre++rs) := by simpa [scaled,shape] using en
        have sc2 : tightMass g (pre++rs) < scaled+scaled := by simpa [scaled,shape] using hi
        have bad : 2^(rs.length+pre.length) < population (tightMass g (pre++rs))*2^C := by
          simpa [Nat.add_comm] using actual
        rcases danger with d0 | d1 | d2 | d3
        · exact non (List.length_eq_zero_iff.mp d0)
        · omega
        · have capBits := endpoint_excess sc upper sc2
          exact (Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_right _ capBits) d2)) bad
        · cases pre with
          | nil => contradiction
          | cons v vs =>
            have precut := cuts.below vs [v] (by simpa using split) (.inr (by simp))
            have freshV : v ∉ vs++rs := (List.nodup_cons.mp (by simpa only [List.nil_append,shape,List.cons_append] using allNodes)).1
            have last := terminal_graph g freshV precut sc sc2
            rw [before non] at d3
            exact (Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_right _ last) d3)) bad
      · exact cuts.noSeed pre [] split (.inl present) seed
    simp only [Nat.shiftLeft_eq] at ee
    rw [List.map_nil,anchorSearch]
    simp only [pow2,Nat.shiftLeft_eq,Nat.one_mul,ee,Bool.not_true,Bool.and_false,
      Bool.false_eq_true,if_false,lexp,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,or_assoc,
      ←show 2^(C+cost g (pre++rs))=scaled from rfl] at *
    simp_all only [placements,List.append_nil,List.mem_singleton,ite_false]
  | cons v todo ih =>
    let av := pre++rs
    let b := fresh g v av
    let scaled := 2^(C+cost g av)
    have more : heavy≠[] ∨ v::todo ≠ [] := .inr (by simp)
    have proper := cuts.below pre (v::todo) split more
    have noSeed := cuts.noSeed pre (v::todo) split more
    have lexp : C+rawWeight g pre+d = C+cost g av := by dsimp [av]; rw [prec]; omega
    have shape : (heavy++light.reverse)++rs = (heavy++(v::todo).reverse)++av := by
      simp [split,av,List.append_assoc]
    have len : light.length=pre.length+(v::todo).length := by rw [split]; simp
    have actual : 2^((heavy++(v::todo).reverse).length+pre.length+rs.length) <
        population (tightMass g ((heavy++(v::todo).reverse)++(pre++rs)))*2^C := by
      simpa [shape,len,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,av] using viol
    have e := enoughOnes_of_violation g (heavy++(v::todo).reverse) pre rs hz rcap actual
    have le := touched_below g pre rs
    rw [prec] at le
    have lp : 2^(touched g pre) ≤ 2^d := Nat.pow_le_pow_right (by decide) (by omega)
    have ee : enoughOnes (M*rawProduct g pre <<< d) rs.length pre.length C = true := by
      apply enough_mono _ e
      rw [Nat.shiftLeft_eq]
      unfold rawProduct
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left
        (M*(pre.map (fun u => 2^g.raw u+1)).prod) lp
    have cont := continuation_needed g heavy (v::todo).reverse av ratio (shape ▸ allNodes) (shape ▸ en) upper cap
    rw [rawWeight_reverse,rawProduct_reverse] at cont
    have prod : rawProduct g light = rawProduct g pre * rawProduct g (v::todo) := by
      simp [rawProduct,split,List.map_reverse]
    have weights : rawWeight g light-rawWeight g pre = rawWeight g (v::todo) := by
      simp [rawWeight,split,List.map_reverse]
    have mass : ¬ U*rawProduct g light*ratio.top <
        (scaled*2^(rawWeight g light-rawWeight g pre)*rawProduct g pre)*ratio.bottom := by
      apply Nat.not_lt.mpr
      rw [prod,weights]
      simpa only [scaled,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
        Nat.mul_le_mul_right (rawProduct g pre) cont
    have nextSplit : light = (v::pre).reverse ++ todo := by simpa [List.append_assoc] using split
    have nodePerm : ((heavy++light.reverse)++rs) = (heavy++todo.reverse)++(v::av) := by
      simp [nextSplit,av,List.append_assoc]
    have nd : (v::av).Nodup := (List.nodup_append.mp (nodePerm ▸ allNodes)).2.1
    have vn : v ∉ av := (List.nodup_cons.mp nd).1
    have beta : b ≤ 2 := by
      have hm := number_mono (p:=fun a => g.touches v a ∧ ¬hit g av a) (q:=g.touches v)
        (fun _ hh => hh.1) g.anchors
      exact Nat.le_trans hm (two v (by simp [split]))
    have bm : b ∈ [0,1,2] := by simp; omega
    let nextU := min U (scaled-1)*(2^(g.raw v+b)+1)
    have nextPrec : cost g ((v::pre)++rs)=rawWeight g (v::pre)+(d+b) := by
      change cost g (v::av)=_
      rw [cost_cons]
      dsimp [rawWeight,b,av] at *; simp only [List.map_cons,List.sum_cons] at *; omega
    have ctrl := ih (v::pre) nextSplit ((g.raw v,b)::chosen) (d+b) nextU (C+cost g av)
      nextPrec (clipped_step g vn upper proper) (by simp [av])
    have has : KS.Marked.Trace.mk rs.length C (chosen.reverse++placements g av (v::todo)) ∈
        [0,1,2].flatMap (fun β => anchorSearch rs.length C M (rawProduct g light) (rawWeight g light)
          ratio (todo.map g.raw) ((g.raw v,β)::chosen) (pre.length+1) (rawWeight g pre+g.raw v)
            (rawProduct g pre*(2^g.raw v+1)) (d+β) (min U (scaled-1)*(2^(g.raw v+β)+1)) (C+cost g av)) := by
      apply List.mem_flatMap.mpr
      refine ⟨b,bm,?_⟩
      simpa only [List.reverse_cons,List.append_assoc,List.nil_append,List.length_cons,List.cons_append,
        rawWeight,rawProduct,List.map_cons,List.sum_cons,List.prod_cons,Nat.add_comm (g.raw v),
        Nat.mul_comm (2^g.raw v+1),placements,av,b,nextU] using ctrl
    simp only [Nat.shiftLeft_eq] at ee
    rw [List.map_cons,anchorSearch]
    simpa only [ee,Bool.not_true,Bool.and_false,Bool.false_eq_true,if_false,lexp,pow2,Nat.one_shiftLeft,
      Nat.shiftLeft_eq,Nat.one_mul,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,noSeed,mass,
      false_or,or_false,scaled,av] using has

/-- Every such actual light placement survives the complete anchor search, from
its real zero-vertex root. The hypotheses hold the actual graph and admissible
heavy tail fixed at every step; there is no assumption of checker membership. -/
theorem anchor_search_admits (g : Graph V A) (light heavy rs : List V) {C M : Nat}
    (mem : (rs.length,C) ∈ bins)
    (rcap : residualCount g rs ≤ M) (hz : cost g rs=0)
    (free : ∀ x ∈ rs, ∀ y ∈ rs, ¬g.rules.requires x y)
    (two : ∀ v ∈ light, number (g.touches v) g.anchors ≤ 2)
    (heavyRanks : ∀ i (hi : i<(heavy.map g.raw).length),
      max 8 (rankBound rs.length C (light.length+i+1)) ≤ (heavy.map g.raw)[i])
    (allNodes : ((heavy++light.reverse)++rs).Nodup)
    (pos : 0 < light.length+heavy.length)
    (cuts : ProperCuts g light heavy rs C)
    (en : 2^(C+cost g ((heavy++light.reverse)++rs)) ≤ tightMass g ((heavy++light.reverse)++rs))
    (hi : tightMass g ((heavy++light.reverse)++rs) < 2^(C+cost g ((heavy++light.reverse)++rs))
       + 2^(C+cost g ((heavy++light.reverse)++rs)))
    (viol : 2^(heavy.length+light.length+rs.length) <
       population (tightMass g ((heavy++light.reverse)++rs))*2^C) :
    ⟨rs.length,C,placements g rs light⟩ ∈ anchorSearch rs.length C M
      (rawProduct g light) (rawWeight g light) (tailBound rs.length C light.length)
      (light.map g.raw) [] 0 0 1 0 M C := by
  have cap := KS.HeavyRanks.heavy_continuation_bound mem light.length (heavy.map g.raw) heavyRanks
  simp only [List.map_map,Function.comp_def] at cap
  have initial : tightMass g rs ≤ M := by rw [←residualCount_mass g rs hz free]; exact rcap
  have cert := complete_prefix (g:=g) (light:=light) (heavy:=heavy) (rs:=rs)
    (tailBound rs.length C light.length) rcap hz two cap allNodes pos cuts en hi viol
    light [] (by simp) [] 0 M C (by simp [hz,rawWeight]) (by simpa using initial) (by simp)
  simpa [rawWeight,rawProduct] using cert

end
end KS.AnchorAdmission