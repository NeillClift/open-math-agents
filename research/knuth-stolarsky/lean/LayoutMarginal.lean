import MarkedLayoutStep
import Simplicial

/-! Summing out labelled independent zero anchors in a weighted
graph. For every available vertex list, an untouched anchor has two choices
and a touched anchor has one. Shared anchor payments are counted once. -/
namespace KS.LayoutMarginal
open KS.PrefixMass KS.DeletionLinks KS.LayoutTerms KS.LayoutMass KS.Simplicial
noncomputable section
open Classical

def integrated (r : Rules V) (w : V → Nat) (as : List V) (touch : V → V → Prop) : Graph V V :=
  ⟨r,w,as,touch⟩

private theorem bounded (p : V → Prop) (as : List V) : number p as ≤ as.length := by
  induction as with
  | nil => simp [number]
  | cons a as ih => simp only [number,List.length_cons]; split <;> omega

private theorem avoiding (p : V → Prop) (as : List V) :
    ((choices as).filter (fun z => decide (∀ a∈z, ¬p a))).length =
    2^(as.length-number p as) := by
  induction as with
  | nil => simp [choices,number]
  | cons a as ih =>
    simp only [choices,List.filter_append,List.filter_map,List.length_append,List.length_map,
      List.length_cons,number]
    by_cases h : p a
    · have empty : (choices as).filter ((fun z => decide (∀ a∈z, ¬p a)) ∘ (a::·)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro z hz
        simp [h]
      rw [empty,ih,if_pos h]
      simp only [List.length_nil,Nat.add_zero]; congr 1; omega
    · have same : (choices as).filter ((fun z => decide (∀ a∈z, ¬p a)) ∘ (a::·)) =
          (choices as).filter (fun z => decide (∀ a∈z, ¬p a)) := by
        apply List.filter_congr; intro z _
        simp [h]
      rw [same,ih,if_neg h,Nat.zero_add,show as.length+1-number p as = as.length-number p as+1 by
        have := bounded p as; omega,Nat.pow_succ]
      omega

private theorem anchor_count (r : Rules V) (w : V → Nat) (as s : List V)
    (touch : V → V → Prop) (ind : Independent (ordinary r w) as)
    (inc : ∀ x ∈ s, ∀ a ∈ as, touch x a ↔ r.conflict x a) :
    compatibleCount (ordinary r w) as s =
      2^(as.length-number (hit (integrated r w as touch) s) as) := by
  have all_ : families (ordinary r w) as = choices as := by
    unfold families
    apply List.filter_eq_self.mpr
    intro z hz
    have sub := sublist_of_choice hz
    exact decide_eq_true (show Independent (ordinary r w) z from fun _ hx _ hy => ind _ (sub.mem hx) _ (sub.mem hy))
  unfold compatibleCount
  rw [all_,←avoiding]
  apply congrArg List.length
  apply List.filter_congr; intro z hz
  apply decide_eq_decide.mpr
  have sub := sublist_of_choice hz
  exact ⟨fun yes a ha ⟨x,hx,xa⟩ => yes x hx a ha ((inc _ hx _ (sub.mem ha)).mp xa),
    fun no x hx a ha xa => no a ha ⟨x,hx,(inc _ hx _ (sub.mem ha)).mpr xa⟩⟩

private theorem zero_ordinary (r : Rules V) (w : V → Nat) (as : List V) (zero : ∀ a∈as, w a=0) :
    cost (ordinary r w) as=0 := by
  simp only [ordinary,cost,number,Nat.add_zero]
  induction as with
  | nil => rfl
  | cons a as ih => simp [zero a (by simp),ih (fun x hx => zero _ (by simp [hx]))]

private theorem filter_sum (xs : List X) (p : X → Prop) [DecidablePred p] (f : X → Nat) :
    ((xs.filter (fun x => decide (p x))).map f).sum = (xs.map (fun x => if p x then f x else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : p x <;> simp [h,ih]

private theorem integrated_sum (r : Rules V) (w : V → Nat) (as av : List V) (touch : V → V → Prop)
    (e : Nat) :
    mass (integrated r w as touch) e av = ((KS.MarkedLayoutStep.markedFamilies (ordinary r w) av).map
      (fun s => 2^(e-cost (integrated r w as touch) s))).sum := by
  rw [KS.MarkedLayoutStep.markedFamilies,filter_sum]; unfold mass
  rfl

private theorem scale_sum (xs : List X) (f : X → Nat) (k : Nat) :
    (xs.map (fun x => k*f x)).sum = k*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.mul_add]

/-- On a shared sufficiently fine dyadic scale, summing out every labelled
zero anchor divides the mass by exactly two per anchor. The incidence test
only needs to be correct on the available/anchor pairs. -/
theorem marginal_marked (r : Rules V) (w : V → Nat) (as av : List V) (touch : V → V → Prop)
    (e : Nat) (fits : cost (integrated r w as touch) av ≤ e)
    (zero : ∀ a∈as, w a=0) (ind : Independent (ordinary r w) as)
    (inc : ∀ x ∈ av, ∀ a ∈ as, touch x a ↔ r.conflict x a)
    (silent : KS.MarkedLayoutStep.SilentResidual (ordinary r w) av as) :
    mass (ordinary r w) e (av++as) = 2^as.length * mass (integrated r w as touch) e av := by
  rw [KS.MarkedLayoutStep.mass_decomposes (ordinary r w) av as e (zero_ordinary r w as zero) silent,
      integrated_sum r w as av touch e,
      ←scale_sum]
  apply congrArg List.sum; apply List.map_congr_left; intro s hs
  have sub := sublist_of_choice (List.mem_filter.mp hs).1
  rw [anchor_count r w as s touch ind (fun x hx => inc x (sub.mem hx)),←Nat.pow_add,←Nat.pow_add]
  congr 1
  have enough := Nat.le_trans (cost_mono (integrated r w as touch) sub) fits
  have b := bounded (hit (integrated r w as touch) s) as
  simp only [integrated,ordinary,cost,number,Nat.add_zero] at enough b ⊢
  omega

/-- On each graph's own integral grid the surviving factor counts only
anchors that are untouched by the whole available set. In particular the
two numerators have identical binary population for every subfamily. -/
theorem marginal_tight_marked (r : Rules V) (w : V → Nat) (as av : List V) (touch : V → V → Prop)
    (zero : ∀ a∈as, w a=0) (ind : Independent (ordinary r w) as)
    (inc : ∀ x ∈ av, ∀ a ∈ as, touch x a ↔ r.conflict x a)
    (silent : KS.MarkedLayoutStep.SilentResidual (ordinary r w) av as) :
    tightMass (ordinary r w) (av++as) =
      2^(as.length-number (hit (integrated r w as touch) av) as) * tightMass (integrated r w as touch) av := by
  let natural := ordinary r w
  let g := integrated r w as touch
  let h := number (hit g av) as
  have raw : cost natural (av++as) = (av.map w).sum := by
    have z := zero_ordinary r w as zero
    simpa [natural,ordinary,cost,number] using (show (av.map w).sum + (as.map w).sum =
      (av.map w).sum from by simpa [ordinary,cost,number] using congrArg ((av.map w).sum + ·) z)
  have lattice : cost natural (av++as)+h=cost g av := by rw [raw]; rfl
  have exact_ := marginal_marked r w as av touch (cost g av) (Nat.le_refl _) zero ind inc silent
  have scale := mass_scale natural (av++as) (B:=cost natural (av++as)) h (Nat.le_refl _)
  rw [lattice] at scale
  change mass natural (cost g av) (av++as) = 2^as.length*tightMass g av at exact_
  rw [scale] at exact_; change tightMass natural (av++as)*2^h = _ at exact_
  have hbound : h ≤ as.length := bounded _ _
  have eq : 2^as.length = 2^(as.length-h)*2^h := by rw [←Nat.pow_add]; congr 1; omega
  rw [eq] at exact_
  apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos h)
  calc
    _ = (2^(as.length-h)*2^h)*tightMass g av := exact_
    _ = _ := by ac_rfl

theorem marginal_population_marked (r : Rules V) (w : V → Nat) (as av : List V) (touch : V → V → Prop)
    (zero : ∀ a∈as, w a=0) (ind : Independent (ordinary r w) as)
    (inc : ∀ x ∈ av, ∀ a ∈ as, touch x a ↔ r.conflict x a)
    (silent : KS.MarkedLayoutStep.SilentResidual (ordinary r w) av as) :
    Propagation.population (tightMass (ordinary r w) (av++as)) =
      Propagation.population (tightMass (integrated r w as touch) av) := by
  rw [marginal_tight_marked r w as av touch zero ind inc silent,Propagation.population_scale]

private theorem common_threshold (r : Rules V) (w : V → Nat) (as av : List V) (touch : V → V → Prop)
    (zero : ∀ a∈as, w a=0) (c : Nat) :
    2^(cost (ordinary r w) (av++as)+as.length+c) =
      2^(as.length-number (hit (integrated r w as touch) av) as) * 2^(cost (integrated r w as touch) av+c) := by
  have z := zero_ordinary r w as zero
  have b := bounded (hit (integrated r w as touch) av) as
  rw [←Nat.pow_add]; congr 1
  simp only [ordinary,integrated,cost,number,List.map_append,List.sum_append,Nat.add_zero] at b z ⊢
  omega

/-- A single threshold comparison transfers on every proper subfamily, with
its own tight scale. This statement also transfers strict non-entry by
negating the equivalence. -/
theorem binade_enters_iff_marked (r : Rules V) (w : V → Nat) (as av : List V) (touch : V → V → Prop)
    (zero : ∀ a∈as, w a=0) (ind : Independent (ordinary r w) as)
    (inc : ∀ x ∈ av, ∀ a ∈ as, touch x a ↔ r.conflict x a)
    (silent : KS.MarkedLayoutStep.SilentResidual (ordinary r w) av as) (c : Nat) :
    2^(cost (ordinary r w) (av++as)+as.length+c) ≤ tightMass (ordinary r w) (av++as) ↔
    2^(cost (integrated r w as touch) av+c) ≤ tightMass (integrated r w as touch) av := by
  rw [common_threshold r w as av touch zero c,marginal_tight_marked r w as av touch zero ind inc silent]
  exact Nat.mul_le_mul_left_iff (Nat.two_pow_pos _)

private theorem unit_mass (g : Graph V A) (av : List V) :
    2^(cost g av) ≤ tightMass g av := by
  have mem : [] ∈ choices av := by
    induction av with
    | nil => simp [choices]
    | cons x xs ih => exact List.mem_append_left _ ih
  have h (as : List A) : number (hit g []) as = 0 := by
    induction as with
    | nil => rfl
    | cons a as ih => simp [number,hit,ih]
  have empty : term g (cost g av) av [] = 2^(cost g av) := by
    simp [term,relaxed,Propagation.units,cost,h]
  have one : 2^(cost g av) ∈ (choices av).map (term g (cost g av) av) := List.mem_map.mpr ⟨[],mem,empty⟩
  have bound (xs : List Nat) {n : Nat} (hn : n∈xs) : n≤xs.sum := by
    induction xs with
    | nil => simp at hn
    | cons x xs ih =>
      rcases List.mem_cons.mp hn with rfl | h
      · simp
      · have := ih h; simp; omega
  exact bound _ one

/-- The original binade parameter splits as one per anchor plus a
nonnegative normalized binade. Both the upper and lower endpoints, and
the strict population violation, transfer to the reduced graph. -/
theorem violation_descends_marked (r : Rules V) (w : V → Nat) (as av : List V) (touch : V → V → Prop)
    (zero : ∀ a∈as, w a=0) (ind : Independent (ordinary r w) as)
    (inc : ∀ x ∈ av, ∀ a ∈ as, touch x a ↔ r.conflict x a)
    (silent : KS.MarkedLayoutStep.SilentResidual (ordinary r w) av as)
    (d : Nat) (lo : 2^(cost (ordinary r w) (av++as)+d) ≤ tightMass (ordinary r w) (av++as))
    (hi : tightMass (ordinary r w) (av++as) < 2^(cost (ordinary r w) (av++as)+d+1))
    (viol : 2^(av.length+as.length) < Propagation.population (tightMass (ordinary r w) (av++as))*2^d) :
    ∃ c, d=as.length+c ∧ 2^(cost (integrated r w as touch) av+c) ≤ tightMass (integrated r w as touch) av ∧
      tightMass (integrated r w as touch) av < 2^(cost (integrated r w as touch) av+c+1) ∧
      2^av.length < Propagation.population (tightMass (integrated r w as touch) av)*2^c := by
  let g := integrated r w as touch
  have compare := binade_enters_iff_marked r w as av touch zero ind inc silent
  have base := (compare 0).mpr (by simpa using unit_mass g av)
  have room : as.length ≤ d := by
    apply Classical.byContradiction; intro lack
    have e : cost (ordinary r w) (av++as)+d+1 ≤ cost (ordinary r w) (av++as)+as.length+0 := by omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) e
    omega
  let c := d-as.length
  have eq : d=as.length+c := by dsimp [c]; omega
  refine ⟨c,eq,(compare c).mp (by simpa only [eq,Nat.add_assoc] using lo),?_,?_⟩
  · apply Nat.lt_of_not_ge
    intro crosses
    have := (compare (c+1)).mpr (by simpa only [Nat.add_assoc] using crosses)
    rw [eq] at hi
    simp only [Nat.add_assoc] at hi this; omega
  · rw [Nat.pow_add,eq,Nat.pow_add,marginal_population_marked r w as av touch zero ind inc silent] at viol
    apply Nat.lt_of_mul_lt_mul_right (a:=2^as.length)
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using viol

/-- The ordinary specializations retain their original public signatures. -/
private theorem silent_of_free (r : Rules V) (w : V → Nat) (av as : List V)
    (h : ∀ x∈av++as, ∀ y∈av++as, ¬r.requires x y) :
    KS.MarkedLayoutStep.SilentResidual (ordinary r w) av as := by
  intro x hx y hy
  exact ⟨h x (List.mem_append_right _ hx) y hy, h y hy x (List.mem_append_right _ hx)⟩

theorem marginal (r : Rules V) (w : V → Nat) (as av : List V) (touch : V → V → Prop)
    (e : Nat) (fits : cost (integrated r w as touch) av ≤ e)
    (zero : ∀ a∈as, w a=0) (ind : Independent (ordinary r w) as)
    (inc : ∀ x ∈ av, ∀ a ∈ as, touch x a ↔ r.conflict x a)
    (free : ∀ x∈av++as, ∀ y∈av++as, ¬r.requires x y) :
    mass (ordinary r w) e (av++as) = 2^as.length * mass (integrated r w as touch) e av :=
  marginal_marked r w as av touch e fits zero ind inc (silent_of_free r w av as free)

theorem marginal_tight (r : Rules V) (w : V → Nat) (as av : List V) (touch : V → V → Prop)
    (zero : ∀ a∈as, w a=0) (ind : Independent (ordinary r w) as)
    (inc : ∀ x ∈ av, ∀ a ∈ as, touch x a ↔ r.conflict x a)
    (free : ∀ x∈av++as, ∀ y∈av++as, ¬r.requires x y) :
    tightMass (ordinary r w) (av++as) =
      2^(as.length-number (hit (integrated r w as touch) av) as) * tightMass (integrated r w as touch) av :=
  marginal_tight_marked r w as av touch zero ind inc (silent_of_free r w av as free)

theorem marginal_population (r : Rules V) (w : V → Nat) (as av : List V) (touch : V → V → Prop)
    (zero : ∀ a∈as, w a=0) (ind : Independent (ordinary r w) as)
    (inc : ∀ x ∈ av, ∀ a ∈ as, touch x a ↔ r.conflict x a)
    (free : ∀ x∈av++as, ∀ y∈av++as, ¬r.requires x y) :
    Propagation.population (tightMass (ordinary r w) (av++as)) =
      Propagation.population (tightMass (integrated r w as touch) av) :=
  marginal_population_marked r w as av touch zero ind inc (silent_of_free r w av as free)

theorem binade_enters_iff (r : Rules V) (w : V → Nat) (as av : List V) (touch : V → V → Prop)
    (zero : ∀ a∈as, w a=0) (ind : Independent (ordinary r w) as)
    (inc : ∀ x ∈ av, ∀ a ∈ as, touch x a ↔ r.conflict x a)
    (free : ∀ x∈av++as, ∀ y∈av++as, ¬r.requires x y) (c : Nat) :
    2^(cost (ordinary r w) (av++as)+as.length+c) ≤ tightMass (ordinary r w) (av++as) ↔
    2^(cost (integrated r w as touch) av+c) ≤ tightMass (integrated r w as touch) av :=
  binade_enters_iff_marked r w as av touch zero ind inc (silent_of_free r w av as free) c

theorem violation_descends (r : Rules V) (w : V → Nat) (as av : List V) (touch : V → V → Prop)
    (zero : ∀ a∈as, w a=0) (ind : Independent (ordinary r w) as)
    (inc : ∀ x ∈ av, ∀ a ∈ as, touch x a ↔ r.conflict x a)
    (free : ∀ x∈av++as, ∀ y∈av++as, ¬r.requires x y)
    (d : Nat) (lo : 2^(cost (ordinary r w) (av++as)+d) ≤ tightMass (ordinary r w) (av++as))
    (hi : tightMass (ordinary r w) (av++as) < 2^(cost (ordinary r w) (av++as)+d+1))
    (viol : 2^(av.length+as.length) < Propagation.population (tightMass (ordinary r w) (av++as))*2^d) :
    ∃ c, d=as.length+c ∧ 2^(cost (integrated r w as touch) av+c) ≤ tightMass (integrated r w as touch) av ∧
      tightMass (integrated r w as touch) av < 2^(cost (integrated r w as touch) av+c+1) ∧
      2^av.length < Propagation.population (tightMass (integrated r w as touch) av)*2^c :=
  violation_descends_marked r w as av touch zero ind inc (silent_of_free r w av as free) d lo hi viol

end
end KS.LayoutMarginal
