import StarPaths
import Simplicial
import LayoutTerms
import Endpoint
import OrdinaryInterval
import Mathlib.Data.List.Sort

/-! An actual star-chain construction as a finite ordinary weighted interval
graph. Jumps occupy the closed interval from the minor parent to the addition
gate, including the gate itself. -/
namespace KS.StarInterval
open KS.StarPaths KS.PortGeometry
noncomputable section
open Classical

/-- Gate labels are in reverse chronological order, as in the path expansion. -/
def gates (p : Parents) : Nat → List Nat
  | 0 => []
  | i+1 => if (p i).val = i then gates p i else i::gates p i

theorem mem_gates (p : Parents) (n j : Nat) : j ∈ gates p n ↔ j<n ∧ (p j).val<j := by
  induction n with
  | zero => simp [gates]
  | succ n ih =>
    have le := (p n).isLt
    by_cases eq : (p n).val=n
    · simp only [gates,eq,if_true,ih]
      constructor
      · omega
      · rintro ⟨h,h'⟩
        have ne : j≠n := by rintro rfl; omega
        omega
    · simp only [gates,eq,if_false,List.mem_cons,ih]
      constructor
      · rintro (rfl | h)
        · omega
        · omega
      · intro h
        by_cases same : j=n <;> omega

theorem descending (p : Parents) (n : Nat) : (gates p n).Pairwise (· > ·) := by
  induction n with
  | zero => simp [gates]
  | succ i ih =>
    simp only [gates]
    split
    · exact ih
    · exact List.pairwise_cons.mpr ⟨fun j h => ((mem_gates p i j).mp h).1,ih⟩

theorem count (p : Parents) (n : Nat) : (gates p n).length + doubles p n=n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    by_cases h : (p i).val=i <;> simp [gates,doubles,h] <;> omega

/-- Give the very same gates a finite ambient vertex type. -/
def vertices (p : Parents) (n : Nat) : List (Fin n) :=
  (gates p n).attach.map fun v => ⟨v.val,((mem_gates _ _ _).mp v.property).1⟩

@[simp] theorem labels (p : Parents) (n : Nat) :
    (vertices p n).map Fin.val=gates p n := by simp [vertices,List.map_map,Function.comp_def]

@[simp] theorem vertex_count (p : Parents) (n : Nat) :
    (vertices p n).length + doubles p n=n := by simpa [vertices] using count p n

theorem unique (p : Parents) (n : Nat) : (vertices p n).Nodup := by
  apply List.Nodup.of_map (f:=Fin.val)
  rw [labels]
  exact (descending p n).imp (fun h => Nat.ne_of_gt h)

def interval (p : Parents) {n : Nat} (i : Fin n) : Unit × Interval :=
  ((),⟨(p i.val).val,i.val, by have := (p i.val).isLt; omega⟩)

def weight (p : Parents) {n : Nat} (i : Fin n) : Nat :=
  doubles p (i.val+1)-doubles p (p i.val).val

def rules (p : Parents) (n : Nat) : KS.DeletionLinks.Rules (Fin n) where
  conflict x y := x≠y ∧ meet (interval p x).2 (interval p y).2
  symmetric := fun _ _ h => ⟨Ne.symm h.1,(meet_comm _ _).mp h.2⟩
  irreflexive := fun _ h => h.1 rfl
  requires _ _ := False

def graph (p : Parents) (n : Nat) := KS.Simplicial.ordinary (rules p n) (weight p)

theorem edges (p : Parents) (n : Nat) (x y : Fin n) (ne : x≠y) :
    (rules p n).conflict x y ↔ locatedMeet (interval p x) (interval p y) := by
  simp [rules,locatedMeet,interval,ne]

theorem selected_cost (p : Parents) {n : Nat} (s : List (Fin n)) :
    KS.PrefixMass.cost (graph p n) s = loss p (s.map Fin.val) := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    change weight p x+(s.map (weight p)).sum+0=_
    change (s.map (weight p)).sum+0=_ at ih
    simp only [Nat.add_zero] at ih
    simp [weight,loss,ih]

private theorem choice_iff {V : Type} {s av : List V} :
    s ∈ KS.PrefixMass.choices av ↔ s.Sublist av := by
  refine ⟨KS.PrefixMass.sublist_of_choice,?_⟩
  intro h
  induction h with
  | slnil => simp [KS.PrefixMass.choices]
  | cons x _ ih => simp [KS.PrefixMass.choices,ih]
  | cons_cons x _ ih => simp [KS.PrefixMass.choices,ih]

private theorem choices_unique {V : Type} {av : List V} (nd : av.Nodup) :
    (KS.PrefixMass.choices av).Nodup := by
  induction av with
  | nil => simp [KS.PrefixMass.choices]
  | cons v vs ih =>
    obtain ⟨hn,hns⟩ := List.nodup_cons.mp nd
    rw [KS.PrefixMass.choices,List.nodup_append]
    refine ⟨ih hns,List.Nodup.map (fun {_ _} eq => (List.cons.inj eq).2) (ih hns),?_⟩
    rintro s hs t ht rfl
    obtain ⟨rest,_,rfl⟩ := List.mem_map.mp ht
    exact hn ((KS.PrefixMass.sublist_of_choice hs).mem (by simp))

private theorem independent_iff (p : Parents) {n : Nat} (s : List (Fin n))
    (desc : s.Pairwise (fun i j => j.val<i.val)) :
    KS.LayoutTerms.Independent (graph p n) s ↔ s.Pairwise (fun i j => j.val < (p i.val).val) := by
  induction s with
  | nil => simp [KS.LayoutTerms.Independent]
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp desc
    rw [KS.LayoutTerms.independent_cons,List.pairwise_cons,ih rest]
    have contact (y) (hy : y∈xs) : ¬(graph p n).rules.conflict x y ↔ y.val < (p x.val).val := by
      have older := first y hy
      have lower := (p y.val).isLt
      have ne : x≠y := by rintro rfl; omega
      change ¬(x≠y ∧ (↑(p x.val).val : Int)≤↑y.val ∧ (↑(p y.val).val : Int)≤↑x.val) ↔ _
      omega
    exact ⟨fun h => ⟨fun y hy => (contact y hy).mp (h.2 y hy),h.1⟩,
      fun h => ⟨h.2,fun y hy => (contact y hy).mpr (h.1 y hy)⟩⟩

/-- A physical compatible family is represented once by the graph checker,
in the same decreasing gate order. The two enumeration algorithms may visit
the different selections in a different order. -/
theorem family_perm (p : Parents) (n : Nat) :
    ((KS.LayoutTerms.families (graph p n) (vertices p n)).map (List.map Fin.val)).Perm
      (StarPaths.families p n) := by
  have uniq : (KS.LayoutTerms.families (graph p n) (vertices p n)).Nodup :=
    (choices_unique (unique p n)).filter _
  apply (List.perm_ext_iff_of_nodup
    (uniq.map (List.map_injective_iff.mpr Fin.val_injective)) (families_nodup p n)).mpr
  intro s
  rw [List.mem_map,StarPaths.mem_families,compatible_iff]
  constructor
  · rintro ⟨sel,hs,rfl⟩
    obtain ⟨h,yes⟩ := List.mem_filter.mp hs
    have sub := KS.PrefixMass.sublist_of_choice h
    have ss := sub.map Fin.val
    rw [labels] at ss
    exact ⟨fun i hi => (mem_gates p n i).mp (ss.mem hi),List.pairwise_map.mpr
      ((independent_iff p sel (List.pairwise_map.mp (List.Pairwise.sublist ss (descending p n)))).mp
          (of_decide_eq_true yes))⟩
  · rintro ⟨mem,order⟩
    have dec : s.Pairwise (fun a b => b<a) :=
      order.imp (fun {a b} h => by have := (p a).isLt; omega)
    have sub : s.Sublist (gates p n) := List.sublist_of_subperm_of_pairwise (r:=(· ≥ ·))
      (List.subperm_of_subset (dec.imp (fun h => Nat.ne_of_gt h))
       (fun i hi => (mem_gates p n i).mpr (mem i hi))) (dec.imp (fun h => Nat.le_of_lt h))
       ((descending p n).imp (fun h => Nat.le_of_lt h))
    rw [←labels p n] at sub
    obtain ⟨sel,hsub,rfl⟩ := List.sublist_map_iff.mp sub
    exact ⟨sel,List.mem_filter.mpr ⟨choice_iff.mpr hsub,decide_eq_true
      ((independent_iff p sel (List.pairwise_map.mp dec)).mpr (List.pairwise_map.mp order))⟩,rfl⟩

private theorem kept {X : Type} (xs : List X) (pred : X → Prop) (f : X → Nat) :
    (xs.map (fun x => if pred x then f x else 0)).sum =
      ((xs.filter (fun x => decide (pred x))).map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : pred x <;> simp [h,ih]

private theorem sum_same {xs ys : List Nat} (h : xs.Perm ys) : xs.sum=ys.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

private theorem sumOver_map (f : X → Nat) (s : List X) : sumOver f s=(s.map f).sum := by
  induction s with
  | nil => rfl
  | cons _ _ ih => simp [sumOver,ih]

/-- All scales agree termwise under the correspondence; at the actual
doubling count the right side is the physical endpoint numerator. -/
theorem graph_mass (p : Parents) (n B : Nat) :
    KS.PrefixMass.mass (graph p n) B (vertices p n) =
    ((StarPaths.families p n).map (fun s => 2^(B-loss p s))).sum := by
  let g := graph p n
  let av := vertices p n
  have relaxed (s) : KS.PrefixMass.relaxed g av s ↔ KS.LayoutTerms.Independent g s :=
    ⟨fun h => h.1,fun h => ⟨h,fun _ _ _ _ req => False.elim req⟩⟩
  have term (s) : KS.PrefixMass.term g B av s =
    if KS.LayoutTerms.Independent g s then 2^(B-loss p (s.map Fin.val)) else 0 := by
    simp only [KS.PrefixMass.term,relaxed,KS.Propagation.units,selected_cost,g]
  rw [KS.PrefixMass.mass]
  change ((KS.PrefixMass.choices av).map (KS.PrefixMass.term g B av)).sum=_
  rw [show KS.PrefixMass.term g B av = (fun s => if KS.LayoutTerms.Independent g s then 2^(B-loss p (s.map Fin.val)) else 0) from funext term]
  rw [kept]
  have h := sum_same ((family_perm p n).map (fun s => 2^(B-loss p s)))
  simpa only [List.map_map,Function.comp_def,KS.LayoutTerms.families,g,av] using h

theorem numerator_eq_graph (p : Parents) (n : Nat) :
    numerator p n=KS.PrefixMass.mass (graph p n) (doubles p n) (vertices p n) := by
  rw [graph_mass,numerator,sumOver_map]
  rfl

private theorem scaled_sum {X : Type} (xs : List X) (f : X → Nat) (k : Nat) :
    (xs.map (fun x => f x*k)).sum=(xs.map f).sum*k := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Nat.add_mul,ih]

/-- When intervals overlap the whole-graph cost can exceed the number of
doublings. Unused doublings can reverse the inequality. Cross multiplication
removes any need to order the two denominators. -/
theorem common_scale (p : Parents) (n : Nat) :
    KS.PrefixMass.tightMass (graph p n) (vertices p n)*2^(doubles p n) =
    numerator p n * 2^(KS.PrefixMass.cost (graph p n) (vertices p n)) := by
  let d := doubles p n
  let w := KS.PrefixMass.cost (graph p n) (vertices p n)
  have scale := KS.PrefixMass.mass_scale (graph p n) (vertices p n) d (Nat.le_refl w)
  change KS.PrefixMass.mass (graph p n) (w+d) (vertices p n)=_ at scale
  change KS.PrefixMass.mass (graph p n) w (vertices p n)*2^d=numerator p n*2^w
  rw [←scale,graph_mass,numerator,sumOver_map,←scaled_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  have fit : loss p s ≤ d := loss_le p ((mem_families p n s).mp hs)
  change 2^(w+d-loss p s)=2^(d-loss p s)*2^w
  rw [←Nat.pow_add]; congr 1; omega

private theorem empty_lower (p : Parents) (n : Nat) : 2^(doubles p n) ≤ numerator p n := by
  have empty : [] ∈ StarPaths.families p n := (mem_families p n []).mpr trivial
  have bound (xs : List Nat) (x : Nat) (in_ : x ∈ xs) : x ≤ xs.sum := by
    induction xs with
    | nil => contradiction
    | cons a xs ih =>
      cases List.mem_cons.mp in_ with
      | inl h => simp [h]
      | inr h => exact Nat.le_trans (ih h) (Nat.le_add_left _ _)
  unfold numerator; rw [sumOver_map]
  apply bound
  apply List.mem_map.mpr
  exact ⟨[],empty,by simp [StarPaths.mass,loss]⟩

/-- The population inequality for every labelled star construction, including
nonoptimal ones. The number on the right uses the length of this construction. -/
theorem labelled_population (p : Parents) (a : Nat → Nat) (n : Nat) (h : Realizes p a n) :
    KS.Propagation.population (a n) ≤ 2^(n-(a n).log2) := by
  let d := doubles p n
  let g := graph p n
  let vs := vertices p n
  let w := KS.PrefixMass.cost g vs
  let num := KS.PrefixMass.tightMass g vs
  let N := a n
  have ep : N=numerator p n := endpoint_eq_numerator p a n h
  have avail : 2^d ≤ N := ep ▸ empty_lower p n
  have pos : N≠0 := by have := Nat.two_pow_pos d; omega
  let C := N.log2-d
  have logBound : d ≤ N.log2 := (Nat.le_log2 pos).mpr avail
  have cd : C+d=N.log2 := by dsimp [C]; omega
  have physical : num*2^d=N*2^w := ep ▸ common_scale p n
  have pop : KS.Propagation.population num=KS.Propagation.population N := by
    have pr := congrArg KS.Propagation.population physical
    simpa only [Nat.mul_comm num,Nat.mul_comm N,KS.Propagation.population_scale] using pr
  have lo : 2^(C+w) ≤ num := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos d)
    rw [physical,←Nat.pow_add,show C+w+d=N.log2+w by omega,Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le pos)
  have hi : num < 2^((C+1)+w) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=2^d)
    rw [physical,←Nat.pow_add,show C+1+w+d=N.log2+1+w by omega,Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right ((Nat.log2_lt pos).mp (Nat.lt_succ_self _)) (Nat.two_pow_pos _)
  have cert : KS.Propagation.population num*2^C ≤ 2^vs.length :=
    KS.OrdinaryInterval.population_bound (interval p) (rules p n) (weight p) vs (unique _ _)
      (fun _ _ _ _ req => req) (fun x _ y _ ne => edges _ _ x y ne) C lo hi
  have count' : vs.length + d = n := vertex_count p n
  change KS.Propagation.population N ≤ 2^(n-N.log2)
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos C)
  rw [←pop,←Nat.pow_add]
  exact Nat.le_trans cert (Nat.pow_le_pow_right (by decide) (by omega))

private theorem realizes_site (p : Parents) (a : Nat → Nat) (n : Nat) (h : Realizes p a n) :
    KS.Endpoint.SiteChain (a n) n a := by
  refine ⟨h.1,rfl,?_⟩
  intro i pos bound
  cases i with
  | zero => omega
  | succ i => exact ⟨i,Nat.lt_succ_self i,(p i).val,(p i).isLt,h.2 i (by omega)⟩

theorem labelled_logarithmic (p : Parents) (a : Nat → Nat) (n : Nat) (h : Realizes p a n) :
    Nat.log 2 (a n) + Nat.clog 2 (Nat.digits 2 (a n)).sum ≤ n :=
  (KS.Endpoint.logarithmic_iff (realizes_site p a n h)).mpr (labelled_population p a n h)

/-- Star steps need only exist up to the endpoint. This statement has the
site's digit-sum form, with no fixed labeling of its minor parents. -/
theorem star_logarithmic (a : Nat → Nat) (n : Nat) (start : a 0=1)
    (steps : ∀ i, i<n → ∃ j, j≤i ∧ a (i+1)=a i+a j) :
    Nat.log 2 (a n) + Nat.clog 2 (Nat.digits 2 (a n)).sum ≤ n := by
  obtain ⟨p,ok,_⟩ := exists_labelled_expansion a n start steps
  exact labelled_logarithmic p a n ok

theorem star_population (a : Nat → Nat) (n : Nat) (start : a 0=1)
    (steps : ∀ i, i<n → ∃ j, j≤i ∧ a (i+1)=a i+a j) :
    KS.Propagation.population (a n) ≤ 2^(n-(a n).log2) := by
  obtain ⟨p,ok,_⟩ := exists_labelled_expansion a n start steps
  exact labelled_population p a n ok

/-- If an endpoint has a star construction no longer than the chain under
consideration, the site's inequality holds for that chain as well. In
particular this applies to every endpoint with a shortest star chain. -/
theorem site_of_star_no_longer {N r k : Nat} {a : Nat → Nat}
    (start : a 0=1) (steps : ∀ i, i<k → ∃ j, j≤i ∧ a (i+1)=a i+a j)
    (end_ : a k=N) (short : k≤r) :
    Nat.log 2 N + Nat.clog 2 (Nat.digits 2 N).sum ≤ r :=
  end_ ▸ Nat.le_trans (star_logarithmic a k start steps) short

end
end KS.StarInterval
