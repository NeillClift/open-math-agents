import LayoutTerms
import Grades

/-! Exact ordinary-graph numerators in the residual-row representation.
Rows are counted with multiplicity: distinct residual selections may induce
the same blocked mask. At scale `cost` this is the tight graph numerator. -/
namespace KS.LayoutMass

open KS.PrefixMass KS.LayoutTerms
noncomputable section
open Classical

def Compatible (g : Graph V A) (s z : List V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ z, ¬g.rules.conflict x y

def compatibleCount (g : Graph V A) (rs s : List V) : Nat :=
  ((families g rs).filter (fun z => decide (Compatible g s z))).length

private theorem guided (xs : List X) (p : X → Prop) [DecidablePred p] (f : X → Nat) :
    (xs.map (fun x => if p x then f x else 0)).sum =
    ((xs.filter (fun x => decide (p x))).map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : p x <;> simp [h,ih]

private theorem const_sum (xs : List X) (K : Nat) :
    (xs.map (fun _ => K)).sum = xs.length*K := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]

private theorem sum_perm {xs ys : List Nat} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ h k => exact h.trans k

private theorem split_valid (g : Graph V A) (pos rs s z : List V)
    (hs : s ∈ choices pos) (hz : z ∈ choices rs)
    (free : ∀ x ∈ pos++rs, ∀ y ∈ pos++rs, ¬g.rules.requires x y) :
    relaxed g (pos++rs) (s++z) ↔ Independent g s ∧ Independent g z ∧ Compatible g s z := by
  have sub : ∀ x ∈ s++z, x ∈ pos++rs := fun _ hx =>
    ((sublist_of_choice hs).append (sublist_of_choice hz)).mem hx
  constructor
  · intro h
    exact ⟨fun i hi j hj => h.1 _ (List.mem_append_left _ hi) _ (List.mem_append_left _ hj),
      fun i hi j hj => h.1 _ (List.mem_append_right _ hi) _ (List.mem_append_right _ hj),
      fun i hi j hj => h.1 _ (List.mem_append_left _ hi) _ (List.mem_append_right _ hj)⟩
  · rintro ⟨ip,iz,cross⟩
    refine ⟨?_,fun x hx y hy req => False.elim (free x (sub x hx) y hy req)⟩
    intro x hx y hy
    rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hy with hy | hy
    · exact ip _ hx _ hy
    · exact cross _ hx _ hy
    · exact fun c => cross _ hy _ hx (g.rules.symmetric _ _ c)
    · exact iz _ hx _ hy

/-- Sum first over the independent positive selections. Each summand is
its own dyadic activity times the number of compatible residual rows. -/
theorem mass_decomposes (g : Graph V A) (pos rs : List V) (e : Nat)
    (zero : cost g rs = 0)
    (free : ∀ x ∈ pos++rs, ∀ y ∈ pos++rs, ¬g.rules.requires x y) :
    mass g e (pos++rs) = ((families g pos).map (fun s =>
        compatibleCount g rs s * 2^(e-cost g s))).sum := by
  have split : mass g e (pos++rs) =
      ((choices pos).map (fun s => ((choices rs).map
        (fun z => term g e (pos++rs) (s++z))).sum)).sum :=
    KS.GraphRank.sum_choice_append pos rs (term g e (pos++rs))
  rw [split,families,←guided (choices pos) (Independent g)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  have entry (z) (hz : z∈choices rs) : term g e (pos++rs) (s++z) =
      (if Independent g s then if Independent g z then if Compatible g s z
          then 2^(e-cost g s) else 0 else 0 else 0) := by
    have bounds := cost_mono g (sublist_of_choice hz)
    have same := KS.Grades.residual_cost g s z (by omega)
    rw [term,split_valid g pos rs s z hs hz free,same]
    unfold KS.Propagation.units
    by_cases a : Independent g s <;> by_cases b : Independent g z <;>
      by_cases c : Compatible g s z <;> simp [a,b,c]
  rw [List.map_congr_left entry]
  by_cases h : Independent g s
  · simp only [h,if_true]
    rw [guided, guided, const_sum]
    rfl
  · simp [h,const_sum]

/-- A bit representation may reorder masks and terms. It must encode every
positive selection and every residual selection, including repeated row masks. -/
theorem value_eq_mass (g : Graph V A) (pos rs : List V) (e : Nat)
    (zero : cost g rs = 0)
    (free : ∀ x ∈ pos++rs, ∀ y ∈ pos++rs, ¬g.rules.requires x y)
    (terms : List Layouts.Term) (rows : List Nat) (encode : List V → Layouts.Term)
    (row : List V → Nat)
    (tp : terms.Perm ((families g pos).map encode))
    (rp : rows.Perm ((families g rs).map row))
    (raw : ∀ s ∈ families g pos, (encode s).raw = (s.map g.raw).sum)
    (hits : ∀ s ∈ families g pos, Propagation.population (encode s).anchors = number (hit g s) g.anchors)
    (can : ∀ s ∈ families g pos, ∀ z ∈ families g rs,
      row z &&& (encode s).used = 0 ↔ Compatible g s z) :
    Layouts.value rows e terms = mass g e (pos++rs) := by
  unfold Layouts.value
  rw [sum_perm (tp.map (fun t => Layouts.allowed rows t.used <<< (e-t.raw-Propagation.population t.anchors))),
    mass_decomposes g pos rs e zero free,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  have ar : Layouts.allowed rows (encode s).used = compatibleCount g rs s := by
    unfold Layouts.allowed compatibleCount
    rw [(rp.filter _).length_eq,List.filter_map]
    simp only [List.length_map]
    apply congrArg List.length
    apply List.filter_congr
    intro z hz
    apply Bool.eq_iff_iff.mpr
    simpa using can _ hs _ hz
  simp only [Function.comp_apply,ar,raw _ hs,hits _ hs,Nat.shiftLeft_eq,cost,Nat.sub_add_eq]

end
end KS.LayoutMass
