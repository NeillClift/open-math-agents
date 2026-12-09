import LayoutRows

/-! Exact insertion and evaluation of prerequisites in a relaxed prefix.
A label can have any number of incoming or outgoing prerequisites. Both sides
of the insertion use the same list of old labelled selections. -/
namespace KS.MarkedLayoutStep
open KS.PrefixMass KS.LayoutTerms KS.LayoutLabels KS.LayoutMass
noncomputable section
open Classical

/-- Ordinary independence and all prerequisites whose root is already present. -/
def markedFamilies (g : Graph V A) (vs : List V) : List (List V) :=
  (choices vs).filter (fun s => decide (relaxed g vs s))

/-- When the new vertex is omitted, any previously selected child requiring it
invalidates the row, even though that row was allowed on the shorter prefix. -/
theorem omit_iff (g : Graph V A) {v : V} {vs s : List V} (absent : v ∉ s) :
    relaxed g (v::vs) s ↔ relaxed g vs s ∧ ∀ x ∈ s, ¬g.rules.requires x v := by
  constructor
  · intro h
    exact ⟨⟨h.1,fun x hx y hy => h.2 x hx y (List.mem_cons_of_mem _ hy)⟩,
      fun x hx req => absent (h.2 x hx v (by simp) req)⟩
  · rintro ⟨h,none⟩
    refine ⟨h.1,?_⟩
    intro x hx y hy req
    rcases List.mem_cons.mp hy with rfl|hy
    · exact False.elim (none _ hx req)
    · exact h.2 _ hx _ hy req

/-- Selecting the new vertex satisfies every incoming prerequisite. Its own
old prerequisites must be selected, and its ordinary neighbors must be absent. -/
theorem keep_iff (g : Graph V A) {v : V} {vs s : List V} (new_ : v ∉ vs) :
    relaxed g (v::vs) (v::s) ↔ relaxed g vs s ∧
      (∀ x ∈ s, ¬g.rules.conflict v x) ∧ (∀ x ∈ vs, g.rules.requires v x → x ∈ s) := by
  have strip (x : V) (hx : x ∈ vs) : x ∈ v::s → x ∈ s := by
    intro h
    rcases List.mem_cons.mp h with rfl|hm
    · contradiction
    · exact hm
  constructor
  · intro h
    obtain ⟨ind,clear⟩ := (independent_cons g v s).mp h.1
    exact ⟨⟨ind,fun x hx y hy req => strip _ hy (h.2 _ (by simp [hx]) _ (by simp [hy]) req)⟩,
      clear,fun x hx req => strip _ hx (h.2 _ (by simp) _ (by simp [hx]) req)⟩
  · rintro ⟨h,clear,needed⟩
    refine ⟨(independent_cons g v s).mpr ⟨h.1,clear⟩,?_⟩
    intro x hx y hy req
    rcases List.mem_cons.mp hy with rfl|avY
    · simp
    · rcases List.mem_cons.mp hx with eqX|inX
      · rw [eqX] at req
        exact List.mem_cons_of_mem _ (needed _ avY req)
      · exact List.mem_cons_of_mem _ (h.2 _ inX _ avY req)

theorem families_insert (g : Graph V A) {v : V} {vs : List V} (new_ : v ∉ vs) :
    markedFamilies g (v::vs) =
      ((markedFamilies g vs).filter (fun s => decide (∀ x ∈ s, ¬g.rules.requires x v))) ++
      ((markedFamilies g vs).filter (fun s => decide ((∀ x ∈ s, ¬g.rules.conflict v x) ∧
        ∀ x ∈ vs, g.rules.requires v x → x ∈ s))).map (v::·) := by
  unfold markedFamilies
  simp only [choices,List.filter_append,List.filter_map,List.filter_filter]
  congr 1
  · apply List.filter_congr
    intro s hs
    apply Bool.eq_iff_iff.mpr
    have off := omit_iff g (v:=v) (vs:=vs) (s:=s) (fun h => new_ ((sublist_of_choice hs).mem h))
    simpa only [decide_eq_true_eq,Bool.and_eq_true,and_comm] using off
  · apply congrArg (List.map (v::·))
    apply List.filter_congr
    intro s _
    apply Bool.eq_iff_iff.mpr
    simpa only [Function.comp_apply,decide_eq_true_eq,Bool.and_eq_true,and_comm] using
      (keep_iff g (s:=s) new_)

/-- Encode all labels in the finite list as a set of bits. -/
def used (index : V → Nat) (s : List V) := unionMask (fun x => 2^index x) s

private theorem mask_contains (index : V → Nat) (need s : List V)
    (uniqueIdx : ∀ x ∈ need, ∀ y ∈ s, index x = index y → x = y) :
    used index need &&& used index s = used index need ↔ ∀ x ∈ need, x ∈ s := by
  constructor
  · intro eq x hx
    have h := congrArg (fun r : Nat => r.testBit (index x)) eq
    have b := (used_bit index need (index x)).mpr ⟨x,hx,rfl⟩
    have incl : (used index s).testBit (index x) = true := by
      simpa [used,Nat.testBit_and,b] using h
    obtain ⟨y,hy,eqy⟩ := (used_bit index s (index x)).mp incl
    simpa [uniqueIdx _ hx _ hy eqy.symm] using hy
  · intro hin
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases h : (used index need).testBit i = true
    · obtain ⟨x,hx,eq⟩ := (used_bit index need i).mp h
      have hs := (used_bit index s i).mpr ⟨x,hin x hx,eq⟩
      simp [h,used,hs] at *
    · simp [Bool.eq_false_iff.mpr h]

/-- Each mask lists previously available positions: old children of the new
root, old ordinary conflicts, and old parents needed by the new child. -/
def nextTerms (raw index anchors children conflicts parents : Nat) (old : List KS.Layouts.Term) :=
  (old.filter (fun t => (t.used &&& children) == 0)) ++
  ((old.filter (fun t => ((t.used &&& conflicts) == 0) &&
    ((parents &&& t.used) == parents))).map (fun t =>
      { used := t.used ||| 2^index, anchors := t.anchors ||| anchors, raw := t.raw + raw }))

def markedTerms (g : Graph V A) (index anchors : V → Nat) (vs : List V) :=
  (markedFamilies g vs).map (termOf g index anchors)

/-- Exact bit transition for the marked layout with masks built from actual
graph labels. Old terms keep their order and multiplicity. This covers
root-before-child, root-after-child and arbitrarily many simultaneous links. -/
theorem terms_insert (g : Graph V A) (index anchors : V → Nat) {v : V} {vs : List V}
    (new_ : v ∉ vs) (inj : ∀ x ∈ vs, ∀ y ∈ vs, index x = index y → x = y) :
    markedTerms g index anchors (v::vs) =
      nextTerms (g.raw v) (index v) (anchors v)
        (used index (vs.filter (fun x => decide (g.rules.requires x v))))
        (used index (vs.filter (fun x => decide (g.rules.conflict v x))))
        (used index (vs.filter (fun x => decide (g.rules.requires v x))))
        (markedTerms g index anchors vs) := by
  let sel (p : V → Prop) := vs.filter (fun x => decide (p x))
  have iffbit (p : V → Prop) (x) (hx : x∈vs) :
      (used index (sel p)).testBit (index x) = true ↔ p x := by
    rw [used,used_bit]
    constructor
    · rintro ⟨y,hy,e⟩
      obtain ⟨ay,ok⟩ := List.mem_filter.mp hy
      have eq := inj _ ay _ hx e
      simpa [eq] using ok
    · intro hp
      exact ⟨x,List.mem_filter.mpr ⟨hx,by simpa using hp⟩,rfl⟩
  have bits_clear (p : V → Prop) (s : List V) (sub : s.Sublist vs) :
      (termOf g index anchors s).used &&& used index (sel p) = 0 ↔ ∀ x ∈ s, ¬p x := by
    rw [termOf,used_clear_iff]
    exact forall_congr' (fun x => forall_congr' fun hx =>
      Bool.eq_false_iff.trans (not_congr (iffbit p x (sub.mem hx))))
  have bits_need (p : V → Prop) (s : List V) (sub : s.Sublist vs) :
      used index (sel p) &&& (termOf g index anchors s).used = used index (sel p) ↔
        ∀ x ∈ vs, p x → x ∈ s := by
    rw [show (termOf g index anchors s).used = used index s from rfl,
      mask_contains index (sel p) s (fun x hx y hy => inj _ (List.mem_filter.mp hx).1 _ (sub.mem hy))]
    simp [sel]
  simp only [markedTerms,families_insert g new_,List.map_append,List.map_map,nextTerms,List.filter_map]
  congr 1
  · apply congrArg (List.map _)
    apply List.filter_congr
    intro s hs
    apply Bool.eq_iff_iff.mpr
    simpa only [Function.comp_apply,decide_eq_true_eq,beq_iff_eq] using
      (bits_clear (fun x => g.rules.requires x v) s (sublist_of_choice (List.mem_filter.mp hs).1)).symm
  · have both :
        ((markedFamilies g vs).filter (fun s => decide ((∀ x ∈ s, ¬g.rules.conflict v x) ∧
          ∀ x ∈ vs, g.rules.requires v x → x ∈ s))) =
        ((markedFamilies g vs).filter ((fun (t : KS.Layouts.Term) =>
          ((t.used &&& used index (sel (g.rules.conflict v))) == 0) &&
           ((used index (sel (g.rules.requires v)) &&& t.used) == used index (sel (g.rules.requires v))))
           ∘ termOf g index anchors)) := by
      apply List.filter_congr
      intro s hs
      have sub := sublist_of_choice (List.mem_filter.mp hs).1
      apply Bool.eq_iff_iff.mpr
      simp only [Function.comp_apply,decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq,
        bits_clear _ s sub,bits_need _ s sub]
    rw [both]
    apply List.map_congr_left
    intro s _
    simp [Function.comp_apply,termOf,unionMask,Nat.add_comm]

/-- A residual zero has no prerequisite edge in either direction inside this
prefix. Its ordinary conflicts with any positive or residual are unrestricted. -/
def SilentResidual (g : Graph V A) (pos rs : List V) : Prop :=
  ∀ u ∈ rs, ∀ t ∈ pos++rs, ¬g.rules.requires u t ∧ ¬g.rules.requires t u

private theorem split_valid (g : Graph V A) (pos rs s z : List V)
    (hs : s∈choices pos) (hz : z∈choices rs) (silent : SilentResidual g pos rs) :
    relaxed g (pos++rs) (s++z) ↔ relaxed g pos s ∧ Independent g z ∧ Compatible g s z := by
  have ins := sublist_of_choice hs
  have inz := sublist_of_choice hz
  constructor
  · intro h
    refine ⟨⟨fun i hi j hj => h.1 _ (List.mem_append_left _ hi) _ (List.mem_append_left _ hj),?_⟩,
      fun i hi j hj => h.1 _ (List.mem_append_right _ hi) _ (List.mem_append_right _ hj),
      fun i hi j hj => h.1 _ (List.mem_append_left _ hi) _ (List.mem_append_right _ hj)⟩
    intro x hx y hy req
    have keep := h.2 _ (List.mem_append_left _ hx) _ (List.mem_append_left _ hy) req
    rcases List.mem_append.mp keep with good|res
    · exact good
    · exact False.elim ((silent _ (inz.mem res) _ (List.mem_append_left _ (ins.mem hx))).2 req)
  · rintro ⟨hp,hz',cross⟩
    refine ⟨?_,?_⟩
    · intro x hx y hy
      rcases List.mem_append.mp hx with px | zx <;> rcases List.mem_append.mp hy with py | zy
      · exact hp.1 _ px _ py
      · exact cross _ px _ zy
      · exact fun c => cross _ py _ zx (g.rules.symmetric _ _ c)
      · exact hz' _ zx _ zy
    · intro x hx y hy req
      rcases List.mem_append.mp hx with px|zx
      · rcases List.mem_append.mp hy with py|ry
        · exact List.mem_append_left _ (hp.2 _ px _ py req)
        · exact False.elim ((silent _ ry _ (List.mem_append_left _ (ins.mem px))).2 req)
      · exact False.elim ((silent _ (inz.mem zx) _ hy).1 req)

private theorem sum_filter (xs : List X) (p : X → Prop) [DecidablePred p] (f : X → Nat) :
    (xs.map (fun x => if p x then f x else 0)).sum =
    ((xs.filter (fun x => decide (p x))).map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : p x <;> simp [h,ih]

private theorem const_sum (xs : List X) (K : Nat) :
    (xs.map (fun _ => K)).sum = xs.length*K := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Nat.succ_mul,Nat.add_comm]

/-- Sum over the actual prerequisite-closed positive selections, counting all
compatible independent residual zero subsets with their full multiplicities. -/
theorem mass_decomposes (g : Graph V A) (pos rs : List V) (e : Nat)
    (zero : cost g rs = 0) (silent : SilentResidual g pos rs) :
    mass g e (pos++rs) = ((markedFamilies g pos).map (fun s =>
        compatibleCount g rs s * 2^(e-cost g s))).sum := by
  have split : mass g e (pos++rs) =
      ((choices pos).map (fun s => ((choices rs).map
        (fun z => term g e (pos++rs) (s++z))).sum)).sum :=
    KS.GraphRank.sum_choice_append pos rs (term g e (pos++rs))
  rw [split,markedFamilies,←sum_filter (choices pos) (relaxed g pos)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  have entry (z) (hz : z∈choices rs) : term g e (pos++rs) (s++z) =
      (if relaxed g pos s then if Independent g z then if Compatible g s z
          then 2^(e-cost g s) else 0 else 0 else 0) := by
    have bounds := cost_mono g (sublist_of_choice hz)
    have same := KS.Grades.residual_cost g s z (by omega)
    rw [term,split_valid g pos rs s z hs hz silent,same]
    unfold KS.Propagation.units
    by_cases a : relaxed g pos s <;> by_cases b : Independent g z <;>
      by_cases c : Compatible g s z <;> simp [a,b,c]
  rw [List.map_congr_left entry]
  by_cases h : relaxed g pos s
  · simp only [h,if_true]
    rw [sum_filter,sum_filter,const_sum]
    rfl
  · simp [h]

/-- The marked terms, shared anchor labelling and conflict masks of the physical
residual rows evaluate to the numerator of the actual relaxed marked prefix.
Rows may be permuted; duplicate masks count once per residual selection. -/
theorem value_eq_mass [DecidableEq V] (g : Graph V A) (light pos rs : List V)
    (old : List A) (seen : Seen g (pos++rs) old) (ins : ∀ x ∈ pos, x ∈ light)
    (actual : List Nat) (rp : actual.Perm (KS.LayoutRows.rows g light rs))
    (zero : cost g rs=0) (silent : SilentResidual g pos rs) (e : Nat) :
    KS.Layouts.value actual e (markedTerms g light.idxOf (fun v => code (g.touches v) old) pos) =
      mass g e (pos++rs) := by
  rw [mass_decomposes g pos rs e zero silent]
  simp only [KS.Layouts.value,markedTerms,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  let encode := termOf g light.idxOf (fun v => code (g.touches v) old)
  have sub := sublist_of_choice (List.mem_filter.mp hs).1
  have hits := selection_population g (pos++rs) old seen s
    (fun v hv => List.mem_append_left _ (sub.mem hv))
  have ar : KS.Layouts.allowed actual (encode s).used = compatibleCount g rs s := by
    unfold KS.Layouts.allowed compatibleCount
    rw [(rp.filter _).length_eq,KS.LayoutRows.rows,List.filter_map,List.length_map]
    apply congrArg List.length
    apply List.filter_congr
    intro z _
    apply Bool.eq_iff_iff.mpr
    simpa only [Function.comp_apply,beq_iff_eq,decide_eq_true_eq,encode,termOf] using
      KS.LayoutRows.row_compatible g light z s (fun x hx => ins _ (sub.mem hx))
  change KS.Layouts.allowed actual (encode s).used <<< (e-(encode s).raw-KS.Propagation.population (encode s).anchors) = _
  rw [ar]
  simp only [encode,termOf,hits,Nat.shiftLeft_eq,cost,Nat.sub_add_eq]


end
end KS.MarkedLayoutStep
