import LayoutCoverage
import PrefixMass

/-! The term list in the finite layout search is an explicit list of
independent positive selections. Prefixes below are newest vertex first,
matching the order in which a selected vertex is prepended in `choices`. -/
namespace KS.LayoutTerms
open KS.PrefixMass KS.Layouts
noncomputable section
open Classical

def Independent (g : Graph V A) (s : List V) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ¬g.rules.conflict i j

def families (g : Graph V A) (vs : List V) : List (List V) :=
  (choices vs).filter (fun s => decide (Independent g s))

def unionMask (f : V → Nat) : List V → Nat
  | [] => 0
  | v::vs => unionMask f vs ||| f v

def termOf (g : Graph V A) (index anchors : V → Nat) (s : List V) : Term :=
  ⟨unionMask (fun v => 2^index v) s, unionMask anchors s, (s.map g.raw).sum⟩

def terms (g : Graph V A) (index anchors : V → Nat) (vs : List V) : List Term :=
  (families g vs).map (termOf g index anchors)

theorem unionMask_bit (f : V → Nat) (s : List V) (i : Nat) :
    (unionMask f s).testBit i = true ↔ ∃ v ∈ s, (f v).testBit i = true := by
  induction s with
  | nil => simp [unionMask]
  | cons v s ih =>
    simp only [unionMask,Nat.testBit_or,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨x,hx,h⟩ | h)
      · exact ⟨x,List.mem_cons_of_mem _ hx,h⟩
      · exact ⟨v,by simp,h⟩
    · rintro ⟨x,hx,h⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr h
      · exact Or.inl ⟨x,hx,h⟩

theorem used_bit (index : V → Nat) (s : List V) (i : Nat) :
    (unionMask (fun v => 2^index v) s).testBit i = true ↔ ∃ v ∈ s, index v=i := by
  simp only [unionMask_bit,Nat.testBit_two_pow,decide_eq_true_eq]

theorem used_clear_iff (index : V → Nat) (s : List V) (other : Nat) :
    unionMask (fun v => 2^index v) s &&& other = 0 ↔
      ∀ v ∈ s, other.testBit (index v) = false := by
  constructor
  · intro eq v hv
    have bit := congrArg (fun m : Nat => m.testBit (index v)) eq
    have set := (used_bit index s (index v)).mpr ⟨v,hv,rfl⟩
    simpa [Nat.testBit_and,set] using bit
  · intro clear
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases set : (unionMask (fun v => 2^index v) s).testBit i = true
    · obtain ⟨v,hv,rfl⟩ := (used_bit index s i).mp set
      simp [Nat.testBit_and,clear v hv]
    · simp [Nat.testBit_and,Bool.eq_false_iff.mpr set]

/-- The union of anchor incidences is the encoding of the actual hit
predicate, including when several selected vertices touch the same anchor.
`names i a` describes the labelled anchor slots used by the encoding. -/
theorem anchor_union_eq (g : Graph V A) (anchors : V → Nat) (s : List V)
    (names : Nat → A → Prop) (code : Nat)
    (vertex : ∀ v ∈ s, ∀ i, (anchors v).testBit i = true ↔
      ∃ a, names i a ∧ g.touches v a)
    (covered : ∀ i, code.testBit i = true ↔ ∃ a, names i a ∧ hit g s a) :
    unionMask anchors s = code := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [unionMask_bit,covered]
  constructor
  · rintro ⟨v,hv,touched⟩
    obtain ⟨a,ha,near⟩ := (vertex v hv i).mp touched
    exact ⟨a,ha,v,hv,near⟩
  · rintro ⟨a,ha,v,hv,near⟩
    exact ⟨v,hv,(vertex v hv i).mpr ⟨a,ha,near⟩⟩

theorem independent_cons (g : Graph V A) (v : V) (s : List V) :
    Independent g (v::s) ↔ Independent g s ∧ ∀ x ∈ s, ¬g.rules.conflict v x := by
  constructor
  · intro h; exact ⟨fun x hx y hy => h x (by simp [hx]) y (by simp [hy]),
      fun x hx => h v (by simp) x (by simp [hx])⟩
  · rintro ⟨ok,clear⟩ x hx y hy
    rcases List.mem_cons.mp hx with ex|mx
    · subst x
      rcases List.mem_cons.mp hy with ey|my
      · subst y; exact g.rules.irreflexive _
      · exact clear _ my
    · rcases List.mem_cons.mp hy with ey|my
      · subst y; exact fun near => clear _ mx (g.rules.symmetric _ _ near)
      · exact ok _ mx _ my

theorem families_cons (g : Graph V A) (vs : List V) (v : V) :
    families g (v::vs) = families g vs ++
      ((families g vs).filter (fun s => decide (∀ x∈s, ¬g.rules.conflict v x))).map (v::·) := by
  simp only [families,choices,List.filter_append,List.filter_map,List.filter_filter]
  apply congrArg (List.append _)
  apply congrArg (List.map (v::·))
  apply List.filter_congr
  intro s _
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,decide_eq_true_eq,Bool.and_eq_true,independent_cons,and_comm]

@[simp] theorem terms_nil (g : Graph V A) (index anchors : V → Nat) :
    terms g index anchors [] = [⟨0,0,0⟩] := by simp [terms,families,Independent,choices,termOf,unionMask]

/-- Literal transition used by both `tree` and `follow`. No term is lost
when records happen to coincide: enumeration is a list with multiplicities. -/
theorem terms_cons (g : Graph V A) (index anchors : V → Nat) (vs : List V) (v : V)
    (depth D b shared clashes : Nat) (idx : index v = depth)
    (near : anchors v = (((2^b-1) <<< D) ||| shared))
    (edges : ∀ x∈vs, clashes.testBit (index x) = true ↔ g.rules.conflict v x) :
    terms g index anchors (v::vs) =
      terms g index anchors vs ++
      ((terms g index anchors vs).filter (fun t => (t.used &&& clashes) == 0)).map
        (fun t => { used := t.used ||| (1 <<< depth),
                    anchors := t.anchors ||| (((2^b-1) <<< D) ||| shared),
                    raw := t.raw + g.raw v }) := by
  simp only [terms,families_cons,List.map_append,List.map_map,List.filter_map]
  apply congrArg (List.append _)
  have test : (families g vs).filter (fun s => decide (∀ x∈s, ¬g.rules.conflict v x)) =
      (families g vs).filter ((fun t => (t.used &&& clashes) == 0) ∘ termOf g index anchors) := by
    apply List.filter_congr
    intro s hs
    have sub := sublist_of_choice (List.mem_filter.mp hs).1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Function.comp_apply,beq_iff_eq,termOf,used_clear_iff]
    constructor
    · intro ok x hx
      exact Bool.eq_false_iff.mpr (fun h => ok x hx ((edges x (sub.mem hx)).mp h))
    · intro ok x hx h
      have bit := (edges x (sub.mem hx)).mpr h
      simp [ok x hx] at bit
  rw [test]
  apply List.map_congr_left
  intro s _
  simp [termOf,unionMask,idx,near,Nat.one_shiftLeft,Nat.add_comm]

/-- Follow the checker from any real prefix. A continuing branch has exactly
the independent selections of the enlarged prefix as its term list. -/
theorem follow_cons (g : Graph V A) (index anchors : V → Nat) (vs : List V) (v : V)
    (route : Nat → KS.LayoutCoverage.Choice) (rows : List Nat)
    (r c depth W D b : Nat) (later : List (Nat×Nat)) (idx : index v=depth)
    (near : anchors v = (((2^b-1) <<< D) ||| (route depth).shared))
    (edges : ∀ x∈vs, (route depth).clashes.testBit (index x) = true ↔ g.rules.conflict v x) :
    KS.LayoutCoverage.follow route rows r c depth W D (terms g index anchors vs) ((g.raw v,b)::later) =
      match verdict rows r c depth W D (terms g index anchors vs) ((g.raw v,b)::later) with
      | some result => result
      | none => KS.LayoutCoverage.follow route rows r c (depth+1) (W+g.raw v) (D+b)
          (terms g index anchors (v::vs)) later := by
  rw [KS.LayoutCoverage.follow,terms_cons g index anchors vs v depth D b _ _ idx near edges]
  cases verdict rows r c depth W D (terms g index anchors vs) ((g.raw v,b)::later) <;> rfl

end
end KS.LayoutTerms
