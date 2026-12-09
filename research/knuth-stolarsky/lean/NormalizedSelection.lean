import NormalizedGraph

/-! Decomposition of a real graph selection across the older graph,
the three fork labels, and the new piece. -/
namespace KS.NormalizedSelection
open KS.Blocks KS.NormalizedPorts KS.NormalizedChain KS.NormalizedGraph KS.PrefixMass
noncomputable section
open Classical

/-- A boundary condition forbids the single ordinary vertex at the live right port. -/
def EndOK (c : Chain) (b : Bool) (s : List (Label c)) : Prop :=
  ∀ x∈s, b=true → ¬trailing c x

def Good (c : Chain) (b : Bool) (s : List (Label c)) : Prop :=
  relaxed (graph c) (verts c) s ∧ EndOK c b s

def partOK (ts : List Part) : Prop :=
  Part.left∈ts ∨ Part.right∈ts → Part.root∈ts

theorem concat_old {c : Chain} {old : List (Label c)} {ps : List Part} {gs : List Nat} (x : Label c) :
    Sum.inl x ∈ concat old ps gs ↔ x∈old := by simp [concat]

theorem concat_part {c : Chain} {old : List (Label c)} {ps : List Part} {gs : List Nat} (x : Part) :
    Sum.inr (Sum.inl x) ∈ concat old ps gs ↔ x∈ps := by simp [concat]

theorem concat_gate {c : Chain} {old : List (Label c)} {ps : List Part} {gs : List Nat} (x : Nat) :
    Sum.inr (Sum.inr x) ∈ concat old ps gs ↔ x∈gs := by simp [concat]

private theorem introIndependent (c : Chain) (f : Fork) (p : Piece) (old : List (Label c))
    (ts : List Part) (gs : List Nat) :
    (∀ x∈concat old ts gs, ∀ y∈concat old ts gs, ¬conflict (.step c f p) x y) ↔
      (∀ x∈old, ∀ y∈old, ¬conflict c x y) ∧
      (∀ x∈old, Part.left∈ts → ¬trailing c x) ∧
      NormalizedPieceGraph.independent p gs ∧
      (∀ i∈gs, Part.right∈ts → p.minor i≠none) := by
  constructor
  · intro h
    refine ⟨fun x hx y hy => h _ (concat_old x |>.mpr hx) _ (concat_old y |>.mpr hy),
      fun x hx mem => h _ (concat_old x |>.mpr hx) _ (concat_part _ |>.mpr mem),
      fun i hi j hj => h _ (concat_gate i |>.mpr hi) _ (concat_gate j |>.mpr hj),
      fun i hi mem => h _ (concat_gate i |>.mpr hi) _ (concat_part _ |>.mpr mem)⟩
  · rintro ⟨o,l,g,r⟩ x hx y hy
    rcases x with x | (t|i) <;> rcases y with y | (u|j)
    all_goals try cases t
    all_goals try cases u
    all_goals simp only [concat_old,concat_part,concat_gate,conflict,not_false_eq_true] at *
    all_goals first | exact o _ hx _ hy | exact g _ hx _ hy | exact l _ hx hy |
      exact l _ hy hx | exact r _ hx hy | exact r _ hy hx

private theorem introReq (c : Chain) (f : Fork) (p : Piece) (old : List (Label c))
    (ts : List Part) (gs : List Nat) :
    (∀ x∈concat old ts gs, ∀ y∈verts (.step c f p),
      requires (.step c f p) x y → y ∈ concat old ts gs) ↔
      (∀ x∈old, ∀ y∈verts c, requires c x y → y∈old) ∧ partOK ts := by
  constructor
  · intro h
    have root_in : Part.root∈partList := by decide
    refine ⟨fun x hx y hy req => (concat_old y).mp
      (h _ ((concat_old x).mpr hx) _ ((concat_old y).mpr hy) req),?_⟩
    rintro (l|r)
    · exact (concat_part .root).mp (h _ ((concat_part .left).mpr l) _ ((concat_part .root).mpr root_in) trivial)
    · exact (concat_part .root).mp (h _ ((concat_part .right).mpr r) _ ((concat_part .root).mpr root_in) trivial)
  · rintro ⟨o,parts⟩ x hx y hy rq
    change y∈concat (verts c) partList (gates p p.length) at hy
    rcases x with x | (t|i) <;> rcases y with y | (u|j)
    all_goals try cases t
    all_goals try cases u
    all_goals simp only [concat_old,concat_part,concat_gate,requires] at *
    all_goals first
      | exact (concat_old _).mpr (o _ hx _ ((concat_old _).mp hy) rq)
      | exact (concat_part _).mpr (parts (.inl hx))
      | exact (concat_part _).mpr (parts (.inr hx))

private theorem introEnd (c : Chain) (f : Fork) (p : Piece) (b : Bool) (old : List (Label c))
    (ts : List Part) (gs : List Nat) :
    EndOK (.step c f p) b (concat old ts gs) ↔
      ∀ i∈gs, b=true → ¬terminal p i := by
  constructor
  · intro h i hi; exact h _ ((concat_gate i).mpr hi)
  · intro h x hx
    rcases x with x| (t|i)
    · simp [trailing]
    · simp [trailing]
    · exact h i ((concat_gate i).mp hx)

private theorem end_eq (p : Piece) (b : Bool) (i : Nat) :
    (b=true → ¬terminal p i) ↔ ((b && p.reuseLast)=true → i≠p.length-1) := by
  by_cases use_ : p.reuseLast=true
  · obtain ⟨n,siz,_⟩ := p.reuseValid use_
    simp [terminal,use_,siz]
  · simp [terminal,use_]

/-- A selected left child of this fork tests the terminal mark in the old
program; a selected right child tests the initial mark in the new piece. -/
theorem good_step (c : Chain) (f : Fork) (p : Piece) (b : Bool) (old : List (Label c))
    (ts : List Part) (gs : List Nat) :
    Good (.step c f p) b (concat old ts gs) ↔ partOK ts ∧
      Good c (ts.contains .left) old ∧ NormalizedPieceGraph.independent p gs ∧
      ∀ i∈gs, NormalizedPieceGraph.allow p (ts.contains .right) b i := by
  unfold Good relaxed
  rw [introEnd]
  change (((∀ x∈concat old ts gs, ∀ y∈concat old ts gs, ¬conflict (.step c f p) x y) ∧
    (∀ x∈concat old ts gs, ∀ y∈verts (.step c f p), requires (.step c f p) x y → y∈concat old ts gs)) ∧ _) ↔ _
  rw [introIndependent,introReq]
  simp only [EndOK,NormalizedPieceGraph.allow,List.contains_iff_mem,end_eq]
  constructor
  · rintro ⟨⟨⟨o,l,g,r⟩,need,part⟩,final⟩
    exact ⟨part,⟨⟨o,need⟩,l⟩,g,fun i hi => ⟨r _ hi,final _ hi⟩⟩
  · rintro ⟨part,⟨⟨o,need⟩,l⟩,g,allow⟩
    exact ⟨⟨⟨o,l,g,fun i hi => (allow _ hi).1⟩,need,part⟩,fun i hi => (allow _ hi).2⟩

end
end KS.NormalizedSelection
