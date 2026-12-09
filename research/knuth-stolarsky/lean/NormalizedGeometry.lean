import NormalizedGraph

/-! Interval realization of the complete graph of a sequence of physical
pieces. Each ordinary piece has a separate coordinate line. Its two marked
children can meet its gates only at its two port points. -/
namespace KS.NormalizedGeometry
open KS.Blocks KS.NormalizedPorts KS.NormalizedChain KS.NormalizedGraph KS.PortGeometry KS.MarkedClass
noncomputable section
open Classical

def point (x : Int) : Interval := ⟨x,x,le_rfl⟩
def endPos (p : Piece) : Int := if p.reuseLast then (p.length : Int) else (p.length : Int)+2

private theorem far (p : Piece) : 0<endPos p := by
  cases h : p.reuseLast with
  | false => simp [endPos,h]; omega
  | true => obtain ⟨i,sz,_⟩ := p.reuseValid h; simp [endPos,h,sz]

private theorem gate_left (p : Piece) (i : Nat) :
    meet (interval p i) (point 0) ↔ p.minor i=none := by
  rw [←outside_private]; unfold meet
  have pos : 0≤(interval p i).lo := by unfold interval; exact Int.natCast_nonneg _
  have hi := (interval p i).ordered
  change _ ≤ 0 ∧ 0 ≤ _ ↔ _; omega

private theorem gate_right (p : Piece) (i : Nat) (hi : i<p.length) :
    meet (interval p i) (point (endPos p)) ↔ terminal p i := by
  have org := (interval p i).ordered
  have val : (interval p i).hi=(i+1 : Nat) := rfl
  cases h : p.reuseLast <;> simp [meet,point,endPos,h,terminal,val] at * <;> omega

def Plane : Chain → Type
  | .init _ => Unit
  | .step c _ _ => Sum (Plane c) Bool

def tip : (c : Chain) → Plane c × Interval
  | .init p => ((), point (endPos p))
  | .step _ _ p => (.inr false, point (endPos p))

private def liftOld {c : Chain} (a : Plane c × Interval) : Sum (Plane c) Bool × Interval :=
  (.inl a.1,a.2)

def place : (c : Chain) → Label c → Plane c × Interval
  | .init p,i => ((),interval p i)
  | .step c _ _,.inl a => liftOld (place c a)
  | .step _ _ _,.inr (.inl .root) => (.inr true,point 0)
  | .step c _ _,.inr (.inl .left) => liftOld (tip c)
  | .step _ _ _,.inr (.inl .right) => (.inr false,point 0)
  | .step _ _ p,.inr (.inr i) => (.inr false,interval p i)

private theorem memOld {c : Chain} {f : Fork} {p : Piece} {a : Label c}
    (h : Sum.inl a∈verts (.step c f p)) : a∈verts c := by
  change Sum.inl a∈concat (verts c) partList (gates p p.length) at h
  simpa [concat,List.mem_append,List.mem_map] using h

private theorem memGate {c : Chain} {f : Fork} {p : Piece} {i : Nat}
    (h : Sum.inr (Sum.inr i)∈verts (.step c f p)) : i∈gates p p.length := by
  change Sum.inr (Sum.inr i)∈concat (verts c) partList (gates p p.length) at h
  simpa [concat,List.mem_append,List.mem_map] using h

private theorem tip_meets (c : Chain) (a : Label c) (ha : a∈verts c) :
    locatedMeet (place c a) (tip c) ↔ trailing c a := by
  cases c with
  | init p => exact (and_iff_right rfl).trans (gate_right p a ((gate_mem _ _ _).mp ha).1)
  | step c f p =>
    rcases a with a|(u|i)
    · simp [locatedMeet,place,tip,liftOld,trailing]
    · cases u <;> simp [locatedMeet,place,tip,liftOld,trailing,point,meet, not_le_of_gt (far p)]
    · exact (and_iff_right rfl).trans (gate_right p i ((gate_mem _ _ _).mp (memGate ha)).1)

private theorem meet_symm {a b : P × Interval} : locatedMeet a b ↔ locatedMeet b a :=
  and_congr eq_comm (meet_comm _ _)

theorem represents (c : Chain) (x : Label c) (hx : x∈verts c) (y : Label c)
    (hy : y∈verts c) (ne : x≠y) :
    (rules c).conflict x y ↔ locatedMeet (place c x) (place c y) := by
  change conflict c x y ↔ _
  induction c with
  | init p => exact (and_iff_right ne).trans (and_iff_right rfl).symm
  | step c f p ih =>
    have lift (x y : Plane c × Interval) : locatedMeet x y ↔ locatedMeet (liftOld (c:=c) x) (liftOld y) :=
      and_congr ⟨fun e => congrArg Sum.inl e,Sum.inl.inj⟩ Iff.rfl
    rcases x with a|(u|i) <;> rcases y with b|(v|j)
    all_goals try cases u
    all_goals try cases v
    all_goals first
      | exact (ih a (memOld hx) b (memOld hy) (fun h => ne (congrArg _ h))).trans (lift _ _)
      | exact (tip_meets c a (memOld hx)).symm.trans (lift _ _)
      | exact (tip_meets c b (memOld hy)).symm.trans (meet_symm.trans (lift _ _))
      | exact (gate_left p i).symm.trans (and_iff_right rfl).symm
      | exact (gate_left p j).symm.trans ((meet_comm _ _).trans (and_iff_right rfl).symm)
      | exact (and_iff_right (show i≠j from fun h => ne (h ▸ rfl))).trans (and_iff_right rfl).symm
      | exact False.elim (ne rfl)
      | exact ⟨False.elim,fun h => by cases h.1⟩

end
end KS.NormalizedGeometry
