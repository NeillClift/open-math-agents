import NormalizedChain
import NormalizedPieceGraph
import Simplicial
import MarkedClass

/-! Labels, edges, weights and chronological vertex lists of the graph
associated with a normalized physical construction. Only `verts` is used. -/
namespace KS.NormalizedGraph
open KS.Blocks KS.NormalizedPorts KS.NormalizedChain
noncomputable section
open Classical

inductive Part | root | left | right deriving DecidableEq, Repr

def Label : Chain → Type
  | .init _ => Nat
  | .step c _ _ => Sum (Label c) (Sum Part Nat)

def lastPiece : Chain → Piece
  | .init p | .step _ _ p => p

def terminal (p : Piece) (i : Nat) : Prop := p.reuseLast=true ∧ i+1=p.length

def trailing : (c : Chain) → Label c → Prop
  | .init p,i => terminal p i
  | .step _ _ p,.inr (.inr i) => terminal p i
  | .step _ _ _,_ => False

def w : (c : Chain) → Label c → Nat
  | .init p,i => weight p i
  | .step c _ _,.inl a => w c a
  | .step _ f _,.inr (.inl .root) => f.q
  | .step _ f _,.inr (.inl .left) => f.e
  | .step _ f _,.inr (.inl .right) => f.d
  | .step _ _ p,.inr (.inr i) => weight p i

def requires : (c : Chain) → Label c → Label c → Prop
  | .init _,_,_ => False
  | .step c _ _,.inl a,.inl b => requires c a b
  | .step _ _ _,.inr (.inl .left),.inr (.inl .root) => True
  | .step _ _ _,.inr (.inl .right),.inr (.inl .root) => True
  | .step _ _ _,_,_ => False

def conflict : (c : Chain) → Label c → Label c → Prop
  | .init p,i,j => (NormalizedPieceGraph.rules p).conflict i j
  | .step c _ _,.inl a,.inl b => conflict c a b
  | .step c _ _,.inl a,.inr (.inl .left) => trailing c a
  | .step c _ _,.inr (.inl .left),.inl a => trailing c a
  | .step _ _ p,.inr (.inl .right),.inr (.inr i) => p.minor i=none
  | .step _ _ p,.inr (.inr i),.inr (.inl .right) => p.minor i=none
  | .step _ _ p,.inr (.inr i),.inr (.inr j) => (NormalizedPieceGraph.rules p).conflict i j
  | .step _ _ _,_,_ => False

private theorem reflFree (c : Chain) (x : Label c) : ¬conflict c x x := by
  induction c with
  | init p => exact (NormalizedPieceGraph.rules p).irreflexive _
  | step c f p ih =>
    rcases x with old | (t|i)
    · exact ih _
    · cases t <;> exact id
    · exact (NormalizedPieceGraph.rules p).irreflexive _

private theorem symmetric (c : Chain) (x y : Label c) : conflict c x y → conflict c y x := by
  induction c with
  | init p => exact (NormalizedPieceGraph.rules p).symmetric _ _
  | step c f p ih =>
    rcases x with old | (t|i) <;> rcases y with other | (u|j)
    all_goals try cases t
    all_goals try cases u
    all_goals first | exact ih _ _ | exact (NormalizedPieceGraph.rules p).symmetric _ _ | exact id

def rules (c : Chain) : KS.DeletionLinks.Rules (Label c) :=
  ⟨conflict c,symmetric c,reflFree c,requires c⟩

def graph (c : Chain) := KS.Simplicial.ordinary (rules c) (w c)

def partList : List Part := [.root,.left,.right]

def concat {c : Chain} (old : List (Label c)) (parts : List Part) (localGates : List Nat) :
    List (Sum (Label c) (Sum Part Nat)) :=
  old.map Sum.inl ++ parts.map (fun u => Sum.inr (Sum.inl u)) ++ localGates.map (fun i => Sum.inr (Sum.inr i))

def verts : (c : Chain) → List (Label c)
  | .init p => gates p p.length
  | .step c _ p => concat (verts c) partList (gates p p.length)

theorem concat_length {c : Chain} (old : List (Label c)) (parts : List Part) (gs : List Nat) :
    (concat old parts gs).length = old.length+parts.length+gs.length := by simp [concat,Nat.add_assoc]

theorem verts_count (c : Chain) : (verts c).length=vertexCount c := by
  induction c with
  | init => rfl
  | step c f p ih =>
    change (concat (verts c) partList (gates p p.length)).length=_
    rw [concat_length,ih]; rfl

end
end KS.NormalizedGraph
