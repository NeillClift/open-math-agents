import Mathlib.Tactic.Ring

/-!
# Normalized forks with two live values

A chronological piece has a current input and an older input, and can return
to the older input only at its first addition. A marked fork has a root and
two children whose selections require the root. Integer multiplicities below
are the dyadic activities with their common powers of two cleared.
-/

namespace KS.Blocks

structure Piece where
  length : ℕ
  /-- The minor input of step i+1. A missing index means the older input. -/
  minor : (i : ℕ) → Option (Fin (i+1))
  outside_first : ∀ i, i < length → minor i = none → i = 0
  reuseLast : Bool
  /-- When the terminal minor can be forbidden, it is a nondoubling. -/
  reuseValid : reuseLast = true → ∃ i, length = i+1 ∧ minor i ≠ some (Fin.last i)

/-- Count paths, or evaluate actual additions, with arbitrary input masses. -/
def pathValue (p : Piece) (v x : ℕ) (i : ℕ) : ℕ :=
  match i with
  | 0 => v
  | i+1 => pathValue p v x i + match p.minor i with
    | none => x
    | some j => pathValue p v x j.val
termination_by i

/-- A piece transmits its two inputs linearly through every addition. -/
theorem pathValue_linear (p : Piece) (v x i : ℕ) :
    pathValue p v x i = pathValue p 1 0 i * v + pathValue p 0 1 i * x := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [pathValue]
    | succ i =>
      simp only [pathValue]
      cases h : p.minor i with
      | none => simp only; rw [ih i (by omega)]; ring
      | some j => simp only; rw [ih i (by omega), ih j.val j.isLt]; ring

/-- The right mark forbids the last minor, so the output is its major parent. -/
def Piece.outputIndex (p : Piece) (blocked : Bool) : ℕ :=
  if blocked && p.reuseLast then p.length - 1 else p.length

def readPiece (p : Piece) (v x : ℕ) (b : Bool) :=
  pathValue p v x (p.outputIndex b)

/-- On the left, the blocked return suppresses paths from the older input.
Each index of this table describes one pair of restrictions on the SAME piece. -/
def portMass (p : Piece) (left right : Bool) : ℕ :=
  readPiece p 1 (if left then 0 else 1) right

structure Fork where
  e : ℕ
  q : ℕ
  d : ℕ
  e_pos : 0 < e
  q_min : 2 ≤ q
  d_pos : 0 < d

/-- Input states are the unrestricted inlet and the inlet with its final
minor forbidden. Physical gates form P, z=P+u, Z, T=Z+z, X, V=X+z. -/
def actualStep (f : Fork) (p : Piece) (inlet : Bool → ℕ) (out : Bool) :=
  let P := 2^f.e * inlet false
  let z := P + inlet true
  let Z := 2^f.q * P
  let T := Z + z
  let X := 2^f.d * T
  readPiece p (X + z) X out

inductive RootChoice
  | absent | alone | left | right | both
deriving DecidableEq, Repr

/-- All admissible root/child triples, with their activities scaled by
2^(e+q+d). A selected left or right child blocks its respective port. -/
def summand (f : Fork) (p : Piece) (h : Bool → ℕ) (out : Bool) : RootChoice → ℕ
  | .absent => 2^f.q * 2^f.e * 2^f.d * h false * portMass p false out
  | .alone => 2^f.e * 2^f.d * h false * portMass p false out
  | .left => 2^f.d * h true * portMass p false out
  | .right => 2^f.e * h false * portMass p true out
  | .both => h true * portMass p true out

def markedStep (f : Fork) (p : Piece) (h : Bool → ℕ) (out : Bool) :=
  [RootChoice.absent, .alone, .left, .right, .both].map (summand f p h out) |>.sum

/-- Equality holds at both outputs, so the next normalized block can demand
either inlet. The ordinary piece may have a single gate bearing both marks. -/
theorem actualStep_eq_markedStep (f : Fork) (p : Piece) (h : Bool → ℕ) :
    actualStep f p h = markedStep f p h := by
  funext b
  unfold actualStep markedStep summand portMass readPiece
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Bool.false_eq_true, ↓reduceIte, add_zero]
  rw [pathValue_linear p (i := p.outputIndex b), pathValue_linear p 1 1]
  ring

def runPhysical (h : Bool → ℕ) (blocks : List (Fork × Piece)) : Bool → ℕ :=
  blocks.foldl (fun old v => actualStep v.1 v.2 old) h

def runMarked (h : Bool → ℕ) (blocks : List (Fork × Piece)) : Bool → ℕ :=
  blocks.foldl (fun old v => markedStep v.1 v.2 old) h

theorem all_blocks (h : Bool → ℕ) (blocks : List (Fork × Piece)) :
    runPhysical h blocks = runMarked h blocks := by
  induction blocks generalizing h with
  | nil => rfl
  | cons head rest ih =>
    change runPhysical (actualStep head.1 head.2 h) rest = _
    rw [actualStep_eq_markedStep, ih]
    rfl

end KS.Blocks
