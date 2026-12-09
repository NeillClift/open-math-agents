import NormalizedEndpoint
import Endpoint

/-! Extract the abstract star piece and both of its live ports from actual
indexed gates. Only the first gate in a slice may read the older input. -/
namespace KS.PhysicalPieces
open KS.Blocks KS.Endpoint KS.NormalizedChain
noncomputable section
open Classical

/-- Every addition in the slice uses its predecessor. Its other operand
lies within the slice or is its single allowed incoming return. -/
def Slice (a : Nat → Nat) (start n older : Nat) : Prop := ∀ j<n, ∃ s≤start+j,
  a (start+(j+1))=a (start+j)+a s ∧ (start≤s ∨ (j=0 ∧ s=older))

/-- The output port can suppress the last minor exactly when that gate is
a nondoubling. The unrestricted output is always the last gate. -/
def CanMark (a : Nat → Nat) (start n : Nat) (mark : Bool) : Prop :=
  mark=true → ∃ i, n=i+1 ∧ a (start+n)≠2*a (start+i)

def back (start n : Nat) (mark b : Bool) :=
  start + (if b && mark then n-1 else n)

private def minorIndex {a s n o} (sl : Slice a s n o) (i : Nat) :=
  if h : i<n then Classical.choose (sl i h) else s+i

private theorem chosen {a s n o} (sl : Slice a s n o) {i : Nat} (hi : i<n) :
    minorIndex sl i≤s+i ∧ a (s+(i+1))=a (s+i)+a (minorIndex sl i) ∧
      (s≤minorIndex sl i ∨ (i=0 ∧ minorIndex sl i=o)) := by
  simpa only [minorIndex, dif_pos hi] using Classical.choose_spec (sl i hi)

private def localParent {a s n o} (sl : Slice a s n o) (i : Nat) : Option (Fin (i+1)) :=
  if h : s≤minorIndex sl i then some ⟨minorIndex sl i-s,by
    by_cases hi : i<n
    · have := (chosen sl hi).1; omega
    · simp [minorIndex,hi]⟩ else none

def piece {a s n o} (sl : Slice a s n o) (b : Bool) (valid : CanMark a s n b) : Piece where
  length := n
  minor := localParent sl
  outside_first i hi none_ := by
    rcases (chosen sl hi).2.2 with old|outside
    · simp [localParent,old] at none_
    · exact outside.1
  reuseLast := b
  reuseValid hb := by
    obtain ⟨i,last,proper⟩ := valid hb
    refine ⟨i,last,?_⟩
    have gate := (chosen sl (show i<n by omega)).2.1
    unfold localParent
    split
    · intro h
      have eq := congrArg Fin.val (Option.some.inj h)
      change minorIndex sl i-s=i at eq
      have same : minorIndex sl i=s+i := by omega
      rw [same,←last] at gate
      omega
    · simp

theorem physical_read {a s n o} (sl : Slice a s n o) (b : Bool) (valid : CanMark a s n b)
    (out : Bool) : readPiece (piece sl b valid) (a s) (a o) out = a (back s n b out) := by
  have all (j : Nat) (bound : j≤n) : pathValue (piece sl b valid) (a s) (a o) j=a (s+j) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero => simp [pathValue]
      | succ j =>
        have c := chosen sl (show j<n by omega)
        rw [pathValue,ih _ (Nat.lt_succ_self _) (by omega), c.2.1]
        change _ + (match localParent sl j with | none => a o | some t => _) = _
        by_cases good : s≤minorIndex sl j
        · simp only [localParent,dif_pos good,Nat.add_left_cancel_iff]
          have eqn : s+(minorIndex sl j-s)=minorIndex sl j := by omega
          simpa only [eqn] using ih (minorIndex sl j-s) (by omega) (by omega)
        · obtain ⟨_,eq⟩ := c.2.2.resolve_left good
          have parent : localParent sl j=none := dif_neg good
          rw [parent,eq]
  apply all
  simp [Piece.outputIndex,piece]
  split <;> omega

def Tape (a : Nat→Nat) (s o : Nat) (b : Bool) := if b then a o else a s

def exitIndex (s : Nat) (f : Fork) := (s+f.e+1+f.q+1)+f.d+1

/-- Two physical outputs at the exact gate budget. For an interior
addition (Z+z)+Z, its canonical value 2Z+z is identical. The intervening
gate may differ while both live outputs and their indices agree. -/
def ForkAt (a : Nat → Nat) (s o : Nat) (f : Fork) : Prop :=
  let P := 2^f.e*a s
  let z := P+a o
  let X := 2^f.d*(2^f.q*P+z)
  a (exitIndex s f-1)=X ∧ a (exitIndex s f)=a (exitIndex s f-1)+z

/-- Join the physical fork and a following chronological piece. Either
output of the combined segment is the appropriate actual gate. -/
theorem read_fork {a s o} (f : Fork) (fork_ok : ForkAt a s o f) {n}
    (sl : Slice a (exitIndex s f) n (exitIndex s f-1)) (b : Bool)
    (valid : CanMark a (exitIndex s f) n b) :
    actualStep f (piece sl b valid) (Tape a s o) =
      Tape a (exitIndex s f+n) (back (exitIndex s f) n b true) := by
  obtain ⟨hx,hv⟩ := fork_ok
  funext out
  unfold actualStep
  simp only [Tape,Bool.false_eq_true,if_false,if_true]
  rw [←hx,←hv,physical_read]
  cases out <;> rfl

/-- A finite list of the preceding physical pieces, indexed by their final
gate and saved port. The constructor checks only the local tape equations. -/
inductive Cover (a : Nat → Nat) : Nat → Nat → Prop
  | first {n} (sl : Slice a 0 n 0) (b : Bool) (valid : CanMark a 0 n b) :
      Cover a n (back 0 n b true)
  | next {s o n} (prev : Cover a s o) (f : Fork) (fork_ok : ForkAt a s o f)
      (sl : Slice a (exitIndex s f) n (exitIndex s f-1)) (b : Bool)
      (valid : CanMark a (exitIndex s f) n b) :
      Cover a (exitIndex s f+n) (back (exitIndex s f) n b true)

theorem realizes {a L o} (cover : Cover a L o) (start : a 0=1) :
    ∃ c : Chain, size c=L ∧ endpoint c=Tape a L o := by
  induction cover with
  | first sl b valid =>
    refine ⟨.init (piece sl b valid),rfl,?_⟩
    funext out
    change readPiece _ 1 1 out=_
    rw [←start,physical_read]
    cases out <;> simp [back,Tape]
  | next prev f ok sl b valid ih =>
    obtain ⟨c,sz,end_⟩ := ih
    refine ⟨.step c f (piece sl b valid),?_,?_⟩
    · simp [size,sz,den,piece,exitIndex]; omega
    · change actualStep _ _ (endpoint c)=_
      rw [end_,read_fork f ok]

theorem covered_chain {n L a o} (hc : SiteChain n L a) (cover : Cover a L o) :
    Nat.log 2 n + Nat.clog 2 (Nat.digits 2 n).sum ≤ L := by
  obtain ⟨c,sz,ep⟩ := realizes cover hc.1
  apply (logarithmic_iff hc).mpr
  have end_ : endpoint c false=n := (congrFun ep false).trans hc.2.1
  simpa only [end_,sz] using KS.NormalizedChain.population_bound c

end
end KS.PhysicalPieces
