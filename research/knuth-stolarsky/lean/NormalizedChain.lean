import NormalizedPorts
import Mathlib.Tactic.Ring

/-! Unrestricted length compositions of normalized fork blocks. A selection
stores its physical choices, never just its summed exponent. This distinguishes
different lists of jumps that make the same contribution to the numerator. -/
namespace KS.NormalizedChain
open KS.Blocks KS.NormalizedPorts
noncomputable section

inductive Chain where
  | init (piece : Piece)
  | step (before : Chain) (fork : Fork) (piece : Piece)

inductive Selection where
  | init (gates : List Nat)
  | step (before : Selection) (root : RootChoice) (gates : List Nat)
deriving DecidableEq

def leftChosen : RootChoice → Bool
  | .left | .both => true
  | _ => false

def rightChosen : RootChoice → Bool
  | .right | .both => true
  | _ => false

def choices : List RootChoice := [.absent,.alone,.left,.right,.both]

/-- Loss paid for selecting the root and its chosen children. -/
def forkWeight (f : Fork) : RootChoice → Nat
  | .absent => 0
  | .alone => f.q
  | .left => f.q+f.e
  | .right => f.q+f.d
  | .both => f.q+f.e+f.d

def den (f : Fork) := f.e+f.q+f.d

def doublingCount : Chain → Nat
  | .init p => doubles p p.length
  | .step c f p => doublingCount c + den f + doubles p p.length

def size : Chain → Nat
  | .init p => p.length
  | .step c f p => size c + (den f+3) + p.length

def vertexCount : Chain → Nat
  | .init p => (gates p p.length).length
  | .step c _ p => vertexCount c + 3 + (gates p p.length).length

theorem budget (c : Chain) : vertexCount c + doublingCount c = size c := by
  induction c with
  | init => exact gate_count _ _
  | step c f p ih =>
    have pc := gate_count p p.length
    simp only [vertexCount,doublingCount,size]; omega

def valid : Chain → Bool → Selection → Prop
  | .init p,b,.init s => s ∈ selections p false b
  | .step c _ p,b,.step t r s => valid c (leftChosen r) t ∧ s∈selections p (rightChosen r) b
  | _,_,_ => False

def loss : Chain → Selection → Nat
  | .init p,.init s => (s.map (weight p)).sum
  | .step c f p,.step t r s => loss c t + forkWeight f r + (s.map (weight p)).sum
  | _,_ => 0

def programs : Chain → Bool → List Selection
  | .init p,b => (selections p false b).map Selection.init
  | .step c _ p,b => choices.flatMap (fun r => (programs c (leftChosen r)).flatMap
      (fun t => (selections p (rightChosen r) b).map (Selection.step t r)))

theorem mem_programs (c : Chain) (b : Bool) (x : Selection) : x∈programs c b ↔ valid c b x := by
  induction c generalizing b x with
  | init p => cases x <;> simp [valid,programs]
  | step c f p ih =>
    cases x with
    | init => simp [valid,programs]
    | step t r s =>
      have rmem : r∈choices := by cases r <;> decide
      simp [valid,programs,ih,rmem]

private theorem fork_fits (f : Fork) (r : RootChoice) : forkWeight f r≤den f := by
  cases r <;> simp [forkWeight,den] <;> omega

theorem loss_fits (c : Chain) (b : Bool) (x : Selection) (ok : valid c b x) :
    loss c x ≤ doublingCount c := by
  induction c generalizing x b with
  | init p =>
    cases x with
    | init s => exact loss_le p false p.length s ((mem_selections _ _ _ _).mp ok).1
    | step => contradiction
  | step c f p ih =>
    cases x with
    | init => contradiction
    | step t r s =>
      have x := ih _ _ ok.1
      have y := loss_le p (rightChosen r) p.length s ((mem_selections _ _ _ _).mp ok.2).1
      have z := fork_fits f r
      simp only [loss,doublingCount]; omega

def endpoint : Chain → Bool → Nat
  | .init p => portMass p false
  | .step c f p => actualStep f p (endpoint c)

def units (c : Chain) (s : Selection) := 2^(doublingCount c-loss c s)

private theorem scale_sum (xs : List X) (v : X → Nat) (k : Nat) :
    (xs.map (fun x => k*v x)).sum = k*(xs.map v).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.mul_add]

private theorem total_flat (xs : List X) (inner : X → List Y) (v : Y → Nat) :
    ((xs.flatMap inner).map v).sum = (xs.map (fun x => ((inner x).map v).sum)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem piece_fork (c : Chain) (f : Fork) (p : Piece) (r : RootChoice) (t : Selection)
    (s : List Nat) (b : Bool) (ot : t∈programs c (leftChosen r)) (os : s∈selections p (rightChosen r) b) :
    units (.step c f p) (.step t r s) =
      2^(den f-forkWeight f r)*units c t*NormalizedPorts.units p p.length s := by
  have h₁ := loss_fits c _ t ((mem_programs _ _ _).mp ot)
  have h₂ := loss_le p (rightChosen r) p.length s ((mem_selections _ _ _ _).mp os).1
  have h₃ := fork_fits f r
  simp only [units,NormalizedPorts.units,doublingCount,loss,←Nat.pow_add]
  congr 1
  omega

private theorem coeff (c : Chain) (f : Fork) (p : Piece) (b : Bool) (r : RootChoice) :
    summand f p (endpoint c) b r =
      2^(den f-forkWeight f r)*endpoint c (leftChosen r)*portMass p (rightChosen r) b := by
  have h0 : den f - forkWeight f .absent=f.q+f.e+f.d := by simp [den,forkWeight]; omega
  have h1 : den f - forkWeight f .alone=f.e+f.d := by simp only [den,forkWeight]; omega
  have h2 : den f - forkWeight f .left=f.d := by simp only [den,forkWeight]; omega
  have h3 : den f - forkWeight f .right=f.e := by simp only [den,forkWeight]; omega
  have h4 : den f - forkWeight f .both=0 := by simp only [den,forkWeight]; omega
  cases r <;> simp only [leftChosen,rightChosen,summand,h0,h1,h2,h3,h4,Nat.pow_add,pow_zero,one_mul]

/-- The unrestricted or right-blocked endpoint is the exact sum on one grid
over all globally compatible selections. Every fork imposes its own adjacent
port restrictions, which can meet on one ordinary gate. -/
theorem endpoint_expansion (c : Chain) (b : Bool) :
    endpoint c b = ((programs c b).map (units c)).sum := by
  induction c generalizing b with
  | init p =>
    change _ = (((selections p false b).map Selection.init).map _).sum
    rw [List.map_map]; exact port_expansion p false b
  | step c f p ih =>
    rw [endpoint,actualStep_eq_markedStep,markedStep,programs,total_flat]
    apply congrArg List.sum
    apply List.map_congr_left
    intro r _
    rw [coeff,port_expansion,ih,total_flat]
    let T := ((selections p (rightChosen r) b).map (NormalizedPorts.units p p.length)).sum
    let k := 2^(den f - forkWeight f r)
    calc
      _ = (k*T) * ((programs c (leftChosen r)).map (units c)).sum := by dsimp [k,T]; ring
      _ = _ := by
        rw [←scale_sum]
        apply congrArg List.sum
        apply List.map_congr_left
        intro t ht
        rw [List.map_map]
        calc
          _ = (k*units c t) * T := by ring
          _ = _ := by
            dsimp only [T]
            rw [←scale_sum]
            apply congrArg List.sum
            apply List.map_congr_left
            intro s hs
            exact (piece_fork c f p r t s b ht hs).symm

end
end KS.NormalizedChain
