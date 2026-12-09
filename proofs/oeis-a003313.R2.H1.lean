import OMAReductions.R_oeis_a003313_R2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! ## Blocks -/
section

namespace KS.Blocks

structure Piece where
  length : ℕ

  minor : (i : ℕ) → Option (Fin (i+1))
  outside_first : ∀ i, i < length → minor i = none → i = 0
  reuseLast : Bool

  reuseValid : reuseLast = true → ∃ i, length = i+1 ∧ minor i ≠ some (Fin.last i)

def pathValue (p : Piece) (v x : ℕ) (i : ℕ) : ℕ :=
  match i with
  | 0 => v
  | i+1 => pathValue p v x i + match p.minor i with
    | none => x
    | some j => pathValue p v x j.val
termination_by i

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

def Piece.outputIndex (p : Piece) (blocked : Bool) : ℕ :=
  if blocked && p.reuseLast then p.length - 1 else p.length

def readPiece (p : Piece) (v x : ℕ) (b : Bool) :=
  pathValue p v x (p.outputIndex b)

def portMass (p : Piece) (left right : Bool) : ℕ :=
  readPiece p 1 (if left then 0 else 1) right

structure Fork where
  e : ℕ
  q : ℕ
  d : ℕ
  e_pos : 0 < e
  q_min : 2 ≤ q
  d_pos : 0 < d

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

def summand (f : Fork) (p : Piece) (h : Bool → ℕ) (out : Bool) : RootChoice → ℕ
  | .absent => 2^f.q * 2^f.e * 2^f.d * h false * portMass p false out
  | .alone => 2^f.e * 2^f.d * h false * portMass p false out
  | .left => 2^f.d * h true * portMass p false out
  | .right => 2^f.e * h false * portMass p true out
  | .both => h true * portMass p true out

def markedStep (f : Fork) (p : Piece) (h : Bool → ℕ) (out : Bool) :=
  [RootChoice.absent, .alone, .left, .right, .both].map (summand f p h out) |>.sum

theorem actualStep_eq_markedStep (f : Fork) (p : Piece) (h : Bool → ℕ) :
    actualStep f p h = markedStep f p h := by
  funext b
  unfold actualStep markedStep summand portMass readPiece
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Bool.false_eq_true, ↓reduceIte, add_zero]
  rw [pathValue_linear p (i := p.outputIndex b), pathValue_linear p 1 1]
  ring

end KS.Blocks

end

/-! ## PortGeometry -/
section

namespace KS.PortGeometry

structure Interval where
  lo : Int
  hi : Int
  ordered : lo ≤ hi
deriving DecidableEq

def meet (a b : Interval) : Prop := a.lo ≤ b.hi ∧ b.lo ≤ a.hi

theorem meet_comm (a b : Interval) : meet a b ↔ meet b a := and_comm

def locatedMeet {P : Type} (a b : P × Interval) : Prop := a.1 = b.1 ∧ meet a.2 b.2

end KS.PortGeometry

end

/-! ## NormalizedPorts -/
section

namespace KS.NormalizedPorts
open KS.Blocks KS.PortGeometry
noncomputable section
open Classical

def isDouble (p : Piece) (i : Nat) : Prop := p.minor i = some (Fin.last i)

def doubles (p : Piece) : Nat → Nat
  | 0 => 0
  | i+1 => doubles p i + if isDouble p i then 1 else 0

def inlet (p : Piece) (i : Nat) : Nat := (p.minor i).elim 0 Fin.val

def weight (p : Piece) (i : Nat) := doubles p (i+1)-doubles p (inlet p i)

def interval (p : Piece) (i : Nat) : Interval :=
  ⟨((p.minor i).elim 0 (fun j => j.val+1) : Nat), (i+1 : Nat), by
    cases h : p.minor i with
    | none => simp; omega
    | some j => have := j.isLt; simp; omega⟩

theorem outside_private (p : Piece) (i : Nat) :
    (interval p i).lo=0 ↔ p.minor i=none := by
  cases h : p.minor i <;> simp [interval,h]; omega

def gates (p : Piece) : Nat → List Nat
  | 0 => []
  | i+1 => if isDouble p i then gates p i else i::gates p i

theorem gate_mem (p : Piece) (i n : Nat) : i∈gates p n ↔ i< n ∧ ¬isDouble p i := by
  induction n with
  | zero => simp [gates]
  | succ n ih =>
    by_cases h : isDouble p n
    · simp only [gates,h,if_true,ih]; constructor
      · grind
      · rintro ⟨hx,hv⟩
        exact ⟨by by_contra! nh; have := (show i=n by omega); grind,hv⟩
    · simp only [gates,h,if_false,List.mem_cons,ih]
      grind

theorem gate_count (p : Piece) (n : Nat) : (gates p n).length+doubles p n=n := by
  induction n with
  | zero => rfl
  | succ n ih => by_cases h : isDouble p n <;> simp [gates,doubles,h] <;> omega

theorem doubles_mono (p : Piece) {i j : Nat} (h : i≤ j) : doubles p i≤ doubles p j := by
  induction j with
  | zero => simp_all
  | succ j ih =>
    by_cases eq : i=j+1
    · simp [eq]
    · exact (ih (by omega)).trans (Nat.le_add_right _ _)

def families (p : Piece) (blocked : Bool) : Nat → List (List Nat)
  | 0 => [[]]
  | i+1 => match p.minor i with
    | none => families p blocked i ++ (if blocked then [] else [[i]])
    | some j => if j.val=i then families p blocked i else
        families p blocked i ++ (families p blocked j.val).map (i::·)
termination_by n => n

def Valid (p : Piece) (left : Bool) (n : Nat) (s : List Nat) : Prop :=
  (∀ i∈s, i< n ∧ ¬isDouble p i ∧ (left=true → p.minor i≠none)) ∧
  s.Pairwise (fun i j => (interval p j).hi<(interval p i).lo)

private theorem valid_cons (p : Piece) (left : Bool) (n i : Nat) (s : List Nat) :
    Valid p left n (i::s) ↔ i< n ∧ ¬isDouble p i ∧ (left=true → p.minor i≠none) ∧
      Valid p left (inlet p i) s := by
  have inlet_le : inlet p i≤ i := by cases eq : p.minor i with
    | none => simp [inlet,eq]
    | some j => have := j.isLt; simp [inlet,eq]; omega
  have sep (j : Nat) : (interval p j).hi < (interval p i).lo ↔ j < inlet p i := by
    cases eq : p.minor i with
    | none => simp [interval,inlet,eq]; omega
    | some k => simp [interval,inlet,eq]
  simp only [Valid,List.forall_mem_cons,List.pairwise_cons,sep]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩
    exact ⟨a.1,a.2.1,a.2.2,fun j hj => ⟨c _ hj,(b _ hj).2⟩,d⟩
  · rintro ⟨lt,notD,allow,mem,ord⟩
    exact ⟨⟨⟨lt,notD,allow⟩,fun j hj => ⟨by have := (mem _ hj).1; omega,(mem _ hj).2⟩⟩,
      fun j hj => (mem _ hj).1,ord⟩

private theorem no_last (p : Piece) (left : Bool) (n : Nat) (s : List Nat)
    (none : n∉s) : Valid p left (n+1) s ↔ Valid p left n s := by
  constructor
  · rintro ⟨mem,order⟩
    refine ⟨fun i hi => ⟨?_,(mem _ hi).2⟩,order⟩
    have := (mem i hi).1
    have ne : i≠n := by rintro rfl; contradiction
    omega
  · rintro ⟨mem,order⟩
    exact ⟨fun i hi => ⟨Nat.lt_trans (mem _ hi).1 (Nat.lt_succ_self _),(mem _ hi).2⟩,order⟩

private theorem valid_zero (p : Piece) (left : Bool) (s : List Nat) :
    Valid p left 0 s ↔ s=[] := by
  cases s with
  | nil => simp [Valid]
  | cons x s => exact iff_of_false (fun h => Nat.not_lt_zero x (h.1 _ (by simp)).1) (by simp)

theorem mem_families (p : Piece) (left : Bool) (n : Nat) (s : List Nat) :
    s∈families p left n ↔ Valid p left n s := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    cases n with
    | zero => simp [families,valid_zero]
    | succ i =>
      have old (s : List Nat) : s∈families p left i ↔ Valid p left i s := ih i (by omega) s
      cases s with
      | nil => cases hm : p.minor i with
        | none => simp [families,hm,old,Valid]
        | some j => by_cases eq : j.val=i <;> simp [families,hm,eq,old,Valid]
      | cons k rest =>
        have earlier (h : Valid p left i (k::rest)) : k< i := (h.1 _ (by simp)).1
        have newest : i∈k::rest → Valid p left (i+1) (k::rest) → i=k := by
          intro in_ h
          obtain ⟨lt,_,_,tail⟩ := (valid_cons p left _ _ _).mp h
          rcases List.mem_cons.mp in_ with eq|inR
          · exact eq
          · have := (tail.1 _ inR).1
            have le : inlet p k ≤ k := by cases hk : p.minor k with
              | none => simp [inlet,hk]
              | some j => have := j.isLt; simp [inlet,hk]; omega
            omega
        by_cases same : k=i
        · subst k
          have no : ¬Valid p left i (i::rest) := fun h => Nat.lt_irrefl _ (earlier h)
          cases hm : p.minor i with
          | none => cases left <;> simp [families,hm,old,no,valid_cons,isDouble,inlet,valid_zero]
          | some j =>
            have down := ih j.val j.isLt rest
            have jd : j=Fin.last i ↔ j.val=i := by simp [Fin.ext_iff]
            by_cases e : j.val=i <;> simp [families,hm,e,old,no,valid_cons,isDouble,inlet,down,jd]
        · have reduce : Valid p left (i+1) (k::rest) ↔ Valid p left i (k::rest) := by
            constructor
            · intro h
              exact (no_last p left i _ (fun hi => same (newest hi h).symm)).mp h
            · intro h
              exact ⟨fun a ha => ⟨Nat.lt_trans (h.1 _ ha).1 (Nat.lt_succ_self _),(h.1 _ ha).2⟩,h.2⟩
          cases hm : p.minor i with
          | none => cases left <;> simp [families,hm,old,reduce,same]
          | some j => by_cases e : j.val=i <;> simp [families,hm,e,old,reduce,Ne.symm same]
theorem families_nodup (p : Piece) (left : Bool) (n : Nat) : (families p left n).Nodup := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [families]
    | succ i =>
      have old := ih i (by omega)
      have none (xs : List Nat) : i::xs ∉ families p left i :=
        fun h => Nat.lt_irrefl _ (((mem_families _ _ _ _).mp h).1 _ (by simp)).1
      cases hm : p.minor i with
      | none =>
        cases left <;> simp [families,hm,List.nodup_append,old]
        rintro a ha rfl; exact none [] ha
      | some j =>
        by_cases eq : j.val=i
        · simp [families,hm,eq,old]
        · simp only [families,hm,eq,if_false,List.nodup_append]
          refine ⟨old,List.Pairwise.map _ (fun _ _ n h => n (List.cons.inj h).2) (ih j.val j.isLt),?_⟩
          rintro s hv t ht rfl
          obtain ⟨v,_,rfl⟩ := List.mem_map.mp ht
          exact none _ hv

private theorem inlet_le (p : Piece) (i : Nat) : inlet p i≤ i := by
  cases h : p.minor i with
  | none => simp [inlet,h]
  | some j => have := j.isLt; simp [inlet,h]; omega

theorem loss_le (p : Piece) (left : Bool) (n : Nat) (s : List Nat) (valid : Valid p left n s) :
    (s.map (weight p)).sum ≤ doubles p n := by
  induction s generalizing n with
  | nil => simp
  | cons i s ih =>
    obtain ⟨lt,_,_,tail⟩ := (valid_cons _ _ _ _ _).mp valid
    have sub := ih _ tail
    have le := doubles_mono p (show inlet p i≤ i+1 by have := inlet_le p i; omega)
    have le' : doubles p (i+1) ≤ doubles p n := doubles_mono p lt
    change (doubles p (i+1)-doubles p (inlet p i))+(s.map (weight p)).sum≤ doubles p n
    exact (Nat.add_le_add_left sub _).trans (by rw [Nat.sub_add_cancel le]; exact le')

def units (p : Piece) (n : Nat) (s : List Nat) := 2^(doubles p n - (s.map (weight p)).sum)
def numerator (p : Piece) (left : Bool) (n : Nat) :=
  ((families p left n).map (units p n)).sum

private theorem two_sums (xs : List X) (f : X → Nat) :
    (xs.map (fun x => f x+f x)).sum = (xs.map f).sum+(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

theorem path_value (p : Piece) (left : Bool) (n : Nat) :
    pathValue p 1 (if left then 0 else 1) n = numerator p left n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [pathValue,numerator,families,units,doubles]
    | succ i =>
      have old := ih i (by omega)
      cases hm : p.minor i with
      | none =>
        have same : doubles p (i+1)=doubles p i := by simp [doubles,isDouble,hm]
        have uni : units p (i+1) = units p i := by funext s; simp [units,same]
        have just : units p i [i]=1 := by simp [units,weight,inlet,hm,doubles]
        cases left <;> simp only [Bool.false_eq_true,if_false,if_true] at old ⊢ <;>
          simp [pathValue,hm,old,numerator,families,uni,just]
      | some j =>
        have dj : j=Fin.last i ↔ j.val=i := by simp [Fin.ext_iff]
        by_cases eq : j.val=i
        · have same : doubles p (i+1)=doubles p i+1 := by simp [doubles,isDouble,hm,dj,eq]
          simp only [pathValue,hm,eq,old,numerator,families,if_true]
          rw [←two_sums]
          apply congrArg List.sum
          apply List.map_congr_left; intro s hs
          have fits := loss_le p left i s ((mem_families _ _ _ _).mp hs)
          have fix : doubles p (i+1)-(s.map (weight p)).sum =
              (doubles p i-(s.map (weight p)).sum)+1 := by omega
          simp [units,fix,Nat.pow_succ,Nat.mul_two]
        · have down := ih j.val j.isLt
          have same : doubles p (i+1)=doubles p i := by simp [doubles,isDouble,hm,dj,eq]
          have uni : units p (i+1) = units p i := by funext s; simp [units,same]
          simp only [pathValue,hm,old,down,numerator,families,eq,if_false,uni,List.map_append,
            List.sum_append,List.map_map,Nat.add_right_inj]
          apply congrArg List.sum
          apply List.map_congr_left; intro s hs
          have fits := loss_le p left j.val s ((mem_families _ _ _ _).mp hs)
          have hle := doubles_mono p (show j.val≤ i by have := j.isLt; omega)
          simp only [Function.comp_apply,units,List.map_cons,List.sum_cons,weight,same,inlet,hm,Option.elim_some]
          congr 1
          omega

def selections (p : Piece) (left right : Bool) := families p left (p.outputIndex right)

theorem mem_selections (p : Piece) (left right : Bool) (s : List Nat) :
    s∈selections p left right ↔ Valid p left p.length s ∧
      ((right && p.reuseLast)=true → p.length-1∉s) := by
  rw [selections,mem_families,Piece.outputIndex]
  by_cases yes : (right && p.reuseLast)=true
  · obtain ⟨n,len,_⟩ := p.reuseValid (Bool.and_eq_true_iff.mp yes).2
    simp only [yes,if_true,len,Nat.add_one_sub_one,true_implies]
    constructor
    · intro h
      have absent : n∉s := fun hn => Nat.lt_irrefl _ (h.1 _ hn).1
      exact ⟨(no_last p left n s absent).mpr h,absent⟩
    · rintro ⟨h,absent⟩; exact (no_last p left n s absent).mp h
  · simp [yes]

theorem output_doubles (p : Piece) (right : Bool) : doubles p (p.outputIndex right)=doubles p p.length := by
  rw [Piece.outputIndex]
  split
  · rename_i yes
    obtain ⟨n,len,no⟩ := p.reuseValid (Bool.and_eq_true_iff.mp yes).2
    simp [len,doubles,isDouble,no]
  · rfl

theorem port_expansion (p : Piece) (left right : Bool) :
    portMass p left right = ((selections p left right).map (units p p.length)).sum := by
  rw [portMass,readPiece,path_value,numerator]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  simp [units,output_doubles]

end
end KS.NormalizedPorts

end

/-! ## NormalizedChain -/
section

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

private theorem fork_fits (f : Fork) (r : RootChoice) : forkWeight f r≤ den f := by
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

end

/-! ## Roles -/
section

namespace KS.Marked

structure Trace where
  residual : Nat
  binade : Nat
  light : List (Nat × Nat)
  deriving DecidableEq, Repr

def traces : List Trace := [
  ⟨0,1,[(1,0),(1,0)]⟩,
  ⟨0,1,[(1,0),(1,0),(1,1)]⟩,
  ⟨0,1,[(1,0),(1,1),(1,0)]⟩,
  ⟨0,1,[(1,0),(1,2),(1,0)]⟩,
  ⟨0,1,[(1,1),(1,0),(1,0)]⟩,
  ⟨0,1,[(1,2),(1,0),(1,0)]⟩,
  ⟨0,1,[(1,0),(1,0),(2,0)]⟩,
  ⟨0,1,[(1,0),(1,1),(3,2),(3,0)]⟩,
  ⟨0,1,[(1,1),(1,0),(3,2),(3,0)]⟩,
  ⟨0,1,[(1,0),(2,0),(3,2),(3,0)]⟩,
  ⟨0,2,[(1,0),(1,0),(1,0),(1,0)]⟩,
  ⟨2,2,[(1,0)]⟩,
  ⟨2,2,[(1,0),(1,1)]⟩,
  ⟨2,2,[(1,1),(1,0)]⟩,
  ⟨2,2,[(1,2),(1,0)]⟩,
  ⟨2,2,[(1,0),(2,0)]⟩,
  ⟨2,2,[(1,1),(3,2),(3,0)]⟩,
  ⟨2,2,[(2,0),(3,2),(3,0)]⟩,
  ⟨2,3,[(1,0),(1,0),(1,0)]⟩,
  ⟨3,3,[(1,0),(1,0)]⟩,
  ⟨3,3,[(1,0),(3,2),(3,0)]⟩,
  ⟨4,3,[(1,1)]⟩,
  ⟨4,3,[(2,0)]⟩,
  ⟨4,4,[(1,0),(1,0)]⟩,
  ⟨5,4,[(1,0)]⟩,
  ⟨5,4,[(3,2),(3,0)]⟩,
  ⟨6,5,[(1,0)]⟩]

structure Role where
  root : Nat
  first : Nat
  second : Option Nat
  deriving DecidableEq, Repr

def Role.slots (p : Role) : List Nat :=
  p.root :: p.first :: p.second.toList

def entry (t : Trace) (i : Nat) := t.light[i]?.getD (0,0)

def permitted (t : Trace) (p : Role) : Bool :=
  let root := entry t p.root
  let first := entry t p.first
  decide (root.1 ≥ 2 ∧ root.2 = 0 ∧ p.first ≠ p.root ∧ first.2 ≤ 1) &&
    match p.second with
    | none => true
    | some j => decide (p.first < j ∧ j ≠ p.root ∧ (entry t j).2 ≤ 1)

def Admissible (t : Trace) (p : Role) : Prop :=
  p.root < t.light.length ∧ p.first < t.light.length ∧
    (∀ j ∈ p.second.toList, j < t.light.length) ∧ permitted t p = true

private def candidates (t : Trace) : List Role :=
  let pos := List.range t.light.length
  pos.flatMap fun r => pos.flatMap fun c =>
    (none :: pos.map some).map fun d => ⟨r,c,d⟩

def roles (t : Trace) : List Role := (candidates t).filter (permitted t)

theorem mem_roles_iff (t : Trace) (p : Role) :
    p ∈ roles t ↔ Admissible t p := by
  rcases p with ⟨r,c,d⟩
  cases d <;> simp [roles, candidates, Admissible, List.mem_flatMap, List.mem_map,
    List.mem_range, and_assoc] <;> (
    constructor
    · rintro ⟨⟨_, h₁, _, h₂, _, h₃, rfl, rfl, rfl⟩, h⟩
      exact ⟨h₁,h₂,h₃,h⟩
    · rintro ⟨h₁,h₂,h₃,h⟩
      exact ⟨⟨r,h₁,c,h₂,_,h₃,rfl,rfl,rfl⟩,h⟩)

def overlap (p q : Role) : Bool :=
  p.slots.any fun i => q.slots.contains i

def seed (t : Trace) : Bool :=
  let e := t.binade + (t.light.map fun x => x.1 + x.2).sum
  decide (6 ≤ e ∧ e * 2^t.binade ≤ 2^(t.light.length + 1 + t.residual))

def heavyChild (t : Trace) (p : Role) : Bool := seed t && p.second.isNone

def oneRemaining (t : Trace) (p : Role) : Bool :=
  let rest := (List.range t.light.length).filter fun i => !p.slots.contains i
  seed t && p.second.isSome && t.residual == 0 && t.binade == 1 &&
    rest.map (entry t) == [(3,2)]

def twoSingletons (t : Trace) (p : Role) : Bool :=
  t.residual == 0 && t.binade == 1 && t.light.take 2 == [(1,0),(1,0)] &&
    decide (2 ≤ p.root)

def firstOnEdge (t : Trace) (p : Role) : Bool :=
  t.residual == 2 && t.binade == 2 && t.light.head? == some (1,0) &&
    p.root == 1 && p.first == 0 && p.second.isNone

def closure (t : Trace) (p : Role) : Bool :=
  heavyChild t p || oneRemaining t p || twoSingletons t p || firstOnEdge t p

private theorem rows_checked :
    traces.all (fun t => (roles t).all fun p =>
      closure t p && (roles t).all (overlap p)) = true := by decide

theorem marked_classification {t : Trace} (ht : t ∈ traces) {p : Role}
    (hp : Admissible t p) :
    heavyChild t p = true ∨ oneRemaining t p = true ∨
    twoSingletons t p = true ∨ firstOnEdge t p = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp rows_checked t ht) p
    ((mem_roles_iff t p).mpr hp)
  have hc := (Bool.and_eq_true_iff.mp h).1
  simpa [closure, or_assoc] using hc

theorem any_two_overlap {t : Trace} (ht : t ∈ traces) {p q : Role}
    (hp : Admissible t p) (hq : Admissible t q) : overlap p q = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp rows_checked t ht) p
    ((mem_roles_iff t p).mpr hp)
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 q ((mem_roles_iff t q).mpr hq)

end KS.Marked

end

/-! ## Propagation -/
section

namespace KS.Propagation

def population (n : Nat) : Nat :=
  if h : n = 0 then 0 else population (n / 2) + n % 2
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

@[simp] theorem population_zero : population 0 = 0 := by
  rw [population]
  simp

theorem population_step (n : Nat) :
    population n = population (n / 2) + n % 2 := by
  by_cases h : n = 0
  · simp [h]
  · conv => lhs; rw [population]
    simp [h]

theorem population_width (e : Nat) :
    (∀ n, n < 2 ^ e → population n ≤ e) ∧
    (∀ n, n + 1 < 2 ^ e → population n < e) := by
  induction e with
  | zero =>
    constructor
    · intro n h
      have : n = 0 := by simpa using h
      simp [this]
    · intro n h
      simp at h
  | succ e ih =>
    constructor
    · intro n h
      rw [Nat.pow_succ] at h
      have hw := ih.1 (n / 2) (by omega)
      rw [population_step n]
      omega
    · intro n h
      rw [Nat.pow_succ] at h
      rw [population_step n]
      by_cases he : n % 2 = 0
      · have hw := ih.1 (n / 2) (by omega)
        omega
      · have hw := ih.2 (n / 2) (by omega)
        omega

theorem ones_lower_bound (n : Nat) : 2 ^ population n ≤ n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · simp [h]
    · have step := ih (n / 2) (Nat.div_lt_self (by omega) (by decide))
      rw [population_step n]
      by_cases low : n % 2 = 0
      · rw [low, Nat.add_zero]
        omega
      · have low' : n % 2 = 1 := by omega
        rw [low', Nat.pow_succ]
        omega

private theorem weight_with_carry (s : Nat) :
    ∀ a b c : Nat, c ≤ 1 → a + b + c = s →
    population s ≤ population a + population b + c := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro a b c hc hs
    by_cases small : s ≤ 1
    · have atMostOne : ∀ x, x ≤ 1 → population x = x := by
        intro x hx
        by_cases h : x = 0
        · simp [h]
        · have : x = 1 := by omega
          simp [this, population_step 1]
      rw [atMostOne s small, atMostOne a (by omega), atMostOne b (by omega)]
      omega
    · let carry := (a % 2 + b % 2 + c) / 2
      have carryBit : carry ≤ 1 := by dsimp [carry]; omega
      have split : a / 2 + b / 2 + carry = s / 2 := by dsimp [carry]; omega
      have halved := ih (s / 2) (by omega) (a / 2) (b / 2) carry carryBit split
      have low : s % 2 + carry ≤ a % 2 + b % 2 + c := by dsimp [carry]; omega
      have sa := population_step a
      have sb := population_step b
      have ss := population_step s
      omega

theorem population_add_le (a b : Nat) :
    population (a+b) ≤ population a + population b := by
  simpa using weight_with_carry (a+b) a b 0 (by decide) (by simp)

theorem population_leading (k n : Nat) (h : n < 2 ^ k) :
    population (2 ^ k + n) = population n + 1 := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    subst n
    simp [population_step 1]
  | succ k ih =>
    rw [Nat.pow_succ] at h ⊢
    have hd : (2 ^ k * 2 + n) / 2 = 2 ^ k + n / 2 := by omega
    have hm : (2 ^ k * 2 + n) % 2 = n % 2 := by omega
    conv => lhs; rw [population_step, hd, hm, ih (n / 2) (by omega)]
    conv => rhs; rw [population_step n]
    omega

theorem population_scale (s n : Nat) :
    population (2 ^ s * n) = population n := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.pow_succ]
    have he : 2 ^ s * 2 * n = 2 * (2 ^ s * n) := by
      simp [Nat.mul_comm, Nat.mul_left_comm]
    rw [he, population_step]
    simpa using ih

theorem terminal_population {whole lead E linkCap : Nat}
    (enters : 2 ^ lead ≤ whole) (sameBinade : whole < 2 ^ lead + 2 ^ lead)
    (excess : whole + 1 ≤ 2 ^ lead + linkCap)
    (proper : linkCap < 2 ^ E) :
    population whole ≤ E := by
  let tail := whole - 2 ^ lead
  have join : 2 ^ lead + tail = whole := by dsimp [tail]; omega
  have width : tail < 2 ^ lead := by dsimp [tail]; omega
  have strict : tail + 1 < 2 ^ E := by dsimp [tail]; omega
  have ht := (population_width E).2 tail strict
  have hb := population_leading lead tail width
  rw [join] at hb
  omega

private theorem pair_too_light {grid a b d : Nat}
    (gridPos : 0 < grid) (ordered : a ≤ b) (shared : d ≤ 4)
    (shift : 2 * grid ≤ d * a) :
    (grid - 1) * (a + b + 1) < d * a * b := by
  have hd := Nat.mul_le_mul_right a shared
  have hgrid : grid ≤ 2 * b := by omega
  have small := Nat.mul_le_mul_left (grid-1) (show a+b+1 ≤ 2*b+1 by omega)
  have large := Nat.mul_le_mul_right b shift
  have hg : grid - 1 + 1 = grid := by omega
  have expand : (grid-1) * (2*b) + 2*b = grid * (2*b) := by
    calc
      _ = (grid-1+1) * (2*b) := by simp [Nat.add_mul]
      _ = _ := by rw [hg]
  have rearrange : grid * (2*b) = 2*grid*b := by
    simp [Nat.mul_comm, Nat.mul_left_comm]
  have hs : (grid-1) * (2*b+1) = (grid-1) * (2*b) + (grid-1) := by
    rw [Nat.mul_add, Nat.mul_one]
  omega

theorem last_two_shift {E a b d : Nat} (order : a ≤ b) (shared : d ≤ 2)
    (reaches :
      2^E * (2^d * 2^a * 2^b) ≤
      (2^E - 1) * (2^d * 2^a * 2^b + (2^a + 2^b + 1))) :
    a + d ≤ E := by
  by_cases h : a + d ≤ E
  · exact h
  exfalso
  have hE : E+1 ≤ d+a := by omega
  have hshift := Nat.pow_le_pow_right (by decide : 0 < 2) hE
  rw [Nat.pow_succ, Nat.pow_add] at hshift
  have ord := Nat.pow_le_pow_right (by decide : 0 < 2) order
  have dsmall : 2^d ≤ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) shared
  have hp : 0 < 2 ^ E := Nat.pow_pos (by decide)
  have tooSmall := pair_too_light hp ord dsmall (by omega)
  let base := 2^d * 2^a * 2^b
  have hg : 2^E - 1 + 1 = 2^E := by omega
  have expand : (2^E-1) * base + base = 2^E * base := by
    calc
      _ = (2^E-1+1) * base := by simp [Nat.add_mul]
      _ = _ := by rw [hg]
  change 2^E * base ≤ (2^E-1) * (base + _) at reaches
  rw [Nat.mul_add] at reaches
  change _ < base at tooSmall
  omega

def geometricNumerator (K : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 => geometricNumerator K j * (K^(2^j) + 1)

def prefixSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => prefixSum f n + f n

private theorem sum_le_uniform {f : Nat → Nat} (n cap : Nat)
    (each : ∀ i, i < n → f i ≤ cap) : prefixSum f n ≤ n*cap := by
  induction n <;> grind [prefixSum, Nat.succ_mul]

private theorem threshold_lower {E : Nat} (large : 6 ≤ E) (n : Nat) :
    E+(n+2)*(E+(n+2))+2*(n+1) ≤ 2^(n+2)*E := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    have powStep : 2^(n+2+1)*E = 2*(2^(n+2)*E) := by
      rw [Nat.pow_succ]; simp [Nat.mul_comm, Nat.mul_left_comm]
    have delta : E+(n+1+2)*(E+(n+1+2))+2*(n+1+1) =
        (E+(n+2)*(E+(n+2))+2*(n+1)) + E+2*n+7 := by grind
    have room : E+2*n+7 ≤ E+(n+2)*(E+(n+2))+2*(n+1) := by
      have hf := Nat.mul_le_mul (show 2 ≤ n+2 by omega) (show 6 ≤ E+(n+2) by omega)
      omega
    change E+(n+1+2)*(E+(n+1+2))+2*(n+1+1) ≤ 2^(n+2+1)*E
    rw [delta, powStep]
    omega

private theorem later_shift_lower {E q : Nat} (s : Nat → Nat) (large : 6 ≤ E)
    (inversion : ∀ i j, i < j → j ≤ q → s i ≤ s j + 2)
    (fails : ∀ h, 0 < h → h ≤ q → 2^h * E < E + prefixSum s h)
    (n : Nat) (inside : n+2 ≤ q) :
    E+(n+2)+1 ≤ s (n+1) := by
  have pref := sum_le_uniform (f := s) (n+1) (s (n+1)+2)
    (fun i hi => inversion i (n+1) hi (by omega))
  have lo := threshold_lower large n
  have hi := fails (n+2) (by omega) inside
  change 2^(n+2)*E < E+(prefixSum s (n+1)+s (n+1)) at hi
  by_cases enough : E+(n+2)+1 ≤ s (n+1)
  · exact enough
  have weak : s (n+1) ≤ E + (n+2) := by omega
  have m := Nat.mul_le_mul_left (n+1) (show s (n+1)+2 ≤ E+(n+2)+2 by omega)
  have ident : (n+1)*(E+(n+2)+2) + (E+(n+2)) =
      (n+2)*(E+(n+2)) + 2*(n+1) := by grind
  omega

def units (B s : Nat) : Nat := 2^(B-s)

private theorem units_antitone {B i j : Nat} (h : i ≤ j) :
    units B j ≤ units B i :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

private theorem units_double {B i : Nat} (h : i < B) :
    units B i = 2 * units B (i+1) := by
  have eq : B-i = (B-(i+1))+1 := by omega
  simp [units, eq, Nat.pow_succ, Nat.mul_comm]

private theorem short_activity_sum {E B : Nat} (s : Nat → Nat) (n : Nat)
    (width : E+(n+1)+1 ≤ B) (first : E+1 ≤ s 0)
    (later : ∀ j, j < n → E+(j+2)+1 ≤ s (j+1)) :
    prefixSum (fun i => units B (s i)) (n+1) + units B (E+(n+1)+1) ≤
    units B (E+1) + units B (E+2) := by
  induction n with
  | zero =>
    simp only [prefixSum, Nat.zero_add]
    exact Nat.add_le_add_right (units_antitone first) _
  | succ n ih =>
    have before := ih (by omega) (fun j hj => later j (by omega))
    have part := units_antitone (B:=B) (later n (by omega))
    have half := units_double (B:=B) (i:=E+(n+1)+1) (by omega)
    have ix : E+(n+1)+1+1 = E+(n+2)+1 := by omega
    rw [ix] at half
    change prefixSum _ (n+1) + units B (s (n+1)) + units B (E+(n+2)+1) ≤ _
    omega

theorem multi_shift_advance {E B q : Nat} (s : Nat → Nat) (large : 6 ≤ E)
    (many : 2 ≤ q) (width : E+q+1 ≤ B)
    (inversion : ∀ i j, i < j → j ≤ q → s i ≤ s j + 2)
    (reaches : units B E ≤ prefixSum (fun i => units B (s i)) (q+1)) :
    ∃ h, 0 < h ∧ h ≤ q ∧ E + prefixSum s h ≤ 2^h * E := by
  by_cases good : ∃ h, 0 < h ∧ h ≤ q ∧ E + prefixSum s h ≤ 2^h * E
  · exact good
  exfalso
  have fails (h : Nat) (pos : 0 < h) (end_ : h ≤ q) :
      2^h * E < E + prefixSum s h := by
    by_cases ok : E + prefixSum s h ≤ 2^h * E
    · exact False.elim (good ⟨h,pos,end_,ok⟩)
    omega
  have first := fails 1 (by decide) (by omega)
  simp [prefixSum] at first
  have lastLarge : E+2 ≤ s q := by
    have f := inversion 0 q (by omega) (by omega)
    have g := inversion 1 q (by omega) (by omega)
    have bad := fails 2 (by decide) many
    simp [prefixSum] at bad
    omega
  have lastCap := units_antitone (B:=B) lastLarge
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  have sum := short_activity_sum (E:=E) (B:=B) s n width (by omega)
    (fun j hj => later_shift_lower s large inversion fails j (by omega))
  have halfE := units_double (B:=B) (i:=E) (by omega)
  have quarter := units_double (B:=B) (i:=E+1) (by omega)
  change units B (E+1) = 2 * units B (E+2) at quarter
  change units B (s (n+1)) ≤ units B (E+2) at lastCap
  have spare : 0 < units B (E+(n+1)+1) := Nat.pow_pos (by decide)
  change units B E ≤ prefixSum _ (n+1) + units B (s (n+1)) at reaches
  omega

private theorem units_recover {B i : Nat} (h : i ≤ B) :
    units B i * 2^i = 2^B := by
  unfold units
  rw [← Nat.pow_add, show B-i+i = B by omega]

private theorem increment_cap {m next B w : Nat} (fits : w ≤ B)
    (below : m ≤ 2^B) (factor : next * 2^w ≤ m * (2^w+1)) :
    next ≤ m + units B w := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^w from Nat.pow_pos (by decide))
  rw [Nat.add_mul, units_recover fits]
  rw [Nat.mul_add, Nat.mul_one] at factor
  omega

private theorem total_increment (mass add : Nat → Nat) (n : Nat)
    (step : ∀ i, i < n → mass (i+1) ≤ mass i + add i) :
    mass n ≤ mass 0 + prefixSum add n := by
  induction n <;> grind [prefixSum]

theorem multi_shift_from_prefix_masses {E B q : Nat} (s mass : Nat → Nat)
    (large : 6 ≤ E) (many : 2 ≤ q) (width : E+q+1 ≤ B)
    (fits : ∀ i, i ≤ q → s i ≤ B)
    (inversion : ∀ i j, i < j → j ≤ q → s i ≤ s j + 2)
    (deficit : mass 0 + units B E ≤ 2^B)
    (proper : ∀ i, i ≤ q → mass i ≤ 2^B)
    (step : ∀ i, i ≤ q → mass (i+1) * 2^(s i) ≤ mass i * (2^(s i)+1))
    (enters : 2^B ≤ mass (q+1)) :
    ∃ h, 0 < h ∧ h ≤ q ∧ E + prefixSum s h ≤ 2^h * E := by
  apply multi_shift_advance s large many width inversion
  have allSteps := total_increment mass (fun i => units B (s i)) (q+1)
    (fun i hi => increment_cap (fits i (by omega)) (proper i (by omega)) (step i (by omega)))
  omega

private theorem unscale_reaches {B E m whole base extra : Nat} (width : E ≤ B)
    (deficit : m + units B E ≤ 2^B) (enters : 2^B ≤ whole)
    (joint : whole*base ≤ m*(base+extra)) :
    2^E * base ≤ (2^E-1) * (base+extra) := by
  let unit := units B E
  have pos : 0 < unit := Nat.pow_pos (by decide)
  have expand : unit * 2^E = 2^B := units_recover width
  have gridPos : 0 < 2^E := Nat.pow_pos (by decide)
  have recover : unit*(2^E-1)+unit = 2^B := by
    calc
      _ = unit*(2^E-1+1) := by simp [Nat.mul_add]
      _ = _ := by rw [show 2^E-1+1 = 2^E by omega]; exact expand
  change m + unit ≤ 2^B at deficit
  have pay : m ≤ unit*(2^E-1) := by omega
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    unit*(2^E*base) = 2^B*base := by rw [← Nat.mul_assoc, expand]
    _ ≤ whole*base := Nat.mul_le_mul_right _ enters
    _ ≤ m*(base+extra) := joint
    _ ≤ (unit*(2^E-1))*(base+extra) := Nat.mul_le_mul_right _ pay
    _ = unit*((2^E-1)*(base+extra)) := Nat.mul_assoc _ _ _

theorem propagate_exponent (exp : Nat → Nat) (t last : Nat) (range : t ≤ last)
    (advance : ∀ i, t ≤ i → i < last → ∃ j, i < j ∧ j ≤ last ∧
      exp j ≤ 2^(j-i) * exp i) :
    exp last ≤ 2^(last-t) * exp t := by
  by_cases done_ : t = last
  · simp [done_]
  obtain ⟨j, forward, beforeLast, growth⟩ := advance t (by omega) (by omega)
  have rest := propagate_exponent exp j last beforeLast
    (fun i start finish => advance i (by omega) finish)
  calc
    exp last ≤ 2^(last-j) * exp j := rest
    _ ≤ 2^(last-j) * (2^(j-t) * exp t) := Nat.mul_le_mul_left _ growth
    _ = 2^(last-t) * exp t := by
      rw [← Nat.mul_assoc, ← Nat.pow_add, show last-j+(j-t) = last-t by omega]
termination_by last - t
decreasing_by omega

structure SuffixBounds (t last : Nat) where
  B : Nat
  exp : Nat → Nat
  shift : Nat → Nat
  mass : Nat → Nat
  width : ∀ i, t ≤ i → i < last → exp i+(last-i)+1 ≤ B
  fits : ∀ i, t ≤ i → i ≤ last → shift i ≤ B
  exponentStep : ∀ i, t ≤ i → i < last → exp (i+1) = exp i + shift i
  inversion : ∀ i j, t ≤ i → i < j → j ≤ last → shift i ≤ shift j + 2
  deficit : ∀ i, t ≤ i → i ≤ last → mass i + units B (exp i) ≤ 2^B
  factor : ∀ i, t ≤ i → i ≤ last →
    mass (i+1) * 2^(shift i) ≤ mass i * (2^(shift i)+1)
  enters : 2^B ≤ mass (last+1)
  pair : ∀ i, t ≤ i → i+1 = last → ∃ a b d : Nat, a ≤ b ∧ d ≤ 2 ∧
    shift i = a+d ∧
    mass (last+1) * (2^d * 2^a * 2^b) ≤
      mass i * (2^d * 2^a * 2^b + (2^a + 2^b + 1))

private theorem exponent_window {t last : Nat} (g : SuffixBounds t last)
    (i h : Nat) (start : t ≤ i) (stop : i+h ≤ last) :
    g.exp (i+h) = g.exp i + prefixSum (fun j => g.shift (i+j)) h := by
  induction h with
  | zero => simp [prefixSum]
  | succ h ih =>
    change g.exp ((i+h)+1) = g.exp i + (prefixSum _ h + g.shift (i+h))
    rw [g.exponentStep (i+h) (by omega) (by omega), ih (by omega), Nat.add_assoc]

theorem SuffixBounds.advance {t last : Nat} (g : SuffixBounds t last)
    (seedLarge : 6 ≤ g.exp t) (i : Nat) (start : t ≤ i) (stop : i < last) :
    ∃ j, i < j ∧ j ≤ last ∧ g.exp j ≤ 2^(j-i) * g.exp i := by
  have wide := g.width i start stop
  have deficit := g.deficit i start (by omega)
  have prev := exponent_window g t (i-t) (by omega) (by omega)
  rw [show t+(i-t)=i by omega] at prev
  have large : 6 ≤ g.exp i := by omega
  by_cases atPair : i+1 = last
  · obtain ⟨a,b,d,ordered,shared,first,joint⟩ := g.pair i start atPair
    have crosses := unscale_reaches (by omega : g.exp i ≤ g.B) deficit g.enters joint
    have jump := last_two_shift ordered shared crosses
    have next := g.exponentStep i start stop
    rw [first] at next
    refine ⟨i+1, by omega, by omega, ?_⟩
    rw [show i+1-i = 1 by omega, Nat.pow_one]
    omega
  · have many : 2 ≤ last-i := by omega
    have enters : 2^g.B ≤ g.mass (i+((last-i)+1)) := by
      simpa only [show i+((last-i)+1) = last+1 by omega] using g.enters
    have reached := multi_shift_from_prefix_masses (fun j => g.shift (i+j))
      (fun j => g.mass (i+j)) large many wide
      (fun j hj => g.fits (i+j) (by omega) (by omega))
      (fun j k hj hk => g.inversion (i+j) (i+k) (by omega) (by omega) (by omega))
      (by simpa using deficit)
      (fun j hj => Nat.le_trans (Nat.le_add_right _ _) (g.deficit (i+j) (by omega) (by omega)))
      (fun j hj => g.factor (i+j) (by omega) (by omega))
      enters
    obtain ⟨h,pos,bound,ok⟩ := reached
    refine ⟨i+h, by omega, by omega, ?_⟩
    rw [exponent_window g i h start (by omega), show i+h-i=h by omega]
    exact ok

end KS.Propagation

end

/-! ## Layouts -/
section

namespace KS.Layouts
open KS.Marked
open KS.Propagation (population)

structure Term where
  used : Nat
  anchors : Nat
  raw : Nat

def packing (r : Nat) : Nat := if r%2 == 0 then 3^(r/2) else 5*3^((r-3)/2)

def allowed (rows : List Nat) (selected : Nat) : Nat :=
  (rows.filter (fun row => row &&& selected == 0)).length

def value (rows : List Nat) (e : Nat) (terms : List Term) : Nat :=
  (terms.map (fun t => allowed rows t.used <<< (e-t.raw-population t.anchors))).sum

def factor (ls : List (Nat × Nat)) : Nat × Nat :=
  ls.foldr (fun (w,b) (u,v) => ((2^(w+b)+1)*u, 2^(w+b)*v)) (51,50)

def verdict (rows : List Nat) (r c depth W D : Nat) (terms : List Term)
    (ls : List (Nat × Nat)) : Option Bool :=
    let e := W+D
    let num := value rows e terms
    let threshold := 2^(e+c)
    if num ≥ threshold then
      some (!ls.isEmpty || decide ((population num <<< c) ≤ 2^(r+depth)))
    else if 6 ≤ e+c && ((e+c) <<< c) ≤ 2^(r+depth+1) then some true
    else if num*(factor ls).1 < threshold*(factor ls).2 then some true
    else none

def tree (rows : List Nat) (r c depth W D : Nat) (terms : List Term) :
    List (Nat × Nat) → Bool
  | [] => (verdict rows r c depth W D terms []).getD false
  | (w,b)::later =>
    match verdict rows r c depth W D terms ((w,b)::later) with
    | some x => x
    | none =>
        (List.range (2^D)).all fun shared =>
          if population shared + b > 2 then true else
          let anchors := (((2^b-1) <<< D) ||| shared)
          (List.range (2^depth)).all fun clashes =>
            let extra := (terms.filter (fun t => (t.used &&& clashes) == 0)).map fun t =>
              { used := t.used ||| (1 <<< depth), anchors := t.anchors ||| anchors, raw := t.raw+w }
            tree rows r c (depth+1) (W+w) (D+b) (terms++extra) later

def extremal (r m : Nat) : Bool := (r == 5 && m == 15) || (r == 6 && m == 27)

def extremalOK (t : Trace) (rows : List Nat) : Bool :=
  !extremal t.residual rows.length || (List.range t.light.length).all fun i =>
    let hits := rows.length - allowed rows (1 <<< i)
    hits == 0 || decide (3 ≤ hits)

def rowCase (t : Trace) (extra : List Nat) : Bool :=
  let rows := 0 :: extra
  !extremalOK t rows || tree rows t.residual t.binade 0 0 0 [⟨0,0,0⟩] t.light

def words (hi lo : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (List.range (hi-lo)).flatMap fun k =>
      (words hi (lo+k) n).map (fun xs => (lo+k)::xs)

theorem mem_words {xs : List Nat} {lo hi n : Nat} :
    xs ∈ words hi lo n ↔ xs.length = n ∧ xs.Pairwise (· ≤ ·) ∧
      ∀ x ∈ xs, lo ≤ x ∧ x < hi := by
  induction n generalizing xs lo with
  | zero => cases xs <;> simp [words]
  | succ n ih =>
    cases xs with
    | nil => simp [words]
    | cons a rest =>
      simp only [words, List.mem_flatMap, List.mem_range, List.mem_map,
        List.cons.injEq, List.length_cons, Nat.succ.injEq, List.pairwise_cons,
        List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨k,hk,b,hb,eq,rfl⟩
        obtain ⟨hl,hs,hr⟩ := ih.mp hb
        subst a
        exact ⟨hl,⟨fun x hx => (hr x hx).1, hs⟩,⟨by omega,by omega⟩,
          fun x hx => ⟨by have := (hr x hx).1; omega,(hr x hx).2⟩⟩
      · rintro ⟨hn,⟨ha,hs⟩,⟨hlo,hhi⟩,hr⟩
        refine ⟨a-lo,by omega,rest,ih.mpr ⟨hn,hs,?_⟩,by omega,rfl⟩
        intro x hx
        exact ⟨by have := ha x hx; omega,(hr x hx).2⟩

def traceCheck (t : Trace) : Bool :=
  let maximum := min (packing t.residual) (2^t.binade-1)
  (List.range maximum).all (fun n =>
    (words (2^t.light.length) 0 n).all (rowCase t))

theorem eligible_tree {t : Trace} (check : traceCheck t = true)
    {xs : List Nat} (size : xs.length < min (packing t.residual) (2^t.binade-1))
    (sorted : xs.Pairwise (· ≤ ·)) (masks : ∀ x ∈ xs, x < 2^t.light.length)
    (special : extremalOK t (0::xs) = true) :
    tree (0::xs) t.residual t.binade 0 0 0 [⟨0,0,0⟩] t.light = true := by
  have h := List.all_eq_true.mp check xs.length (List.mem_range.mpr size)
  have hmem : xs ∈ words (2^t.light.length) 0 xs.length :=
    mem_words.mpr ⟨rfl,sorted,fun x hx => ⟨Nat.zero_le _,masks x hx⟩⟩
  simpa [rowCase,special] using List.all_eq_true.mp h xs hmem

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem all_traces_checked : traces.all traceCheck = true := by decide +kernel

theorem all_eligible_trees {t : Trace} (ht : t ∈ traces)
    {xs : List Nat} (size : xs.length < min (packing t.residual) (2^t.binade-1))
    (sorted : xs.Pairwise (· ≤ ·)) (masks : ∀ x ∈ xs, x < 2^t.light.length)
    (special : extremalOK t (0::xs) = true) :
    tree (0::xs) t.residual t.binade 0 0 0 [⟨0,0,0⟩] t.light = true :=
  eligible_tree (List.all_eq_true.mp all_traces_checked t ht) size sorted masks special

end KS.Layouts

end

/-! ## DeletionLinks -/
section

namespace KS.DeletionLinks

open KS.Propagation (population population_add_le population_scale)


structure Rules (V : Type) where
  conflict : V → V → Prop
  symmetric : ∀ x y, conflict x y → conflict y x
  irreflexive : ∀ x, ¬ conflict x x
  requires : V → V → Prop

end KS.DeletionLinks

end

/-! ## PrefixMass -/
section

namespace KS.PrefixMass

open KS.DeletionLinks (Rules)
open KS.Propagation (units)

structure Graph (V A : Type) where
  rules : Rules V
  raw : V → Nat
  anchors : List A
  touches : V → A → Prop

def relaxed (g : KS.PrefixMass.Graph V A) (available selected : List V) : Prop :=
  (∀ i ∈ selected, ∀ j ∈ selected, ¬g.rules.conflict i j) ∧
  (∀ i ∈ selected, ∀ j ∈ available, g.rules.requires i j → j ∈ selected)

def choices {V : Type} : List V → List (List V)
  | [] => [[]]
  | v :: vs => choices vs ++ (choices vs).map (v :: ·)

theorem sublist_of_choice {s av : List V} (h : s ∈ choices av) : s.Sublist av := by
  induction av generalizing s with
  | nil => simp [choices] at h; subst s; exact .slnil
  | cons v av ih =>
    simp only [choices, List.mem_append, List.mem_map] at h
    rcases h with left | ⟨s', belongs, rfl⟩
    · exact .cons _ (ih left)
    · exact .cons_cons _ (ih belongs)

def hit (g : KS.PrefixMass.Graph V A) (s : List V) (anchor : A) : Prop :=
  ∃ v ∈ s, g.touches v anchor

private theorem hit_cons (g : KS.PrefixMass.Graph V A) (v : V) (s : List V) (anchor : A) :
    hit g (v::s) anchor ↔ g.touches v anchor ∨ hit g s anchor := by
  simp [hit, List.mem_cons]

private theorem hit_subset (g : KS.PrefixMass.Graph V A) {s av : List V} (sub : s.Sublist av)
    {anchor : A} (h : hit g s anchor) : hit g av anchor := by
  obtain ⟨v, sv, touches⟩ := h
  exact ⟨v, sub.mem sv, touches⟩

noncomputable section
open Classical

def number (p : A → Prop) : List A → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + number p xs

def cost (g : KS.PrefixMass.Graph V A) (s : List V) : Nat :=
  (s.map g.raw).sum + number (hit g s) g.anchors

def fresh (g : KS.PrefixMass.Graph V A) (v : V) (av : List V) : Nat :=
  number (fun a => g.touches v a ∧ ¬ hit g av a) g.anchors

private theorem anchor_payment (g : KS.PrefixMass.Graph V A) (v : V) {s av : List V}
    (sub : s.Sublist av) (as : List A) :
    number (hit g s) as + number (fun a => g.touches v a ∧ ¬hit g av a) as ≤
      number (hit g (v::s)) as := by
  induction as with
  | nil => simp [number]
  | cons a as ih =>
    simp only [number, hit_cons]
    by_cases hs : hit g s a
    · have ha := hit_subset g sub hs
      simp [hs, ha]; omega
    · by_cases hn : g.touches v a <;> by_cases ha : hit g av a <;>
        simp [hs, hn, ha] <;> omega

theorem cost_increase (g : KS.PrefixMass.Graph V A) (v : V) {s av : List V} (sub : s.Sublist av) :
    cost g s + (g.raw v + fresh g v av) ≤ cost g (v::s) := by
  have paid := anchor_payment g v sub g.anchors
  simp [cost, fresh] at *
  omega

private theorem project_omit (g : KS.PrefixMass.Graph V A) {v : V} {s av : List V}
    (valid : relaxed g (v::av) s) : relaxed g av s :=
  ⟨valid.1, fun i hi j hj => valid.2 i hi j (List.mem_cons_of_mem _ hj)⟩

private theorem project_keep (g : KS.PrefixMass.Graph V A) {v : V} {s av : List V}
    (new_ : v ∉ av) (valid : relaxed g (v::av) (v::s)) : relaxed g av s := by
  constructor
  · intro i hi j hj
    exact valid.1 i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj)
  · intro i hi j hj req
    have keep := valid.2 i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj) req
    rcases List.mem_cons.mp keep with eq | stays
    · subst j; contradiction
    · exact stays

def term (g : KS.PrefixMass.Graph V A) (B : Nat) (av s : List V) : Nat :=
  if relaxed g av s then units B (cost g s) else 0

def mass (g : KS.PrefixMass.Graph V A) (B : Nat) (av : List V) : Nat :=
  ((choices av).map (term g B av)).sum

private theorem lower_units {B small big sh : Nat} (fit : big ≤ B) (costs : small+sh ≤ big) :
    units B big * 2^sh ≤ units B small := by
  unfold units
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

private theorem one_row (g : KS.PrefixMass.Graph V A) (B : Nat) (v : V) {s av : List V}
    (new_ : v ∉ av) (sub : s.Sublist av) (fit : cost g (v::s) ≤ B) :
    (term g B (v::av) s + term g B (v::av) (v::s)) * 2^(g.raw v + fresh g v av) ≤
      term g B av s * (2^(g.raw v + fresh g v av) + 1) := by
  let w := g.raw v + fresh g v av
  have left : term g B (v::av) s ≤ term g B av s := by
    unfold term
    by_cases h : relaxed g (v::av) s
    · simp [h, project_omit g h]
    · simp [h]
  have right : term g B (v::av) (v::s) * 2^w ≤ term g B av s := by
    unfold term
    by_cases h : relaxed g (v::av) (v::s)
    · simp only [h, project_keep g new_ h, if_true]
      exact lower_units fit (cost_increase g v sub)
    · simp [h]
  have a := Nat.mul_le_mul_right (2^w) left
  change (_+_)*2^w ≤ _*(2^w+1)
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]
  omega

private theorem sum_rows {X : Type} (rows : List X) (a b c : X → Nat) (k : Nat)
    (point : ∀ x ∈ rows, (a x+b x)*k ≤ c x*(k+1)) :
    ((rows.map a).sum+(rows.map b).sum)*k ≤ (rows.map c).sum*(k+1) := by
  induction rows with
  | nil => simp
  | cons x rows ih =>
    have top := point x (by simp)
    have tail := ih (fun y hy => point y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons]
    have merge : (a x+(rows.map a).sum + (b x+(rows.map b).sum))*k =
        (a x+b x)*k+((rows.map a).sum+(rows.map b).sum)*k := by grind
    rw [merge, Nat.add_mul (c x) (rows.map c).sum]
    exact Nat.add_le_add top tail

theorem one_step (g : KS.PrefixMass.Graph V A) (B : Nat) {av : List V} {v : V}
    (new_ : v ∉ av) (fit : ∀ s ∈ choices av, cost g (v::s) ≤ B) :
    mass g B (v::av) * 2^(g.raw v + fresh g v av) ≤
      mass g B av * (2^(g.raw v + fresh g v av) + 1) := by
  have total := sum_rows (choices av) (term g B (v::av))
    (fun s => term g B (v::av) (v::s)) (term g B av) (2^(g.raw v + fresh g v av))
    (fun s h => one_row g B v new_ (sublist_of_choice h) (fit s h))
  simpa [mass, choices, List.map_map, Function.comp_def] using total

def precision (g : KS.PrefixMass.Graph V A) (av : List V) := (av.map g.raw).sum + g.anchors.length

private theorem cost_fits (g : KS.PrefixMass.Graph V A) {av s : List V} (sub : s.Sublist av) :
    cost g s ≤ precision g av := by
  have countBound (p : A → Prop) (xs : List A) : number p xs ≤ xs.length := by
    induction xs with
    | nil => simp [number]
    | cons x xs ih => simp only [number, List.length_cons]; split <;> omega
  have rawBound : (s.map g.raw).sum ≤ (av.map g.raw).sum := by
    induction sub with
    | slnil => simp
    | cons x sub ih => simp; omega
    | cons_cons x sub ih => simp; omega
  unfold cost precision
  exact Nat.add_le_add rawBound (countBound _ _)

def own (g : KS.PrefixMass.Graph V A) (v w : V) (av : List V) : Nat :=
  g.raw v + fresh g v (w::av)

def shared (g : KS.PrefixMass.Graph V A) (v w : V) (av : List V) : Nat :=
  number (fun a => g.touches v a ∧ g.touches w a ∧ ¬hit g av a) g.anchors

private theorem separate_new (g : KS.PrefixMass.Graph V A) (v w : V) (av : List V) :
    g.raw v + fresh g v av = own g v w av + shared g v w av := by
  have parts (as : List A) :
      number (fun a => g.touches v a ∧ ¬hit g av a) as =
      number (fun a => g.touches v a ∧ ¬hit g (w::av) a) as +
      number (fun a => g.touches v a ∧ g.touches w a ∧ ¬hit g av a) as := by
    induction as with
    | nil => simp [number]
    | cons a as ih =>
      simp [hit_cons] at ih
      simp only [number, hit_cons]
      by_cases hv : g.touches v a <;> by_cases hw : g.touches w a <;>
        by_cases old : hit g av a <;> simp [hv, hw, old] <;> omega
  unfold own fresh shared
  rw [parts]
  omega

private theorem shared_comm (g : KS.PrefixMass.Graph V A) (v w : V) (av : List V) :
    shared g v w av = shared g w v av := by
  unfold shared
  congr 1
  funext a
  apply propext
  grind

private theorem scaled_branch (g : KS.PrefixMass.Graph V A) {B sh : Nat} {av s av' s' : List V}
    (pr : relaxed g av' s' → relaxed g av s) (fit : cost g s' ≤ B)
    (paid : cost g s + sh ≤ cost g s') :
    term g B av' s' * 2^sh ≤ term g B av s := by
  unfold term
  by_cases h : relaxed g av' s'
  · simp only [h, pr h, if_true]
    exact lower_units fit paid
  · simp [h]

private theorem four_terms {o v w both old a b d : Nat}
    (ho : o ≤ old) (hv : v*(d*a) ≤ old) (hw : w*(d*b) ≤ old)
    (hb : both*(d*a*b) ≤ old) :
    (o+v+w+both)*(d*a*b) ≤ old*((d*a*b)+(a+b+1)) := by
  have p := Nat.mul_le_mul_right (d*a*b) ho
  have q := Nat.mul_le_mul_right b hv
  have r := Nat.mul_le_mul_right a hw
  calc
    _ = o*(d*a*b) + (v*(d*a))*b + (w*(d*b))*a + both*(d*a*b) := by grind
    _ ≤ old*(d*a*b) + old*b + old*a + old := by omega
    _ = _ := by grind

private theorem four_row (g : KS.PrefixMass.Graph V A) {B : Nat} {s av : List V} {v w : V}
    (newv : v ∉ av) (neww : w ∉ v::av) (sub : s.Sublist av)
    (wide : precision g (w::v::av) ≤ B) :
    let a := own g v w av
    let b := own g w v av
    let d := shared g v w av
    let f := term g B (w::v::av)
    (f s + f (v::s) + f (w::s) + f (w::v::s)) * (2^d*2^a*2^b) ≤
      term g B av s * (2^d*2^a*2^b + (2^a+2^b+1)) := by
  dsimp only
  apply four_terms
  · have pr : relaxed g (w::v::av) s → relaxed g av s :=
      fun h => project_omit g (project_omit g h)
    unfold term
    by_cases h : relaxed g (w::v::av) s <;> simp [h, pr]
  · have pr : relaxed g (w::v::av) (v::s) → relaxed g av s :=
      fun h => project_keep g newv (project_omit g h)
    have fit := Nat.le_trans (cost_fits g (.cons w (.cons_cons v sub))) wide
    have paid := cost_increase g v sub
    rw [separate_new g v w av] at paid
    rw [Nat.mul_comm (2^shared g v w av), ← Nat.pow_add]
    exact scaled_branch g pr fit paid
  · have pr : relaxed g (w::v::av) (w::s) → relaxed g av s :=
      fun h => project_omit g (project_keep g neww h)
    have fit := Nat.le_trans (cost_fits g (.cons_cons w (.cons v sub))) wide
    have paid := cost_increase g w sub
    rw [separate_new g w v av, shared_comm g w v av] at paid
    rw [Nat.mul_comm (2^shared g v w av), ← Nat.pow_add]
    exact scaled_branch g pr fit paid
  · have pr : relaxed g (w::v::av) (w::v::s) → relaxed g av s :=
      fun h => project_keep g newv (project_keep g neww h)
    have fit := Nat.le_trans (cost_fits g (.cons_cons w (.cons_cons v sub))) wide
    have paidV := cost_increase g v sub
    have paidW := cost_increase g w (.cons_cons v sub)
    rw [separate_new g v w av] at paidV
    change cost g (v::s) + own g w v av ≤ cost g (w::v::s) at paidW
    rw [← Nat.pow_add, ← Nat.pow_add]
    apply scaled_branch g pr fit
    omega

private theorem sum_pointwise {X : Type} (rows : List X) (f g : X → Nat) (k l : Nat)
    (point : ∀ x ∈ rows, f x*k ≤ g x*l) :
    (rows.map f).sum * k ≤ (rows.map g).sum * l := by
  induction rows with
  | nil => simp
  | cons x xs ih =>
    have h := point x (by simp)
    have t := ih (fun y hy => point y (by simp [hy]))
    simpa [Nat.add_mul] using Nat.add_le_add h t

private theorem sum_plus {X : Type} (rows : List X) (f g : X → Nat) :
    (rows.map (fun x => f x + g x)).sum = (rows.map f).sum + (rows.map g).sum := by
  induction rows with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem last_pair (g : KS.PrefixMass.Graph V A) {B : Nat} {av : List V} {v w : V}
    (newv : v ∉ av) (neww : w ∉ v::av) (wide : precision g (w::v::av) ≤ B) :
    let a := own g v w av
    let b := own g w v av
    let d := shared g v w av
    mass g B (w::v::av) * (2^d*2^a*2^b) ≤
      mass g B av * (2^d*2^a*2^b + (2^a+2^b+1)) := by
  dsimp only
  have total := sum_pointwise (choices av)
    (fun s => term g B (w::v::av) s + term g B (w::v::av) (v::s) +
      term g B (w::v::av) (w::s) + term g B (w::v::av) (w::v::s))
    (term g B av) _ _ (fun s hs => four_row g newv neww (sublist_of_choice hs) wide)
  simp only [sum_plus] at total
  simpa [mass, choices, List.map_map, Function.comp_def, Nat.add_assoc] using total

theorem number_mono {p q : A → Prop} (implies : ∀ a, p a → q a) (as : List A) :
    number p as ≤ number q as := by
  induction as with
  | nil => simp [number]
  | cons x xs ih =>
    simp only [number]
    by_cases hp : p x
    · simp [hp, implies x hp]; omega
    · by_cases hq : q x <;> simp [hp,hq] <;> omega

theorem cost_mono (g : KS.PrefixMass.Graph V A) {s av : List V} (sub : s.Sublist av) :
    cost g s ≤ cost g av := by
  have rawBound : (s.map g.raw).sum ≤ (av.map g.raw).sum := by
    induction sub with
    | slnil => simp
    | cons x sub ih => simp; omega
    | cons_cons x sub ih => simp; omega
  exact Nat.add_le_add rawBound (number_mono (fun _ h => hit_subset g sub h) _)

theorem cost_cons (g : KS.PrefixMass.Graph V A) (v : V) (av : List V) :
    cost g (v::av) = cost g av + (g.raw v + fresh g v av) := by
  have split (xs : List A) :
      number (hit g (v::av)) xs =
      number (hit g av) xs + number (fun a => g.touches v a ∧ ¬hit g av a) xs := by
    induction xs with
    | nil => simp [number]
    | cons x xs ih =>
      simp only [number]
      rw [propext (hit_cons g v av x)]
      by_cases old : hit g av x <;> by_cases hv : g.touches v x <;>
        simp [old,hv] <;> omega
  unfold cost fresh
  rw [split]
  simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem units_scale {s B plus : Nat} (fits : s ≤ B) :
    units (B+plus) s = units B s * 2^plus := by
  simp only [units, show B+plus-s = B-s+plus by omega, Nat.pow_add]

theorem mass_scale (g : KS.PrefixMass.Graph V A) (av : List V) {B : Nat} (extra : Nat)
    (fits : cost g av ≤ B) :
    mass g (B+extra) av = mass g B av * 2^extra := by
  have each (s : List V) (h : s ∈ choices av) :
      term g (B+extra) av s = term g B av s * 2^extra := by
    have bound := Nat.le_trans (cost_mono g (sublist_of_choice h)) fits
    unfold term
    by_cases ok : relaxed g av s <;> simp [ok, units_scale bound]
  have sum (rows : List (List V)) (sub : ∀ s ∈ rows, s ∈ choices av) :
      (rows.map (term g (B+extra) av)).sum = (rows.map (term g B av)).sum * 2^extra := by
    induction rows with
    | nil => simp
    | cons s ss ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons, Nat.add_mul,
          each s (sub s (by simp)), ih (fun z hz => sub z (by simp [hz]))]
  exact sum (choices av) (fun _ h => h)

def tightMass (g : KS.PrefixMass.Graph V A) (av : List V) : Nat := mass g (cost g av) av

theorem next_numerator (g : KS.PrefixMass.Graph V A) {v : V} {av : List V} (new_ : v ∉ av) :
    tightMass g (v::av) ≤ tightMass g av * (2^(g.raw v+fresh g v av)+1) := by
  let w := g.raw v + fresh g v av
  have bound := one_step g (cost g (v::av)) new_
    (fun s h => cost_mono g (.cons_cons v (sublist_of_choice h)))
  have scale := mass_scale g av w (Nat.le_refl (cost g av))
  rw [← cost_cons] at scale
  change tightMass g (v::av) * 2^w ≤ mass g (cost g (v::av)) av * (2^w+1) at bound
  rw [scale] at bound
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^w from Nat.two_pow_pos _)
  simpa [tightMass,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using bound

theorem terminal_graph (g : KS.PrefixMass.Graph V A) {av : List V} {v : V} {C : Nat}
    (new_ : v ∉ av) (proper : tightMass g av < 2^(C+cost g av))
    (enters : 2^(C+cost g (v::av)) ≤ tightMass g (v::av))
    (sameBinade : tightMass g (v::av) < 2^(C+cost g (v::av)) + 2^(C+cost g (v::av))) :
    KS.Propagation.population (tightMass g (v::av)) ≤ C+cost g av := by
  apply KS.Propagation.terminal_population enters sameBinade _ proper
  let w := g.raw v + fresh g v av
  have bound := next_numerator g new_
  change tightMass g (v::av) ≤ tightMass g av * (2^w+1) at bound
  rw [Nat.mul_add,Nat.mul_one] at bound
  have round := Nat.mul_le_mul_right (2^w)
    (show tightMass g av+1 ≤ 2^(C+cost g av) by omega)
  rw [Nat.add_mul,Nat.one_mul] at round
  have positive : 0 < 2^w := Nat.two_pow_pos _
  have high : C+cost g (v::av) = (C+cost g av)+w := by rw [cost_cons]; omega
  rw [high,Nat.pow_add]
  omega

private theorem grid_mass_eq (g : KS.PrefixMass.Graph V A) {P : Nat} (av : List V) (fit : cost g av ≤ P) :
    mass g P av = tightMass g av * 2^(P-cost g av) := by
  have h := mass_scale g av (P-cost g av) (Nat.le_refl (cost g av))
  rwa [show cost g av + (P-cost g av) = P by omega] at h

private theorem scaled_threshold {C b P : Nat} (fit : b ≤ P) :
    2^(C+b) * 2^(P-b) = 2^(C+P) := by
  rw [← Nat.pow_add, show C+b+(P-b) = C+P by omega]

private theorem grid_deficit (g : KS.PrefixMass.Graph V A) {P C : Nat} (av : List V)
    (fit : cost g av ≤ P) (proper : tightMass g av < 2^(C+cost g av)) :
    mass g P av + units (C+P) (C+cost g av) ≤ 2^(C+P) := by
  rw [grid_mass_eq g av fit, ← scaled_threshold (C:=C) fit]
  have cap := Nat.mul_le_mul_right (2^(P-cost g av)) (show tightMass g av+1 ≤ 2^(C+cost g av) by omega)
  simpa [Nat.add_mul, units, show C+P-(C+cost g av) = P-cost g av by omega] using cap

private theorem term_le_prefix (f : Nat → Nat) {i n : Nat} (inside : i < n) :
    f i ≤ KS.Propagation.prefixSum f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [KS.Propagation.prefixSum]
    by_cases atLast : i = n
    · subst i; omega
    have := ih (by omega)
    omega

theorem order_from_two_anchors (g : KS.PrefixMass.Graph V A) (av : Nat → List V) (v : Nat → V)
    {t last : Nat} (schedule : ∀ i, t ≤ i → i ≤ last → av (i+1) = v i :: av i)
    (two : ∀ i, t ≤ i → i ≤ last → number (g.touches (v i)) g.anchors ≤ 2)
    (rawSorted : ∀ i j, t ≤ i → i < j → j ≤ last → i+1 < last → g.raw (v i) ≤ g.raw (v j))
    (lastOrder : ∀ i, t ≤ i → i+1 = last →
      own g (v i) (v last) (av i) ≤ own g (v last) (v i) (av i)) :
    (∀ i j, t ≤ i → i < j → j ≤ last →
      g.raw (v i) + fresh g (v i) (av i) ≤ g.raw (v j) + fresh g (v j) (av j) + 2) ∧
    (∀ i, t ≤ i → i+1 = last →
      own g (v i) (v last) (av i) ≤ own g (v last) (v i) (av i) ∧
      shared g (v i) (v last) (av i) ≤ 2) := by
  have shareCap (i : Nat) (left : t ≤ i) (right : i ≤ last) :
      shared g (v i) (v last) (av i) ≤ 2 :=
    Nat.le_trans (number_mono (fun _ h => h.1) _) (two i left right)
  constructor
  · intro i j left before right
    by_cases early : i+1 < last
    · have h := rawSorted i j left before right early
      have b : fresh g (v i) (av i) ≤ 2 :=
        Nat.le_trans (number_mono (fun _ h => h.1) _) (two i left (by omega))
      omega
    · have hi : i+1 = last := by omega
      have hj : j = last := by omega
      subst j
      have final : av last = v i :: av i := by rw [← hi]; exact schedule i left (by omega)
      have o := lastOrder i left hi
      have a := separate_new g (v i) (v last) (av i)
      have d := shareCap i left (by omega)
      have lastShift : g.raw (v last) + fresh g (v last) (av last) =
          own g (v last) (v i) (av i) := by rw [final]; rfl
      omega
  · intro i left right
    exact ⟨lastOrder i left right, shareCap i left (by omega)⟩

theorem ordered_graph_seed (g : KS.PrefixMass.Graph V A) (av : Nat → List V) (v : Nat → V)
    {t last C r : Nat} (range : t ≤ last)
    (schedule : ∀ i, t ≤ i → i ≤ last → av (i+1) = v i :: av i)
    (new_ : ∀ i, t ≤ i → i ≤ last → v i ∉ av i)
    (proper : ∀ i, t ≤ i → i ≤ last → tightMass g (av i) < 2^(C+cost g (av i)))
    (enters : 2^(C+cost g (av (last+1))) ≤ tightMass g (av (last+1)))
    (binade : tightMass g (av (last+1)) < 2^(C+cost g (av (last+1))) + 2^(C+cost g (av (last+1))))
    (inversion : ∀ i j, t ≤ i → i < j → j ≤ last →
      g.raw (v i)+fresh g (v i) (av i) ≤ g.raw (v j)+fresh g (v j) (av j)+2)
    (pairOrder : ∀ i, t ≤ i → i+1 = last →
      own g (v i) (v last) (av i) ≤ own g (v last) (v i) (av i) ∧
      shared g (v i) (v last) (av i) ≤ 2)
    (large : 6 ≤ C+cost g (av t)) (seed : (C+cost g (av t))*2^C ≤ 2^(t+1+r)) :
    KS.Propagation.population (tightMass g (av (last+1))) * 2^C ≤ 2^(last+1+r) := by
  let P := KS.Propagation.prefixSum (fun i => cost g (av i)) (last+2) + last+2 + g.anchors.length
  have room (i : Nat) (h : i ≤ last+1) : cost g (av i)+last+1 ≤ P := by
    have bound := term_le_prefix (fun i => cost g (av i)) (n:=last+2) (i:=i) (by omega)
    dsimp only [P]; omega
  have stepCost (i : Nat) (a : t ≤ i) (b : i ≤ last) :
      cost g (av (i+1)) = cost g (av i) + (g.raw (v i)+fresh g (v i) (av i)) := by
    rw [schedule i a b, cost_cons]
  have pairEnd (i : Nat) (a : t ≤ i) (b : i+1 = last) :
      av (last+1) = v last :: v i :: av i := by
    rw [schedule last range (by omega), ← b, schedule i a (by omega)]
  have enough (i : Nat) (h : i ≤ last+1) : cost g (av i) ≤ P := by have := room i h; omega
  have precise (i : Nat) (h : i ≤ last+1) : precision g (av i) ≤ P := by
    have bound := term_le_prefix (fun j => cost g (av j)) (n:=last+2) (i:=i) (by omega)
    have rawLe : ((av i).map g.raw).sum ≤ cost g (av i) := by unfold cost; omega
    unfold precision
    dsimp only [P]
    omega
  have gridEnters : 2^(C+P) ≤ mass g P (av (last+1)) := by
    rw [grid_mass_eq g _ (enough _ (by omega)), ← scaled_threshold (C:=C) (enough (last+1) (by omega))]
    exact Nat.mul_le_mul_right _ enters
  let data : KS.Propagation.SuffixBounds t last :=
    { B := C+P, exp := fun i => C+cost g (av i),
      shift := fun i => g.raw (v i)+fresh g (v i) (av i), mass := fun i => mass g P (av i)
      width := fun i _ hi => by have := room i (by omega); omega
      fits := fun i a b => by have := stepCost i a b; have := room (i+1) (by omega); omega
      exponentStep := fun i a b => by rw [stepCost i a (by omega), Nat.add_assoc]
      inversion := inversion
      deficit := fun i a b => grid_deficit g (av i) (enough i (by omega)) (proper i a b)
      factor := fun i a b => by
        have fit := enough (i+1) (by omega)
        rw [schedule i a b] at fit ⊢
        apply one_step g P (new_ i a b)
        intro s hs
        exact Nat.le_trans (cost_mono g (.cons_cons _ (sublist_of_choice hs))) fit
      enters := gridEnters
      pair := fun i a b => by
        let x := v i
        let y := v last
        have endList := pairEnd i a b
        have oldList : av last = x::av i := by rw [← b]; exact schedule i a (by omega)
        have yFresh := new_ last range (by omega)
        rw [oldList] at yFresh
        have xFresh := new_ i a (by omega)
        have fit := precise (last+1) (by omega)
        rw [endList] at fit ⊢
        obtain ⟨ord,common⟩ := pairOrder i a b
        refine ⟨own g x y (av i), own g y x (av i), shared g x y (av i),
          ord, common, separate_new g x y (av i), ?_⟩

        exact last_pair g xFresh yFresh fit }
  have tailPop : KS.Propagation.population (tightMass g (av (last+1))) ≤ C+cost g (av last) := by
    have final := schedule last range (by omega)
    rw [final] at enters binade ⊢
    exact terminal_graph g (new_ last range (by omega)) (proper last range (by omega)) enters binade
  have exponent := KS.Propagation.propagate_exponent data.exp t last range (data.advance large)
  change C+cost g (av last) ≤ 2^(last-t)*(C+cost g (av t)) at exponent
  calc
    _ ≤ (C+cost g (av last)) * 2^C := Nat.mul_le_mul_right _ tailPop
    _ ≤ (2^(last-t)*(C+cost g (av t)))*2^C := Nat.mul_le_mul_right _ exponent
    _ = 2^(last-t)*((C+cost g (av t))*2^C) := Nat.mul_assoc _ _ _
    _ ≤ 2^(last-t)*2^(t+1+r) := Nat.mul_le_mul_left _ seed
    _ = _ := by rw [← Nat.pow_add, show last-t+(t+1+r)=last+1+r by omega]

end
end KS.PrefixMass

end

/-! ## LayoutTerms -/
section

namespace KS.LayoutTerms
open KS.PrefixMass KS.Layouts
noncomputable section
open Classical

def Independent (g : KS.PrefixMass.Graph V A) (s : List V) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ¬g.rules.conflict i j

def families (g : KS.PrefixMass.Graph V A) (vs : List V) : List (List V) :=
  (choices vs).filter (fun s => decide (Independent g s))

def unionMask (f : V → Nat) : List V → Nat
  | [] => 0
  | v::vs => unionMask f vs ||| f v

def termOf (g : KS.PrefixMass.Graph V A) (index anchors : V → Nat) (s : List V) : Term :=
  ⟨unionMask (fun v => 2^index v) s, unionMask anchors s, (s.map g.raw).sum⟩

def terms (g : KS.PrefixMass.Graph V A) (index anchors : V → Nat) (vs : List V) : List Term :=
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

theorem independent_cons (g : KS.PrefixMass.Graph V A) (v : V) (s : List V) :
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

theorem families_cons (g : KS.PrefixMass.Graph V A) (vs : List V) (v : V) :
    families g (v::vs) = families g vs ++
      ((families g vs).filter (fun s => decide (∀ x∈s, ¬g.rules.conflict v x))).map (v::·) := by
  simp only [families,choices,List.filter_append,List.filter_map,List.filter_filter]
  apply congrArg (List.append _)
  apply congrArg (List.map (v::·))
  apply List.filter_congr
  intro s _
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,decide_eq_true_eq,Bool.and_eq_true,independent_cons,and_comm]

@[simp] theorem terms_nil (g : KS.PrefixMass.Graph V A) (index anchors : V → Nat) :
    terms g index anchors [] = [⟨0,0,0⟩] := by simp [terms,families,Independent,choices,termOf,unionMask]

theorem terms_cons (g : KS.PrefixMass.Graph V A) (index anchors : V → Nat) (vs : List V) (v : V)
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

end
end KS.LayoutTerms

end

/-! ## NormalizedPieceGraph -/
section

namespace KS.NormalizedPieceGraph
open KS.NormalizedPorts KS.Blocks KS.PortGeometry KS.PrefixMass
noncomputable section
open Classical

def rules (p : Piece) : KS.DeletionLinks.Rules Nat where
  conflict i j := i≠j ∧ meet (interval p i) (interval p j)
  symmetric _ _ h := ⟨h.1.symm,(meet_comm _ _).mp h.2⟩
  irreflexive _ h := h.1 rfl
  requires _ _ := False

def independent (p : Piece) (s : List Nat) := ∀ i∈s, ∀ j∈s, ¬(rules p).conflict i j

def allow (p : Piece) (l r : Bool) (i : Nat) :=
  (l=true → p.minor i≠none) ∧ ((r && p.reuseLast)=true → i≠p.length-1)

def masks (p : Piece) (l r : Bool) :=
  (choices (gates p p.length)).filter (fun s => decide (independent p s ∧ ∀ i∈s, allow p l r i))

theorem desc (p : Piece) (n : Nat) : (gates p n).Pairwise (· > ·) := by
  induction n with
  | zero => simp [gates]
  | succ i ih =>
    by_cases h : isDouble p i
    · simp [gates,h,ih]
    · simp only [gates,h,if_false,List.pairwise_cons]; exact ⟨fun j hj => ((gate_mem _ _ _).mp hj).1,ih⟩

theorem choice_iff {α : Type} {s vs : List α} : s∈choices vs ↔ s.Sublist vs := by
  refine ⟨sublist_of_choice,?_⟩
  intro sub
  induction sub with
  | slnil => simp [choices]
  | cons _ _ ih => simp [choices,ih]
  | cons_cons _ _ ih => simp [choices,ih]

theorem choice_nodup {α : Type} {vs : List α} (nd : vs.Nodup) : (choices vs).Nodup := by
  induction vs with
  | nil => simp [choices]
  | cons v vs ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nd
    rw [choices,List.nodup_append]
    refine ⟨ih unique,List.Nodup.map (fun {_ _} e => (List.cons.inj e).2) (ih unique),?_⟩
    rintro s hs u hu rfl
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hu
    exact fresh ((sublist_of_choice hs).mem (by simp))

private theorem distinct (p : Piece) (i j : Nat) (gt : j< i) :
    ¬(rules p).conflict i j ↔ (interval p j).hi<(interval p i).lo := by
  have lr := (interval p j).ordered
  have h : (interval p j).hi < (interval p i).hi := by change (↑(j+1):Int)<↑(i+1); omega
  change ¬(i≠j ∧ (interval p i).lo≤(interval p j).hi ∧ (interval p j).lo≤(interval p i).hi) ↔ _
  omega

private theorem ind_iff (p : Piece) (s : List Nat) (ord : s.Pairwise (· > ·)) :
    independent p s ↔ s.Pairwise (fun i j => (interval p j).hi<(interval p i).lo) := by
  induction s with
  | nil => simp [independent]
  | cons i tail ih =>
    have ⟨top,desc'⟩ := List.pairwise_cons.mp ord
    rw [List.pairwise_cons,←ih desc']
    constructor
    · intro ok
      exact ⟨fun j hj => (distinct p i j (top _ hj)).mp (ok _ (by simp) _ (by simp [hj])),
        fun x hx y hy => ok _ (by simp [hx]) _ (by simp [hy])⟩
    · rintro ⟨top',ind⟩ x hx y hy h
      rcases List.mem_cons.mp hx with eqX|memX <;> rcases List.mem_cons.mp hy with eqY|memY
      · subst x; subst y; exact (rules p).irreflexive _ h
      · subst x; exact (distinct p i y (top _ memY)).mpr (top' _ memY) h
      · subst y; exact (distinct p i x (top _ memX)).mpr (top' _ memX) ((rules p).symmetric _ _ h)
      · exact ind _ memX _ memY h

theorem selections_perm (p : Piece) (l r : Bool) :
    (masks p l r).Perm (selections p l r) := by
  have n₁ := (choice_nodup ((desc p p.length).imp (fun h => Nat.ne_of_gt h))).filter
    (fun s => decide (independent p s ∧ ∀ i∈s, allow p l r i))
  have n₂ := families_nodup p l (p.outputIndex r)
  apply (List.perm_ext_iff_of_nodup n₁ n₂).mpr
  intro s
  change s∈masks p l r ↔ s∈selections p l r
  rw [masks,List.mem_filter,decide_eq_true_eq,choice_iff,mem_selections]
  constructor
  · rintro ⟨sub,ok,per⟩
    have ord := (desc p p.length).sublist sub
    refine ⟨⟨fun i hi => ?_,(ind_iff p s ord).mp ok⟩,?_⟩
    · have mem := (gate_mem p i p.length).mp (sub.mem hi)
      exact ⟨mem.1,mem.2,(per _ hi).1⟩
    · intro flag has
      exact (per _ has).2 flag rfl
  · rintro ⟨⟨items,spaced⟩,last⟩
    have ord : s.Pairwise (· > ·) := spaced.imp (fun {i j} sep => by
      have h := (interval p i).ordered
      have cmp : (interval p j).hi<(interval p i).hi := lt_of_lt_of_le sep h
      change (↑(j+1):Int)<↑(i+1) at cmp
      omega)
    refine ⟨List.sublist_of_subperm_of_pairwise (r:=(· ≥ ·))
      (List.subperm_of_subset (ord.imp (fun h => Nat.ne_of_gt h))
        (fun i hi => (gate_mem _ _ _).mpr ⟨(items _ hi).1,(items _ hi).2.1⟩))
      (ord.imp (fun h => Nat.le_of_lt h)) ((desc p p.length).imp (fun h => Nat.le_of_lt h)),
      (ind_iff p s ord).mpr spaced,?_⟩
    intro i hi
    exact ⟨(items _ hi).2.2,fun b e => last b (e ▸ hi)⟩

end
end KS.NormalizedPieceGraph

end

/-! ## Absorption -/
section

namespace KS.Absorption

open KS.PortGeometry (Interval meet)

def contains (p z : Interval) : Prop := p.lo ≤ z.lo ∧ z.hi ≤ p.hi
def stays (p z : Interval) : Prop := meet p z ∧ ¬contains p z
def inside (x : Int) (p : Interval) : Prop := p.lo ≤ x ∧ x ≤ p.hi

private theorem contained_meets {p z : Interval} (h : contains p z) : meet p z := by
  have hw := z.ordered
  unfold contains at h; unfold meet; omega

theorem retained_endpoint {p z : Interval} (h : stays p z) : inside p.lo z ∨ inside p.hi z := by
  unfold stays meet contains at h
  unfold inside
  have hp := p.ordered
  have hz := z.ordered
  omega

noncomputable def oneIf (q : Prop) : Nat := @ite Nat q (Classical.propDecidable q) 1 0

def sumL (f : V → Nat) : List V → Nat
  | [] => 0
  | i :: t => f i + sumL f t

noncomputable def tally (f : V → Prop) (s : List V) := sumL (fun i => oneIf (f i)) s

private theorem tally_none (s : List V) (f : V → Prop) (h : ∀ i ∈ s, ¬ f i) :
    tally f s = 0 := by
  induction s with
  | nil => rfl
  | cons i t ih =>
    have hi := h i (by simp)
    have ht := ih (fun j hj => h j (by simp [hj]))
    change oneIf (f i) + tally f t = 0
    simp [oneIf, hi, ht]

private theorem sumL_congr (s : List V) (f g : V → Nat) (h : ∀ i ∈ s, f i = g i) :
    sumL f s = sumL g s := by
  induction s <;> grind [sumL]

private theorem sumL_add (s : List V) (f g : V → Nat) :
    sumL (fun x => f x + g x) s = sumL f s + sumL g s := by
  induction s with
  | nil => rfl
  | cons i t ih => simp only [sumL, ih]; omega

private theorem point_meets {a b : Interval} {x : Int} (ha : inside x a) (hb : inside x b) : meet a b := by
  unfold inside at ha hb; unfold meet; omega

theorem at_most_one_at (Z : List Interval) (x : Int)
    (disjoint : Z.Pairwise (fun a b => ¬meet a b)) : tally (inside x) Z ≤ 1 := by
  induction Z with
  | nil => simp [tally, sumL]
  | cons a t ih =>
    obtain ⟨away,pair⟩ := List.pairwise_cons.mp disjoint
    change oneIf (inside x a) + tally (inside x) t ≤ 1
    by_cases hit : inside x a
    · have none := tally_none t (inside x) (fun b hb h => away b hb (point_meets hit h))
      simp [oneIf,hit,none]
    · simpa [oneIf,hit] using ih pair

private theorem endpoint_union (p : Interval) (Z : List Interval) :
    tally (stays p) Z ≤ tally (inside p.lo) Z + tally (inside p.hi) Z := by
  induction Z with
  | nil => simp [tally, sumL]
  | cons a t ih =>
    have localBound : oneIf (stays p a) ≤ oneIf (inside p.lo a) + oneIf (inside p.hi a) := by
      by_cases h : stays p a
      · rcases retained_endpoint h with hh | hh <;> simp [oneIf,h,hh]
      · simp [oneIf,h]
    change oneIf (stays p a) + tally (stays p) t ≤
      (oneIf (inside p.lo a) + tally (inside p.lo) t) + (oneIf (inside p.hi a) + tally (inside p.hi) t)
    omega

theorem at_most_two_remain (p : Interval) (Z : List Interval)
    (disjoint : Z.Pairwise (fun a b => ¬meet a b)) : tally (stays p) Z ≤ 2 := by
  have unionBound := endpoint_union p Z
  have lo := at_most_one_at Z p.lo disjoint
  have hi := at_most_one_at Z p.hi disjoint
  omega

theorem raises_zero_of_three (p : Interval) (Z : List Interval)
    (disjoint : Z.Pairwise (fun a b => ¬meet a b)) (three : 3 ≤ tally (meet p) Z) :
    0 < tally (contains p) Z := by
  have split (a : Interval) : oneIf (meet p a) = oneIf (contains p a) + oneIf (stays p a) := by
    by_cases c : contains p a
    · simp [oneIf,stays,c,contained_meets c]
    · by_cases hm : meet p a <;> simp [oneIf, stays, c, hm]
  have eq := sumL_congr Z _ _ (fun a _ => split a)
  rw [sumL_add] at eq
  have left := at_most_two_remain p Z disjoint
  unfold tally at *
  omega

end KS.Absorption

end

/-! ## Scalar -/
section

namespace KS.Scalar
open KS.Marked

def pow2 (n : Nat) := 1 <<< n

def packing (r : Nat) :=
  if r % 2 = 0 then 3^(r/2) else 5*3^((r-3)/2)

private theorem log2Shift (h s : Nat) (hh : h ≠ 0) :
    (h <<< s).log2 = h.log2 + s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.shiftLeft_succ, Nat.log2_two_mul (by simpa using hh), ih]
    omega

theorem log2ShiftAddOne (h s : Nat) (hh : h ≠ 0) (hs : s > 0) :
    (h <<< s + 1).log2 = h.log2 + s := by
  cases s with
  | zero => omega
  | succ s =>
    have hpos : h <<< s ≠ 0 := by simpa using hh
    rw [Nat.shiftLeft_succ, Nat.log2_def]
    rw [if_pos (by omega)]
    have half : (2 * (h <<< s) + 1) / 2 = h <<< s := by omega
    rw [half, log2Shift _ _ hh]
    omega

def gradeCount (h r c j : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel+1, n =>
    let bits := if j = 1 then Nat.log2 (h*6^(n+1)+1) else Nat.log2 h + (j+2)*(n+1)
    if (bits <<< c) ≤ pow2 (r+n+1) then some n
    else gradeCount h r c j fuel (n+1)

def candidateVisit (r c h : Nat) : List Nat → Nat → Nat → Nat → Bool
  | [], _, top, denExp => decide (top <<< 48 ≥ (pow2 48 - 64) <<< (c+denExp))
  | j::tail, prev, top, denExp =>
    match gradeCount h r c j 40 prev with
    | none => true
    | some n => candidateVisit r c h tail n (top * (pow2 j+1)^(n-prev)) (denExp+j*(n-prev))

def candidate (r c : Nat) : Bool :=
  let h := packing r
  if (Nat.log2 (h+1) <<< c) ≤ pow2 r then false
  else candidateVisit r c h ((List.range 48).map (·+1)) 0 h 0

def rectangle : List (Nat × Nat) :=
  ((List.range 32).filter (· != 1)).flatMap fun r =>
    (List.range 27).map fun c => (r,c)

def bins : List (Nat × Nat) :=
  rectangle.filter (fun (r,c) => candidate r c)

def massFloor (r c : Nat) : Nat := min (packing r) (pow2 c-1)

def rankBound (r c i : Nat) : Nat :=
  let m := massFloor r c
  let ell := if m ≤ 1 then 0 else Nat.log2 (m-1)+1
  max 1 (((pow2 (r+i) - (ell <<< c)) / (i <<< c)) - 2)

structure Ratio where
  top : Nat
  bottom : Nat
  deriving Repr

def tailBound (r c q : Nat) : Ratio :=
  let b := rankBound r c 13
  let top := pow2 (b-1)
  let init : Ratio := ⟨top, top-1⟩
  ((List.range (12-q)).map (·+q+1)).foldl (fun z i =>
    let w := max 8 (rankBound r c i)
    ⟨z.top * (pow2 w+1), z.bottom <<< w⟩) init

def enoughOnes (b r t c : Nat) : Bool :=
  if r+t < c then decide (b ≥ 1)
  else decide (b+1 ≥ pow2 (pow2 (r+t-c)+1))

theorem enoughOnes_spec (b r t c : Nat) :
    enoughOnes b r t c = true ↔ pow2 (r+t) < (Nat.log2 (b+1) <<< c) := by
  rw [Nat.shiftLeft_eq]
  simp only [enoughOnes, pow2, Nat.one_shiftLeft]
  split
  next hlt =>
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      have hl : 1 ≤ Nat.log2 (b+1) := (Nat.le_log2 (by omega)).mpr (by omega)
      have hpow : 2^(r+t) < 2^c := (Nat.pow_lt_pow_iff_right (by decide)).mpr hlt
      exact Nat.lt_of_lt_of_le hpow (by simpa using Nat.mul_le_mul_right (2^c) hl)
    · intro h
      cases b with
      | zero => simp [show Nat.log2 1 = 0 by decide] at h
      | succ b => omega
  next hge =>
    have h : r+t = (r+t-c)+c := by omega
    have hp : 2^(r+t) = 2^(r+t-c)*2^c := by rw [←Nat.pow_add, ←h]
    rw [hp, Nat.mul_lt_mul_right (Nat.two_pow_pos c)]
    simpa only [decide_eq_true_eq, Nat.lt_iff_add_one_le] using
      (Nat.le_log2 (n := b+1) (k := 2^(r+t-c)+1) (by omega)).symm

def anchorSearch (r c m : Nat) (endProduct endSum : Nat) (tail : Ratio)
    (unread : List Nat) (chosen : List (Nat × Nat))
    (t wSum wProduct d num prevExponent : Nat) : List Trace :=
  let exponent := c+wSum+d
  let scaled := pow2 exponent
  let enough := enoughOnes (m*wProduct <<< d) r t c
  if t > 0 && !enough then [] else
  let isSeed := 6 ≤ exponent && exponent <<< c ≤ pow2 (r+t+1)
  match unread with
  | [] =>
    if num*tail.top < scaled*tail.bottom then []
    else if isSeed && (t = 0 || num < scaled ||
      (1 + Nat.log2 (num-scaled+1)) <<< c ≤ pow2 (r+t) ||
      prevExponent <<< c ≤ pow2 (r+t)) then []
    else [⟨r,c,chosen.reverse⟩]
  | w::rest =>
    if isSeed || num*endProduct*tail.top <
        ((scaled <<< (endSum-wSum))*wProduct)*tail.bottom then []
    else
      [0,1,2].flatMap fun beta =>
        let next := min num (scaled-1) * (pow2 (w+beta)+1)
        anchorSearch r c m endProduct endSum tail rest ((w,beta)::chosen)
          (t+1) (wSum+w) (wProduct*(pow2 w+1)) (d+beta) next exponent

theorem raw_suffix_bound (lo fuel : Nat) (ws : List Nat) (hf : ws.length ≤ fuel)
    (hw : ∀ w ∈ ws, lo ≤ w) :
    (ws.map (fun w => 2^w + 1)).prod * (2^lo)^fuel ≤
      (2^lo + 1)^fuel * 2^ws.sum := by
  induction ws generalizing fuel with
  | nil => simpa using Nat.pow_le_pow_left (Nat.le_succ (2^lo)) fuel
  | cons w ws ih =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have le2 : 2^lo ≤ 2^w := Nat.pow_le_pow_right (by decide) (hw w (by simp))
      have one : (2^w+1)*2^lo ≤ (2^lo+1)*2^w := by
        simp only [Nat.add_mul, Nat.one_mul]
        rw [Nat.mul_comm (2^w)]
        omega
      have many := ih fuel (by simpa using hf) (fun i hi => hw i (by simp [hi]))
      simpa only [List.map_cons, List.prod_cons, List.sum_cons, Nat.pow_succ, Nat.pow_add,
        Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using Nat.mul_le_mul one many

def searchWeights (r c m : Nat) (tails : List Ratio) :
    Nat → Nat → Nat → List Nat → Nat → Nat → List Trace
  | fuel, q, lo, rev, product, wSum =>

    let endTail := tails[13]?.getD ⟨1,1⟩
    if m*product * (pow2 lo+1)^fuel * endTail.top <
        pow2 (c+wSum+lo*fuel)*endTail.bottom then [] else
    let tail := tails[q]?.getD ⟨1,1⟩
    let here := if m*product*tail.top < pow2 (c+wSum)*tail.bottom then []
      else anchorSearch r c m product wSum tail rev.reverse [] 0 0 1 0 m c
    match fuel with
    | 0 => here
    | k+1 =>
      let low := max lo (rankBound r c (q+1))
      here ++ (List.range (8-low)).flatMap fun j =>
        let w := low+j
        let next := product * (pow2 w+1)
        if enoughOnes ((m*next) <<< (2*(q+1))) r (q+1) c then
          searchWeights r c m tails k (q+1) w (w::rev) next (wSum+w)
        else []

def survivors (r c : Nat) : List Trace :=
  let tails := (List.range 14).map (tailBound r c)
  searchWeights r c (massFloor r c) tails 13 0 1 [] 1 0

def statedFor (r c : Nat) : List Trace :=
  traces.filter (fun t => t.residual == r && t.binade == c)

def sameTraces (a b : List Trace) : Bool :=
  (a.all (fun x => b.contains x)) && (b.all (fun x => a.contains x))

def reported (r c : Nat) : List Trace :=
  if candidate r c then survivors r c else []

private def rowOK (r : Nat) : Bool :=
  (List.range 27).all fun c =>
    (!candidate r c || (rankBound r c 14 ≥ 8 && rankBound r c 13 ≥ 2)) &&
    sameTraces (reported r c) (statedFor r c)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem check0 : rowOK 0 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem check2 : rowOK 2 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem check3 : rowOK 3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem check4 : rowOK 4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem check5 : rowOK 5 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem check6 : rowOK 6 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem check7 : rowOK 7 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem check8 : rowOK 8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem check9 : rowOK 9 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem check10 : rowOK 10 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem check11 : rowOK 11 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem check12 : rowOK 12 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem check13 : rowOK 13 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem check14 : rowOK 14 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem check15 : rowOK 15 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem check16 : rowOK 16 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem check17 : rowOK 17 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem check18 : rowOK 18 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem check19 : rowOK 19 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem check20 : rowOK 20 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem check21 : rowOK 21 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem check22 : rowOK 22 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem check23 : rowOK 23 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem check24 : rowOK 24 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem check25 : rowOK 25 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem check26 : rowOK 26 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem check27 : rowOK 27 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem check28 : rowOK 28 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem check29 : rowOK 29 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem check30 : rowOK 30 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem check31 : rowOK 31 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem checkedRow {r : Nat} (hr : r < 32) (hne : r ≠ 1) : rowOK r = true := by
  have choices : r = 0 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28 ∨ r = 29 ∨ r = 30 ∨ r = 31 := by omega
  rcases choices with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  all_goals subst r
  · exact check0
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29
  · exact check30
  · exact check31

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem scalar_survivor_iff {r c : Nat} (hr : r < 32) (hne : r ≠ 1) (hc : c < 27)
    (t : Trace) :
    t ∈ reported r c ↔ t ∈ traces ∧ t.residual = r ∧ t.binade = c := by
  have h := List.all_eq_true.mp (checkedRow hr hne) c (List.mem_range.mpr hc)
  have hm := (Bool.and_eq_true_iff.mp h).2
  obtain ⟨forward, backward⟩ := Bool.and_eq_true_iff.mp hm
  have he : t ∈ reported r c ↔ t ∈ statedFor r c := ⟨
    fun ht => by simpa using List.all_eq_true.mp forward t ht,
    fun ht => by simpa using List.all_eq_true.mp backward t ht⟩
  simpa [statedFor, and_assoc] using he

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem trace_tail_bound {t : Trace} (ht : t ∈ traces) :
    let bound := tailBound t.residual t.binade t.light.length
    0 < bound.bottom ∧ 50 * bound.top ≤ 51 * bound.bottom := by
  have cert : traces.all (fun row =>
      let b := tailBound row.residual row.binade row.light.length
      decide (0 < b.bottom ∧ 50 * b.top ≤ 51 * b.bottom)) = true := by decide
  simpa using List.all_eq_true.mp cert t ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem light_length_cutoff {r c : Nat} (hr : r < 32) (hne : r ≠ 1) (hc : c < 27)
    (hbin : candidate r c = true) : 8 ≤ rankBound r c 14 ∧ 2 ≤ rankBound r c 13 := by
  have h := List.all_eq_true.mp (checkedRow hr hne) c (List.mem_range.mpr hc)
  simpa [hbin] using (Bool.and_eq_true_iff.mp h).1

end KS.Scalar

end

/-! ## GraphRank -/
section

namespace KS.GraphRank
open KS.PrefixMass
open KS.Propagation (population)
noncomputable section
open Classical

private def sumOn {X : Type} (xs : List X) (f : X → Nat) := (xs.map f).sum
private theorem sum_le {X : Type} (xs : List X) {f h : X → Nat} (bound : ∀ x ∈ xs, f x ≤ h x) :
    sumOn xs f ≤ sumOn xs h := by
  induction xs with
  | nil => simp [sumOn]
  | cons a xs ih =>
    exact Nat.add_le_add (bound a (by simp)) (ih (fun x hx => bound x (by simp [hx])))

private theorem sum_mul {X : Type} (xs : List X) (f : X → Nat) (K : Nat) :
    sumOn xs (fun x => f x*K) = sumOn xs f*K := by
  induction xs <;> grind [sumOn]

theorem sum_choice_append {V : Type} (xs ys : List V) (f : List V → Nat) :
    sumOn (choices (xs++ys)) f =
      sumOn (choices xs) (fun s => sumOn (choices ys) (fun t => f (s++t))) := by
  induction xs generalizing f with
  | nil => simp [choices,sumOn]
  | cons a xs ih =>
    simp only [List.cons_append, choices,List.map_append,List.sum_append,List.map_map, List.cons_append, sumOn,Function.comp_def] at *
    rw [ih f, ih (fun s => f (a::s))]

private theorem arities (vs : List V) : (choices vs).length = 2^vs.length := by
  induction vs with
  | nil => simp [choices]
  | cons a vs ih => simp [choices, ih,Nat.pow_succ]; omega

private def rawSum (g : KS.PrefixMass.Graph V A) (vs : List V) := (vs.map g.raw).sum
def touched (g : KS.PrefixMass.Graph V A) (vs : List V) := number (hit g vs) g.anchors

private theorem touched_append (g : KS.PrefixMass.Graph V A) (x y : List V) :
    touched g x ≤ touched g (x++y) ∧ touched g (x++y) ≤ touched g x+touched g y := by
  have h (s : List A) : number (hit g x) s ≤ number (hit g (x++y)) s ∧
      number (hit g (x++y)) s ≤ number (hit g x) s+number (hit g y) s := by
    induction s with
    | nil => simp [number]
    | cons a s ih =>
      have ij : hit g (x++y) a ↔ hit g x a ∨ hit g y a := by simp [hit,List.mem_append]; grind
      simp only [number,ij]
      by_cases l : hit g x a <;> by_cases r : hit g y a <;> simp [l,r] <;> omega
  exact h g.anchors

private theorem append_range (g : KS.PrefixMass.Graph V A) (x y : List V) :
    cost g x + rawSum g y ≤ cost g (x++y) ∧ cost g (x++y) ≤ cost g x + cost g y := by
  have := touched_append g x y
  simp only [cost,rawSum,List.map_append,List.sum_append,touched] at *
  omega

private theorem sub_sum {x y : List Nat} (h : x.Sublist y) : x.sum ≤ y.sum := by
  induction h with
  | slnil => simp
  | cons a _ ih => simp; omega
  | cons_cons a _ ih => simp; omega

private theorem subsetProduct (g : KS.PrefixMass.Graph V A) (xs : List V) :
    sumOn (choices xs) (fun l => 2^(rawSum g xs - rawSum g l)) =
      (xs.map (fun v => 2^(g.raw v)+1)).prod := by
  induction xs with
  | nil => simp [sumOn,choices,rawSum]
  | cons v xs ih =>
    have hle {l : List V} (hl : l ∈ choices xs) : rawSum g l ≤ rawSum g xs := by
      have sub := (sublist_of_choice hl).map g.raw
      exact sub_sum sub
    have om : sumOn (choices xs) (fun l => 2^(rawSum g (v::xs) - rawSum g l)) =
        sumOn (choices xs) (fun l => 2^(rawSum g xs - rawSum g l)) * 2^(g.raw v) := by
      rw [← sum_mul]
      apply Nat.le_antisymm <;> apply sum_le <;> intro l hl
      all_goals
        have b := hle hl
        have e : rawSum g (v::xs) - rawSum g l = (rawSum g xs-rawSum g l)+g.raw v := by
          change g.raw v + rawSum g xs - rawSum g l = _; omega
        rw [e,Nat.pow_add] <;> exact Nat.le_refl _
    have take_ : sumOn (choices xs) (fun l => 2^(rawSum g (v::xs)-rawSum g (v::l))) =
        sumOn (choices xs) (fun l => 2^(rawSum g xs-rawSum g l)) := by
      simp [rawSum,sumOn,Nat.add_sub_add_left]
    change sumOn ((choices xs)++(choices xs).map (v::·)) _ = _
    simp only [sumOn,List.map_append,List.sum_append,List.map_map,Function.comp_def] at om take_ ⊢
    rw [om,take_]
    unfold sumOn at ih
    rw [ih]
    simp [Nat.add_mul,Nat.mul_comm]

def residualCount (g : KS.PrefixMass.Graph V A) (rs : List V) : Nat :=
  sumOn (choices rs) fun s => if ∀ i ∈ s, ∀ j ∈ s, ¬g.rules.conflict i j then 1 else 0

theorem residualCount_filter (g : KS.PrefixMass.Graph V A) (rs : List V) (ok : List V → Bool)
    (correct : ∀ s, ok s = true ↔ ∀ i ∈ s, ∀ j ∈ s, ¬g.rules.conflict i j) :
    residualCount g rs = ((choices rs).filter ok).length := by
  unfold residualCount sumOn
  generalize choices rs = ls
  induction ls with
  | nil => rfl
  | cons s ls ih =>
    by_cases h : ok s = true
    · rw [List.map_cons,List.sum_cons,if_pos ((correct s).mp h),ih,List.filter_cons_of_pos h,List.length_cons,Nat.add_comm]
    · rw [List.map_cons,List.sum_cons,if_neg (mt (correct s).mpr h),ih,Nat.zero_add,List.filter_cons_of_neg h]

theorem residualCount_mass (g : KS.PrefixMass.Graph V A) (rs : List V) (zero : cost g rs = 0)
    (free : ∀ x ∈ rs, ∀ y ∈ rs, ¬g.rules.requires x y) :
    residualCount g rs = tightMass g rs := by
  unfold residualCount sumOn tightMass mass
  rw [zero]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  have sub := sublist_of_choice hs
  have eq : relaxed g rs s ↔ ∀ i ∈ s, ∀ j ∈ s, ¬g.rules.conflict i j :=
    ⟨And.left, fun h => ⟨h,fun x hx y hy owed => False.elim (free x (sub.mem hx) y hy owed)⟩⟩
  simp only [term,eq,KS.Propagation.units,Nat.zero_sub,Nat.pow_zero]

def conditional (g : KS.PrefixMass.Graph V A) (full light rs o : List V) : Nat :=
  sumOn (choices light) fun l => sumOn (choices rs) fun z =>
    term g (cost g o + cost g light) full (o++(l++z))

private theorem cost_limits (g : KS.PrefixMass.Graph V A) {light rs l z : List V} (o : List V)
    (hzero : cost g rs = 0) (hl : l ∈ choices light) (hz : z ∈ choices rs) :
    cost g o + rawSum g l ≤ cost g (o++(l++z)) ∧ cost g (o++(l++z)) ≤ cost g o + cost g light := by
  have sub := cost_mono g (sublist_of_choice hl)
  have zeros := cost_mono g (sublist_of_choice hz)
  have first := append_range g o (l++z)
  have second := append_range g l z
  simp only [rawSum,List.map_append,List.sum_append] at *
  omega

theorem conditional_bound (g : KS.PrefixMass.Graph V A) (full light rs o : List V) (hzero : cost g rs = 0) :
    conditional g full light rs o ≤
      residualCount g rs * 2^(touched g light) * (light.map (fun v => 2^(g.raw v)+1)).prod := by
  let K := residualCount g rs*2^(touched g light)
  have each (l : List V) (hl : l ∈ choices light) :
      sumOn (choices rs) (fun z => term g (cost g o+cost g light) full (o++(l++z))) ≤
        2^(rawSum g light-rawSum g l)*K := by
    let independent := fun (s : List V) => ∀ i ∈ s, ∀ j ∈ s, ¬g.rules.conflict i j
    let E := 2^(rawSum g light-rawSum g l)*2^(touched g light)
    have bound := sum_le (choices rs) (f:=fun z => term g (cost g o+cost g light) full (o++(l++z)))
      (h:=fun (z : List V) => (if independent z then 1 else 0)*E) (by
        intro z hz
        have clo := (cost_limits g o hzero hl hz).1
        have rawLe : rawSum g l ≤ rawSum g light := sub_sum ((sublist_of_choice hl).map g.raw)
        have total : cost g light = rawSum g light+touched g light := rfl
        unfold term
        by_cases ok : relaxed g full (o++(l++z))
        · have iok : independent z := by
            intro i hi j hj; exact ok.1 i (by simp [hi]) j (by simp [hj])
          simp only [ok,iok,if_true,Nat.one_mul]
          unfold KS.Propagation.units E
          rw [←Nat.pow_add]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        · simp [ok])
    rw [sum_mul] at bound
    simpa [K,E,independent,residualCount,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using bound
  have bound := sum_le (choices light) each
  rw [sum_mul, subsetProduct] at bound
  exact Nat.le_trans bound (Nat.le_of_eq (Nat.mul_comm _ _))

private theorem sum_eq {X : Type} (xs : List X) {f h : X → Nat} (eq : ∀ x ∈ xs, f x = h x) :
    sumOn xs f = sumOn xs h := Nat.le_antisymm (sum_le xs (fun x hx => Nat.le_of_eq (eq x hx)))
        (sum_le xs (fun x hx => Nat.le_of_eq (eq x hx).symm))

theorem outside_split (g : KS.PrefixMass.Graph V A) (outside light rs : List V) (hzero : cost g rs = 0) :
    mass g (cost g outside + cost g light) (outside++(light++rs)) =
      sumOn (choices outside) (fun o => conditional g (outside++(light++rs)) light rs o *
        2^(cost g outside - cost g o)) := by
  let full := outside++(light++rs)
  change sumOn (choices (outside++(light++rs))) (term g _ full) = _
  rw [sum_choice_append]
  apply sum_eq
  intro o ho
  have outBound := cost_mono g (sublist_of_choice ho)
  rw [sum_choice_append]
  unfold conditional
  rw [←sum_mul]
  apply sum_eq
  intro l hl
  rw [←sum_mul]
  apply sum_eq
  intro z hz
  have fit := (cost_limits g o hzero hl hz).2
  unfold term
  split
  · unfold KS.Propagation.units
    rw [←Nat.pow_add]
    congr 1
    omega
  · simp

private theorem population_of_shifted_sum {X : Type} (xs : List X) (f k : X → Nat) {B : Nat}
    (bound : ∀ x ∈ xs, f x ≤ B) :
    population (sumOn xs (fun x => f x * 2^(k x))) ≤ xs.length * Nat.log2 (B+1) := by
  induction xs with
  | nil => simp [sumOn]
  | cons x xs ih =>
    have sub := ih (fun x hx => bound x (by simp [hx]))
    have one : population (f x) ≤ Nat.log2 (B+1) :=
      (Nat.le_log2 (by omega)).mpr (Nat.le_trans (KS.Propagation.ones_lower_bound _) (by have := bound x (by simp); omega))
    have add := KS.Propagation.population_add_le ((f x)*2^(k x)) (sumOn xs (fun y => f y*2^(k y)))
    rw [Nat.mul_comm (f x),KS.Propagation.population_scale] at add
    change population (f x * 2^(k x) + sumOn xs (fun y => f y*2^(k y))) ≤ (xs.length+1)*_
    rw [Nat.add_mul,Nat.one_mul]
    rw [Nat.mul_comm (f x)]
    omega

theorem outside_population (g : KS.PrefixMass.Graph V A) (outside light rs : List V) (hzero : cost g rs = 0)
    {M : Nat} (hM : residualCount g rs ≤ M) :
    population (tightMass g (outside++(light++rs))) ≤ 2^outside.length *
      Nat.log2 (M * 2^(touched g light) * (light.map (fun v => 2^(g.raw v)+1)).prod + 1) := by
  let full := outside++(light++rs)
  let B := cost g outside+cost g light
  have fit : cost g full ≤ B := by
    have x := (append_range g outside (light++rs)).2
    have y := (append_range g light rs).2
    dsimp [full,B]; omega
  have lift := mass_scale g full (B-cost g full) (Nat.le_refl _)
  rw [show cost g full+(B-cost g full)=B by omega] at lift
  have unshift : population (mass g B full) = population (tightMass g full) := by
    rw [lift,Nat.mul_comm,KS.Propagation.population_scale]; rfl
  change population (tightMass g full) ≤ _
  rw [←unshift]
  change population (mass g _ (outside++(light++rs))) ≤ _
  rw [outside_split g _ _ _ hzero,←arities outside]
  apply population_of_shifted_sum
  intro o _
  exact Nat.le_trans (conditional_bound g full light rs o hzero)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hM))

theorem enoughOnes_of_violation (g : KS.PrefixMass.Graph V A) (outside light rs : List V) (hzero : cost g rs = 0)
    {M C : Nat} (hM : residualCount g rs ≤ M)
    (viol : 2^(outside.length+light.length+rs.length) <
      population (tightMass g (outside++(light++rs))) * 2^C) :
    KS.Scalar.enoughOnes (M*2^(touched g light)*(light.map (fun v => 2^(g.raw v)+1)).prod)
      rs.length light.length C = true := by
  apply (KS.Scalar.enoughOnes_spec _ _ _ _).mpr
  simp only [KS.Scalar.pow2, Nat.shiftLeft_eq, Nat.one_mul]
  have pop := outside_population g outside light rs hzero hM
  have b := Nat.lt_of_lt_of_le viol (Nat.mul_le_mul_right (2^C) pop)
  rw [show outside.length+light.length+rs.length=outside.length+(rs.length+light.length) by omega,
      Nat.pow_add,Nat.mul_assoc] at b
  exact (Nat.mul_lt_mul_left (Nat.two_pow_pos _)).mp b
private theorem product_le (g : KS.PrefixMass.Graph V A) (vs : List V) (w : Nat)
    (bound : ∀ v ∈ vs, g.raw v ≤ w) :
    (vs.map (fun v => 2^g.raw v+1)).prod ≤ 2^((w+1)*vs.length) := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have x := Nat.pow_le_pow_right (n:=2) (by decide) (bound v (by simp))
    have y := Nat.two_pow_pos w
    have a : 2^(g.raw v)+1 ≤ 2^(w+1) := by rw [Nat.pow_succ]; omega
    have tail := ih (fun z hz => bound z (by simp [hz]))
    simpa only [List.map_cons,List.prod_cons,List.length_cons,Nat.mul_add,Nat.mul_one,
      Nat.pow_add,Nat.mul_comm] using Nat.mul_le_mul a tail

private theorem product_lt (g : KS.PrefixMass.Graph V A) (vs : List V) {w : Nat} (pos : 1 ≤ w)
    (has : 0 < vs.length) (bound : ∀ v ∈ vs, g.raw v ≤ w) :
    (vs.map (fun v => 2^g.raw v+1)).prod < 2^((w+1)*vs.length) := by
  cases vs with
  | nil => simp at has
  | cons v vs =>
    have x := Nat.pow_le_pow_right (n:=2) (by decide) (bound v (by simp))
    have y := Nat.pow_le_pow_right (n:=2) (by decide) pos
    have a : 2^(g.raw v)+1 < 2^(w+1) := by rw [Nat.pow_succ]; omega
    have tail := product_le g vs w (fun z hz => bound z (by simp [hz]))
    have one := Nat.mul_le_mul_left (2^g.raw v + 1) tail
    have two := Nat.mul_lt_mul_of_pos_right a (Nat.two_pow_pos ((w+1)*vs.length))
    simpa only [List.map_cons,List.prod_cons,List.length_cons,Nat.mul_add,Nat.mul_one,
      Nat.pow_add,Nat.mul_comm] using Nat.lt_of_le_of_lt one two

theorem anchor_cap (g : KS.PrefixMass.Graph V A) (vs : List V)
    (two : ∀ v ∈ vs, number (g.touches v) g.anchors ≤ 2) : touched g vs ≤ 2*vs.length := by
  induction vs with
  | nil =>
    have z (as : List A) : number (hit g []) as = 0 := by
      induction as with
      | nil => rfl
      | cons a as ih => simp [number,hit,ih]
    simp [touched,z]
  | cons v vs ih =>
    have one : touched g [v] ≤ 2 := by
      have eq : hit g [v] = g.touches v := funext (fun a => propext (by simp [hit]))
      unfold touched
      rw [eq]
      exact two v (by simp)
    have tail := ih (fun i hi => two i (by simp [hi]))
    have all := (touched_append g [v] vs).2
    simp only [List.singleton_append,List.length_cons] at *
    omega

private def ell (M : Nat) := if M ≤ 1 then 0 else (M-1).log2+1

private theorem ell_cap (M : Nat) : M ≤ 2^(ell M) := by
  unfold ell
  split
  next h => simp; omega
  next h =>
    have b : M-1 < 2^((M-1).log2+1) :=
      (Nat.log2_lt (n:=M-1) (by omega)).mp (by omega)
    omega

theorem rankBound_of_violation (g : KS.PrefixMass.Graph V A) (outside light rs : List V) (hzero : cost g rs = 0)
    {C w : Nat} (pos : 1 ≤ w) (has : 0 < light.length)
    (rawBound : ∀ v ∈ light, g.raw v ≤ w)
    (two : ∀ v ∈ light, number (g.touches v) g.anchors ≤ 2)
    (hM : residualCount g rs ≤ KS.Scalar.massFloor rs.length C)
    (viol : 2^(outside.length+light.length+rs.length) <
      population (tightMass g (outside++(light++rs))) * 2^C) :
    KS.Scalar.rankBound rs.length C light.length ≤ w := by
  let M := KS.Scalar.massFloor rs.length C
  let L := ell M
  let B := M*2^(touched g light)*(light.map (fun v => 2^g.raw v+1)).prod
  have en := (KS.Scalar.enoughOnes_spec _ _ _ _).mp (enoughOnes_of_violation g outside light rs hzero hM viol)
  change KS.Scalar.pow2 (rs.length+light.length) < (B+1).log2 <<< C at en
  simp only [KS.Scalar.pow2,Nat.shiftLeft_eq,Nat.one_mul] at en
  have first := Nat.mul_le_mul (ell_cap M) (Nat.pow_le_pow_right (n:=2) (by decide) (anchor_cap g light two))
  have prod := product_lt g light pos has rawBound
  have bb := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ first)
    (Nat.mul_lt_mul_of_pos_left prod (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)))
  change B < 2^L * 2^(2*light.length) * 2^((w+1)*light.length) at bb
  rw [←Nat.pow_add,←Nat.pow_add] at bb
  have E : L+2*light.length+(w+1)*light.length = L+(w+3)*light.length := by grind
  rw [E] at bb
  have small : (B+1).log2 ≤ L+(w+3)*light.length := by
    have lower := (Nat.le_log2 (n:=B+1) (k:=(B+1).log2) (by omega)).mp (Nat.le_refl _)
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    omega
  have lim := Nat.lt_of_lt_of_le en (Nat.mul_le_mul_right (2^C) small)
  rw [Nat.add_mul,Nat.mul_assoc] at lim
  have den := Nat.mul_pos has (Nat.two_pow_pos C)
  have div : (2^(rs.length+light.length)-L*2^C)/(light.length*2^C) < w+3 :=
    (Nat.div_lt_iff_lt_mul den).mpr (by
      have positive := Nat.mul_pos (by omega : 0 < w+3) den
      omega)
  change max 1 (((KS.Scalar.pow2 (rs.length+light.length) - (L <<< C)) / (light.length <<< C))-2) ≤ w
  simp only [KS.Scalar.pow2,Nat.shiftLeft_eq,Nat.one_mul]
  omega
end
end KS.GraphRank

end

/-! ## Grades -/
section

namespace KS.Grades
open KS.PrefixMass
open KS.PortGeometry (Interval meet locatedMeet)
noncomputable section
open Classical
variable {V A P : Type}

private def bit (p : Prop) : Nat := if p then 1 else 0
private def sumOn {X : Type} (xs : List X) (f : X → Nat) := (xs.map f).sum

private theorem count_eq {X : Type} (f : X → Prop) (xs : List X) :
    number f xs = sumOn xs (fun x => bit (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumOn,bit,number] at *; omega

private theorem plusOn {X : Type} (xs : List X) (f h : X → Nat) :
    sumOn xs (fun x => f x + h x) = sumOn xs f + sumOn xs h := by
  induction xs with
  | nil => simp [sumOn]
  | cons a xs ih => simp only [sumOn,List.map_cons,List.sum_cons] at *; omega

private theorem leOn {X : Type} (xs : List X) {f h : X → Nat} (bound : ∀ x ∈ xs, f x ≤ h x) :
    sumOn xs f ≤ sumOn xs h := by
  induction xs with
  | nil => simp [sumOn]
  | cons a xs ih => exact Nat.add_le_add (bound _ (by simp)) (ih (fun x hx => bound x (by simp [hx])))

private theorem sum_zero {X : Type} (xs : List X) : sumOn xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all [sumOn]

private theorem transposeSum (xs : List V) (ys : List A) (f : V → A → Nat) :
    sumOn xs (fun v => sumOn ys (f v)) = sumOn ys (fun a => sumOn xs (fun v => f v a)) := by
  induction xs with
  | nil => simpa only [sumOn,List.map_nil,List.sum_nil] using (sum_zero ys).symm
  | cons x xs ih =>
    change sumOn ys (f x) + sumOn xs (fun v => sumOn ys (f v)) =
      sumOn ys (fun a => f x a + sumOn xs (fun v => f v a))
    rw [plusOn,ih]

def leftInside (a b : P × Interval) : Prop :=
  a.1=b.1 ∧ b.2.lo ≤ a.2.lo ∧ a.2.lo ≤ b.2.hi

private theorem inside_meets {a b : P × Interval} (h : leftInside a b) : locatedMeet b a :=
  ⟨h.1.symm, by have := a.2.ordered; unfold meet; obtain ⟨_,_,_⟩ := h; omega⟩

private theorem endpoint_or {a b : P × Interval} (m : locatedMeet a b) :
    leftInside a b ∨ leftInside b a := by
  obtain ⟨lab,c,d⟩ := m
  unfold leftInside
  by_cases h : b.2.lo ≤ a.2.lo
  · exact .inl ⟨lab,h,c⟩
  · exact .inr ⟨lab.symm,by omega,d⟩

private theorem disjoint_at_site (p : V → P × Interval) (vs : List V) (x : P × Interval)
    (pair : vs.Pairwise (fun i j => ¬locatedMeet (p i) (p j))) :
    number (fun v => leftInside x (p v)) vs ≤ 1 := by
  induction vs with
  | nil => simp [number]
  | cons v vs ih =>
    obtain ⟨separate,ind⟩ := List.pairwise_cons.mp pair
    by_cases h : leftInside x (p v)
    · have none : ∀ j ∈ vs, ¬leftInside x (p j) := by
        intro j hj h'
        apply separate j hj
        exact ⟨h.1.symm.trans h'.1,by unfold meet; obtain ⟨_,_,_⟩ := h; obtain ⟨_,_,_⟩ := h'; omega⟩
      have zero : number (fun j => leftInside x (p j)) vs ≤ 0 := by
        rw [count_eq,←sum_zero vs]
        apply leOn
        intro j hj
        simp [bit,none j hj]
      simp [number,h]; omega
    · simpa [h,number] using ih ind

private theorem single_bound (v : P × Interval) (z : A → P × Interval) (as : List A)
    (pair : as.Pairwise (fun a b => ¬locatedMeet (z a) (z b))) :
    number (fun a => locatedMeet v (z a)) as - 1 ≤ number (fun a => leftInside (z a) v) as := by
  have overlap := disjoint_at_site z as v pair
  have cap : number (fun a => locatedMeet v (z a)) as ≤
      number (fun a => leftInside (z a) v) as + number (fun a => leftInside v (z a)) as := by
    simp only [count_eq]
    rw [←plusOn]
    apply leOn
    intro a _
    by_cases h : locatedMeet v (z a)
    · rcases endpoint_or h with q | q <;> simp [bit,q,h]
    · simp [bit,h]
  omega

theorem charge_touched (p : V → P × Interval) (z : A → P × Interval)
    (vs : List V) (as : List A)
    (ind : vs.Pairwise (fun i j => ¬locatedMeet (p i) (p j)))
    (anchors : as.Pairwise (fun a b => ¬locatedMeet (z a) (z b))) :
    ((vs.map fun v => number (fun a => locatedMeet (p v) (z a)) as - 1).sum) ≤
      number (fun a => ∃ v ∈ vs, locatedMeet (p v) (z a)) as := by
  have left := leOn vs (f:=fun v => number (fun a => locatedMeet (p v) (z a)) as - 1) (h:=fun v => number (fun a => leftInside (z a) (p v)) as) (fun v _ => single_bound (p v) z as anchors)
  simp only [count_eq] at left ⊢
  change sumOn vs _ ≤ _
  rw [transposeSum] at left
  apply Nat.le_trans left
  apply leOn
  intro a _
  have b := disjoint_at_site p vs (z a) ind
  rw [count_eq] at b
  by_cases hit : ∃ v ∈ vs, locatedMeet (p v) (z a)
  · simpa [bit,hit] using b
  · have none : ∀ v ∈ vs, ¬leftInside (z a) (p v) :=
      fun v h i => hit ⟨v,h,inside_meets i⟩
    simp only [bit,hit,if_false]
    rw [←sum_zero vs]
    apply leOn
    intro v hv
    simp [none v hv,sum_zero]

def grade (g : KS.PrefixMass.Graph V A) (v : V) := g.raw v + (number (g.touches v) g.anchors-1)

theorem grade_cost (g : KS.PrefixMass.Graph V A) (p : V → P × Interval) (z : A → P × Interval)
    (as : g.anchors.Pairwise (fun a b => ¬locatedMeet (z a) (z b)))
    (rep : ∀ v a, g.touches v a ↔ locatedMeet (p v) (z a)) (s : List V)
    (ind : s.Pairwise (fun i j => ¬locatedMeet (p i) (p j))) :
    (s.map (grade g)).sum ≤ cost g s := by
  have touches : ∀ v, g.touches v = fun a => locatedMeet (p v) (z a) :=
    fun v => funext fun a => propext (rep v a)
  have touched : hit g s = (fun a => ∃ v ∈ s, locatedMeet (p v) (z a)) := by
    funext a; apply propext; simp [hit,rep]
  have ch := charge_touched p z s g.anchors ind as
  unfold cost grade
  change sumOn s (fun v => g.raw v + (number (g.touches v) g.anchors - 1)) ≤ _
  rw [plusOn,touched]; simp only [touches]
  exact Nat.add_le_add_left ch _

private theorem out_empty (g : KS.PrefixMass.Graph V A) :
    KS.GraphRank.touched g [] = 0 := by
  unfold KS.GraphRank.touched
  induction g.anchors with
  | nil => simp [number]
  | cons a as ih => simp [number,hit,ih]

private theorem empty_cost (g : KS.PrefixMass.Graph V A) : cost g [] = 0 := by
  simpa [cost,KS.GraphRank.touched] using out_empty g

theorem residual_cost (g : KS.PrefixMass.Graph V A) (u rs : List V) (hz : cost g rs=0) :
    cost g (u++rs)=cost g u := by
  have sub (as : List A) : number (hit g (u++rs)) as ≤ number (hit g u) as+number (hit g rs) as := by
    induction as with
    | nil => simp [number]
    | cons a as ih =>
      have m : hit g (u++rs) a ↔ hit g u a ∨ hit g rs a := by simp [hit]; grind
      simp only [number,m]
      by_cases x : hit g u a <;> by_cases y : hit g rs a <;> simp [x,y] <;> omega
  have le := sub g.anchors
  have ge := cost_mono g (List.sublist_append_left u rs)
  simp only [cost,List.map_append,List.sum_append] at *
  omega

private theorem sumTimes {X : Type} (xs : List X) (f : X → Nat) (K : Nat) :
    sumOn xs (fun x => f x*K) = sumOn xs f*K := by
  induction xs <;> grind [sumOn]

private theorem sub_sum {a b : List Nat} (h : a.Sublist b) : a.sum ≤ b.sum := by
  induction h with
  | slnil => simp
  | cons _ _ ih => simp; omega
  | cons_cons _ _ ih => simp; omega

private theorem weightedProduct (f : V → Nat) (vs : List V) :
    sumOn (choices vs) (fun s => 2^((vs.map f).sum-(s.map f).sum)) =
        (vs.map (fun i => 2^(f i)+1)).prod := by
  induction vs with
  | nil => simp [sumOn,choices]
  | cons v vs ih =>
    have point {s : List V} (h : s ∈ choices vs) : (s.map f).sum ≤ (vs.map f).sum := by
      have sub := (sublist_of_choice h).map f
      exact sub_sum sub
    have scale : sumOn (choices vs) (fun s => 2^(f v+(vs.map f).sum-(s.map f).sum)) =
        sumOn (choices vs) (fun s => 2^((vs.map f).sum-(s.map f).sum))*2^(f v) := by
      rw [←sumTimes]
      apply Nat.le_antisymm <;> apply leOn <;> intro s hs
      all_goals
        have := point hs
        rw [show f v+(vs.map f).sum-(s.map f).sum = ((vs.map f).sum-(s.map f).sum)+f v by omega,Nat.pow_add] <;> exact Nat.le_refl _
    simp only [choices,sumOn,List.map_append,List.sum_append,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,
      Nat.add_sub_add_left,List.prod_cons] at scale ih ⊢
    rw [scale,ih]; simp [Nat.add_mul,Nat.mul_comm]

theorem product_bound (g : KS.PrefixMass.Graph V A) (p : V → P × Interval) (z : A → P × Interval)
    (u rs : List V) (nd : u.Nodup) (hz : cost g rs=0)
    (as : g.anchors.Pairwise (fun a b => ¬locatedMeet (z a) (z b)))
    (rep : ∀ v a, g.touches v a ↔ locatedMeet (p v) (z a))
    (conflict : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → locatedMeet (p i) (p j) → g.rules.conflict i j)
    {C H : Nat} (cap : KS.GraphRank.residualCount g rs ≤ H)
    (binade : 2^(C+cost g (u++rs)) ≤ tightMass g (u++rs)) :
    2^C * 2^((u.map (grade g)).sum) ≤ H * (u.map (fun v => 2^(grade g v)+1)).prod := by
  let B := cost g u
  let W := (u.map (grade g)).sum
  let mult := KS.GraphRank.conditional g (u++rs) [] rs
  have splitting := KS.GraphRank.outside_split g u [] rs hz
  simp only [List.nil_append,empty_cost,Nat.add_zero] at splitting
  change mass g B (u++rs) = sumOn (choices u) (fun s => mult s * 2^(B-cost g s)) at splitting
  have cmp {s : List V} (hs : s ∈ choices u) :
      (mult s * 2^(B-cost g s))*2^W ≤ 2^(W-(s.map (grade g)).sum)*(H*2^B) := by
    have sm := KS.GraphRank.conditional_bound g (u++rs) [] rs s hz
    simp only [out_empty,Nat.pow_zero,Nat.mul_one,List.map_nil,List.prod_nil] at sm
    have small : mult s ≤ H := Nat.le_trans sm cap
    have sub := sublist_of_choice hs
    have fit : cost g s ≤ B := cost_mono g sub
    by_cases live : mult s = 0
    · simp [live]
    have ok : s.Pairwise (fun i j => ¬locatedMeet (p i) (p j)) := by
      apply List.Pairwise.imp_of_mem (R:=fun x y : V => x≠y) _ (sub.nodup nd)
      intro i j hi hj ne inter
      have bans := conflict i (sub.mem hi) j (sub.mem hj) ne inter
      have dead (zz : List V) : term g (cost g s+cost g []) (u++rs) (s++zz)=0 := by
        unfold term
        have bad : ¬relaxed g (u++rs) (s++zz) :=
          fun h => h.1 i (by simp [hi]) j (by simp [hj]) bans
        simp [bad]
      apply live
      change sumOn (choices ([] : List V)) (fun l => sumOn (choices rs) (fun zz =>
        term g (cost g s + cost g []) (u++rs) (s++(l++zz)))) = 0
      change sumOn (choices rs) _ + 0 = 0
      simpa [sumOn,dead] using sum_zero (choices rs)
    have gbound := grade_cost g p z as rep s ok
    have exp : B-cost g s + W ≤ W-(s.map (grade g)).sum + B := by omega
    have shift := Nat.pow_le_pow_right (n:=2) (by decide) exp
    rw [Nat.pow_add,Nat.pow_add] at shift
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul small shift
  have total := leOn (choices u) (fun s hs => cmp hs)
  rw [sumTimes,sumTimes,weightedProduct,←splitting] at total
  unfold tightMass at binade
  rw [residual_cost g u rs hz] at binade
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos B)
  have lower := Nat.le_trans (Nat.mul_le_mul_right (2^W) binade) total
  simpa only [Nat.pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using lower
end
end KS.Grades

end

/-! ## GradeCounts -/
section

namespace KS.GradeCounts
open KS.PrefixMass KS.GraphRank KS.Propagation
noncomputable section
open Classical

def degree (g : KS.PrefixMass.Graph V A) (v : V) := number (g.touches v) g.anchors

def gradeFactor (j : Nat) := if j = 1 then 6 else 2^(j+2)

private theorem one_factor {w d j : Nat} (positive : 0 < j)
    (zero : w=0 → 3 ≤ d) (low : w + (d-1) ≤ j) :
    2^d * (2^w+1) ≤ gradeFactor j := by
  by_cases one : j = 1
  · subst j
    have hw : w = 1 := by by_cases h : w=0 <;> simp_all <;> omega
    have hd : d = 0 ∨ d = 1 := by omega
    rcases hd with rfl | rfl <;> simp [gradeFactor, hw]
  · have exp : d+w+1 ≤ j+2 := by omega
    have pos : 0 < 2^w := Nat.two_pow_pos _
    have mul := Nat.mul_le_mul_left (2^d) (show 2^w+1 ≤ 2^w*2 by omega)
    simp only [gradeFactor,one,if_false]
    exact Nat.le_trans mul (by simpa [Nat.pow_add,Nat.mul_assoc] using
      (Nat.pow_le_pow_right (n:=2) (by decide) exp))

private theorem touched_cons (g : KS.PrefixMass.Graph V A) (v : V) (vs : List V) :
    touched g (v::vs) ≤ degree g v + touched g vs := by
  have general (anchors : List A) :
      number (hit g (v::vs)) anchors ≤ number (g.touches v) anchors + number (hit g vs) anchors := by
    induction anchors with
    | nil => simp [number]
    | cons a as ih =>
      have h : hit g (v::vs) a ↔ g.touches v a ∨ hit g vs a := by simp [hit]
      simp only [number,h]
      by_cases i : g.touches v a <;> by_cases j : hit g vs a <;> simp [i,j] <;> omega
  exact general _

theorem light_factors (g : KS.PrefixMass.Graph V A) (vs : List V) {j : Nat} (hj : 0 < j)
    (zero : ∀ v ∈ vs, g.raw v=0 → 3 ≤ degree g v)
    (low : ∀ v ∈ vs, KS.Grades.grade g v ≤ j) :
    2^(touched g vs) * (vs.map (fun v => 2^g.raw v+1)).prod ≤ (gradeFactor j)^vs.length := by
  induction vs with
  | nil =>
    have z (as : List A) : number (hit g []) as = 0 := by
      induction as <;> simp_all [number,hit]
    simp [touched,z]
  | cons v vs ih =>
    have first := one_factor hj (zero v (by simp)) (low v (by simp))
    have tail := ih (fun u hu => zero u (by simp [hu])) (fun u hu => low u (by simp [hu]))
    have power := Nat.pow_le_pow_right (n:=2) (by decide) (touched_cons g v vs)
    have m := Nat.mul_le_mul_right ((2^g.raw v+1)*(vs.map (fun u => 2^g.raw u+1)).prod) power
    rw [Nat.pow_add] at m
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.pow_succ]
    apply Nat.le_trans m
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul first tail

private theorem log_mono_add (a b : Nat) (h : a ≤ b) : (a+1).log2 ≤ (b+1).log2 :=
  (Nat.le_log2 (by omega)).2 (Nat.le_trans (Nat.log2_self_le (n:=a+1) (by omega)) (by omega))

theorem grade_test (g : KS.PrefixMass.Graph V A) (outside light rs : List V)
    {H C j : Nat} (hj : 0 < j) (hz : cost g rs=0) (cap : residualCount g rs ≤ H)
    (zero : ∀ v ∈ light, g.raw v=0 → 3 ≤ degree g v)
    (low : ∀ v ∈ light, KS.Grades.grade g v ≤ j)
    (viol : 2^(outside.length+light.length+rs.length) <
      population (tightMass g (outside++(light++rs))) * 2^C) :
    2^(rs.length+light.length) < (H * (gradeFactor j)^light.length + 1).log2 * 2^C := by
  have ok := (KS.Scalar.enoughOnes_spec _ _ _ _).1 (enoughOnes_of_violation g outside light rs hz cap viol)
  simp only [KS.Scalar.pow2, Nat.shiftLeft_eq,Nat.one_mul] at ok
  have m := Nat.mul_le_mul_left H (light_factors g light hj zero low)
  rw [← Nat.mul_assoc] at m
  exact Nat.lt_of_lt_of_le ok (Nat.mul_le_mul_right (2^C) (log_mono_add _ _ m))

private theorem sum_perm (w : X → Nat) {a b : List X} (h : a.Perm b) :
    (a.map w).sum = (b.map w).sum := by
  induction h <;> grind

theorem cost_perm (g : KS.PrefixMass.Graph V A) {s t : List V} (h : s.Perm t) :
    cost g s = cost g t := by
  have hh : hit g s = hit g t := by
    funext a; apply propext
    exact ⟨fun ⟨v,hv,m⟩ => ⟨v,h.mem_iff.mp hv,m⟩, fun ⟨v,hv,m⟩ => ⟨v,h.mem_iff.mpr hv,m⟩⟩
  simp only [cost,hh,sum_perm g.raw h]

private theorem perm_relaxed (g : KS.PrefixMass.Graph V A) {av av' s t : List V}
    (h : av.Perm av') (q : s.Perm t) : relaxed g av s ↔ relaxed g av' t := by
  constructor
  · intro ⟨conf,req⟩
    exact ⟨fun i hi j hj => conf i (q.mem_iff.mpr hi) j (q.mem_iff.mpr hj),
      fun i hi j hj edge => q.mem_iff.mp (req i (q.mem_iff.mpr hi) j (h.mem_iff.mpr hj) edge)⟩
  · intro ⟨conf,req⟩
    exact ⟨fun i hi j hj => conf i (q.mem_iff.mp hi) j (q.mem_iff.mp hj),
      fun i hi j hj edge => q.mem_iff.mpr (req i (q.mem_iff.mp hi) j (h.mem_iff.mp hj) edge)⟩

private def selectSum (l : List V) (f : List V → Nat) := ((choices l).map f).sum

private theorem select_cons (a : V) (vs : List V) (f : List V → Nat) :
    selectSum (a::vs) f = selectSum vs f + selectSum vs (fun s => f (a::s)) := by
  simp [selectSum,choices,List.map_append,List.sum_append,List.map_map,Function.comp_def]

private theorem select_perm {u v : List V} (q : u.Perm v) (f : List V → Nat)
    (inv : ∀ {s t}, s.Perm t → f s = f t) : selectSum u f = selectSum v f := by
  induction q generalizing f with
  | nil => rfl
  | cons a h ih =>
    rw [select_cons,select_cons,ih f inv,ih (fun s => f (a::s)) (fun p => inv (p.cons a))]
  | swap a b vs =>
    have same : (fun s => f (b::a::s)) = (fun s => f (a::b::s)) :=
      funext (fun s => inv (List.Perm.swap _ _ _))
    simp only [select_cons,same]
    omega
  | trans _ _ a b => exact (a f inv).trans (b f inv)

theorem tightMass_perm (g : KS.PrefixMass.Graph V A) {u v : List V} (q : u.Perm v) :
    tightMass g u = tightMass g v := by
  change selectSum u (term g (cost g u) u) = selectSum v (term g (cost g v) v)
  have same : term g (cost g u) u = term g (cost g v) v := by
    funext s
    rw [cost_perm g q]
    simp only [term,perm_relaxed g q (List.Perm.refl s)]
  rw [same]
  apply select_perm q
  intro s t h
  simp only [term,perm_relaxed g (List.Perm.refl v) h,cost_perm g h]

theorem all_grade_counts (g : KS.PrefixMass.Graph V A) (u rs : List V) {H C : Nat}
    (hz : cost g rs = 0) (cap : residualCount g rs ≤ H)
    (zero : ∀ v ∈ u, g.raw v = 0 → 3 ≤ degree g v)
    (viol : 2^(u.length+rs.length) < population (tightMass g (u++rs))*2^C)
    (j : Nat) (hj : 0 < j) (n : Nat)
    (hn : n ≤ ((u.map (KS.Grades.grade g)).filter (· ≤ j)).length) :
    2^(rs.length+n) < (H*gradeFactor j^n+1).log2 * 2^C := by
  let eligible := u.filter (fun v => decide (KS.Grades.grade g v ≤ j))
  let light := eligible.take n
  have hlen : n ≤ eligible.length := by
    simpa only [List.filter_map,Function.comp_def,List.length_map,eligible] using hn
  have size : light.length = n := by simp [light, Nat.min_eq_left hlen]
  have sub : light.Sublist u := (List.take_sublist n eligible).trans List.filter_sublist
  obtain ⟨outside,p⟩ := sub.exists_perm_append
  have order : u.Perm (outside++light) := p.trans List.perm_append_comm
  have same := tightMass_perm g (order.append_right rs)
  have lens : u.length = outside.length + light.length := by simpa using order.length_eq
  rw [same,lens,List.append_assoc] at viol
  have low (v) (hv : v ∈ light) : KS.Grades.grade g v ≤ j :=
    of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hv : v ∈ eligible)).2
  simpa [size] using grade_test g outside light rs hj hz cap (fun v h => zero v (sub.mem h)) low viol

theorem empty_grade_test (g : KS.PrefixMass.Graph V A) (u rs : List V) {H C : Nat}
    (hz : cost g rs = 0) (cap : residualCount g rs ≤ H)
    (zero : ∀ v ∈ u, g.raw v = 0 → 3 ≤ degree g v)
    (viol : 2^(u.length+rs.length) < population (tightMass g (u++rs))*2^C) :
    2^rs.length < (H+1).log2 <<< C := by
  have b := all_grade_counts g u rs hz cap zero viol 1 (by decide) 0 (by omega)
  simpa [Nat.shiftLeft_eq] using b

theorem executable_grade_test (g : KS.PrefixMass.Graph V A) (u rs : List V) {H C : Nat}
    (hz : cost g rs = 0) (cap : residualCount g rs ≤ H)
    (zero : ∀ v ∈ u, g.raw v = 0 → 3 ≤ degree g v)
    (viol : 2^(u.length+rs.length) < population (tightMass g (u++rs))*2^C)
    {j n : Nat} (hj : 0 < j) (hn : 0 < n)
    (count : n ≤ ((u.map (KS.Grades.grade g)).filter (· ≤ j)).length) :
    2^(rs.length+n) < (if j=1 then (H*6^n+1).log2 else H.log2+(j+2)*n) <<< C := by
  have h := all_grade_counts g u rs hz cap zero viol j hj n count
  have hp : H ≠ 0 := by
    intro bad
    rw [bad] at h; simp [show Nat.log2 1 = 0 by decide] at h
  by_cases one : j=1
  · simpa [one,gradeFactor,Nat.shiftLeft_eq] using h
  · have pos : 0 < (j+2)*n := Nat.mul_pos (by omega) hn
    have logeq := KS.Scalar.log2ShiftAddOne H ((j+2)*n) hp pos
    rw [Nat.shiftLeft_eq] at logeq
    simpa only [gradeFactor,one,if_false,←Nat.pow_mul,logeq,Nat.shiftLeft_eq] using h
end
end KS.GradeCounts

end

/-! ## Simplicial -/
section

namespace KS.Simplicial
open KS.PrefixMass KS.DeletionLinks KS.PortGeometry KS.Propagation
noncomputable section
open Classical

def CliqueNeighbors (r : Rules V) (vs : List V) (z : V) : Prop :=
  ∀ x ∈ vs, ∀ y ∈ vs, x ≠ y → r.conflict z x → r.conflict z y → r.conflict x y

private theorem minimum_end (p : V → P × Interval) (vs : List V) (ne : vs ≠ []) :
    ∃ z ∈ vs, ∀ v ∈ vs, (p z).2.hi ≤ (p v).2.hi := by
  induction vs with
  | nil => contradiction
  | cons v vs ih =>
    by_cases empty : vs=[]
    · subst vs; exact ⟨v,by simp,by simp⟩
    obtain ⟨z,hz,least⟩ := ih empty
    by_cases le : (p v).2.hi ≤ (p z).2.hi
    · refine ⟨v,by simp,?_⟩
      intro w hw; rcases List.mem_cons.mp hw with rfl|h
      · exact Int.le_refl _
      · exact Int.le_trans le (least _ h)
    · exact ⟨z,by simp [hz],by
        intro w hw; rcases List.mem_cons.mp hw with rfl|h
        · omega
        · exact least _ h⟩

theorem exists_simplicial (p : V → P × Interval) (r : Rules V) (vs : List V)
    (ne : vs ≠ []) (rep : ∀ x ∈ vs, ∀ y ∈ vs, x ≠ y →
      (r.conflict x y ↔ locatedMeet (p x) (p y))) :
    ∃ z ∈ vs, CliqueNeighbors r vs z := by
  obtain ⟨z,hz,least⟩ := minimum_end p vs ne
  refine ⟨z,hz,?_⟩
  intro x hx y hy xy zx zy
  have ax := (rep z hz x hx (fun e => r.irreflexive x (e ▸ zx))).mp zx
  have ay := (rep z hz y hy (fun e => r.irreflexive y (e ▸ zy))).mp zy
  apply (rep x hx y hy xy).mpr
  have rightX := least x hx
  have rightY := least y hy
  exact ⟨ax.1.symm.trans ay.1,by have xlo := ax.2.2; have ylo := ay.2.2; unfold meet; omega⟩

def ordinary (r : Rules V) (w : V → Nat) : KS.PrefixMass.Graph V Unit :=
  ⟨r,w,[],fun _ _ => False⟩

def raised (r : Rules V) (z : V) (w : V → Nat) (v : V) :=
  w v + if r.conflict z v then 1 else 0

private theorem degree_zero (r : Rules V) (z : V) (s : List V)
    (h : ∀ x ∈ s, ¬r.conflict z x) : number (r.conflict z) s = 0 := by
  induction s <;> grind [number]

private theorem degree_one (r : Rules V) (z : V) (s : List V) (nd : s.Nodup)
    (one : ∀ x ∈ s, ∀ y ∈ s, r.conflict z x → r.conflict z y → x=y)
    (any : ∃ x ∈ s, r.conflict z x) : number (r.conflict z) s = 1 := by
  induction s with
  | nil => simp at any
  | cons v vs ih =>
    by_cases front : r.conflict z v
    · have tail : ∀ x ∈ vs, ¬r.conflict z x := by
        intro x hx h
        have eq := one v (by simp) x (by simp [hx]) front h
        exact (List.nodup_cons.mp nd).1 (eq ▸ hx)
      simp [number,front,degree_zero r z vs tail]
    · have ⟨x,hx,near⟩ := any
      have mem : x∈vs := (List.mem_cons.mp hx).resolve_left (fun e => front (e ▸ near))
      have tail := ih (List.nodup_cons.mp nd).2
        (fun a ha b hb => one a (by simp [ha]) b (by simp [hb])) ⟨x,mem,near⟩
      simp [number,front,tail]

private theorem weight_eq (r : Rules V) (z : V) (w : V → Nat) (s : List V) :
    cost (ordinary r (raised r z w)) s =
      cost (ordinary r w) s + number (r.conflict z) s := by
  have sum : (s.map (raised r z w)).sum = (s.map w).sum + number (r.conflict z) s := by
    induction s with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,raised,number,ih]; omega
  simpa only [cost,ordinary,number,Nat.add_zero] using sum

private def independent (r : Rules V) (s : List V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ¬r.conflict x y

private theorem relax_iff (r : Rules V) (w : V → Nat) (av s : List V)
    (free : ∀ x ∈ s, ∀ y ∈ av, ¬r.requires x y) :
    relaxed (ordinary r w) av s ↔ independent r s := by
  exact ⟨fun ok => ok.1,fun no => ⟨no,fun x hx y hy h => False.elim (free x hx y hy h)⟩⟩

private theorem cons_indep (r : Rules V) (z : V) (s : List V) :
    independent r (z::s) ↔ independent r s ∧ ∀ x ∈ s, ¬ r.conflict z x := by
  constructor
  · intro h; exact ⟨fun x hx y hy => h x (by simp [hx]) y (by simp [hy]),
      fun x hx => h z (by simp) x (by simp [hx])⟩
  · rintro ⟨ok,clear⟩ x hx y hy
    rcases List.mem_cons.mp hx with ex|mx
    · subst x
      rcases List.mem_cons.mp hy with ey|my
      · subst y; exact r.irreflexive _
      · exact clear _ my
    · rcases List.mem_cons.mp hy with ey|my
      · subst y; exact fun near => clear _ mx (r.symmetric _ _ near)
      · exact ok _ mx _ my

theorem deletion_halves (r : Rules V) (w : V → Nat) (z : V) (vs : List V) {B : Nat}
    (zero : w z=0) (nd : (z::vs).Nodup)
    (free : ∀ x ∈ z::vs, ∀ y ∈ z::vs, ¬ r.requires x y)
    (clique : CliqueNeighbors r vs z) (fits : cost (ordinary r w) vs < B) :
    mass (ordinary r w) B (z::vs) = 2 * mass (ordinary r (raised r z w)) B vs := by
  let g := ordinary r w
  let newG := ordinary r (raised r z w)
  have row (s : List V) (hs : s∈choices vs) :
      term g B (z::vs) s + term g B (z::vs) (z::s) = 2*term newG B vs s := by
    have sub := sublist_of_choice hs
    have anymem (x) (hx : x∈s) : x∈z::vs := by simp [sub.mem hx]
    have both (x) (hx : x∈z::s) : x∈z::vs := (List.mem_cons.mp hx).elim (by rintro rfl; simp) (anymem x)
    have ar := relax_iff r w (z::vs) s (fun x hx => free x (anymem x hx))
    have br := relax_iff r w (z::vs) (z::s) (fun x hx => free x (both x hx))
    have cr := relax_iff r (raised r z w) vs s
      (fun x hx y hy => free x (anymem x hx) y (by simp [hy]))
    have cw : cost g (z::s) = cost g s := by simp [g,ordinary,cost,number,zero]
    have ww : cost newG s = cost g s + number (r.conflict z) s := weight_eq ..
    dsimp only [g,newG] at cw ww ⊢
    simp only [term,ar,br,cr,cons_indep]
    by_cases ok : independent r s
    · by_cases there : ∃ x∈s, r.conflict z x
      · have none : ¬∀ x∈s, ¬r.conflict z x := fun h => there.elim (fun x ⟨hx,hc⟩ => h x hx hc)
        have single : ∀ x ∈ s, ∀ y ∈ s, r.conflict z x → r.conflict z y → x=y := by
          intro x hx y hy nx ny
          exact Classical.byContradiction (fun ne => ok x hx y hy (clique x (sub.mem hx) y (sub.mem hy) ne nx ny))
        have dg := degree_one r z s (sub.nodup (List.nodup_cons.mp nd).2) single there
        have fit := Nat.lt_of_le_of_lt (cost_mono g sub) fits
        have scale : B-cost g s = B-(cost g s+1)+1 := by omega
        simp only [ok,none,and_false,if_true,if_false,Nat.add_zero,ww,dg,units]
        rw [scale,Nat.pow_succ,Nat.mul_comm]
      · have clear : ∀ x∈s, ¬r.conflict z x := fun x hx near => there ⟨x,hx,near⟩
        rw [if_pos ok,if_pos ⟨ok,clear⟩,if_pos ok,cw,ww,degree_zero r z s clear,Nat.add_zero,Nat.two_mul]
    · simp [ok]
  unfold mass
  simp only [choices,List.map_append,List.sum_append,List.map_map,Function.comp_def]
  have sum (ss : List (List V)) (inside : ∀ s∈ss, s∈choices vs) :
      (ss.map (term g B (z::vs))).sum + (ss.map (fun s => term g B (z::vs) (z::s))).sum =
        2*(ss.map (term newG B vs)).sum := by
    induction ss <;> grind
  exact sum (choices vs) (fun _ h => h)

private theorem mass_perm (g : KS.PrefixMass.Graph V A) {s t : List V} (pm : s.Perm t) {B : Nat}
    (fit : cost g s ≤ B) : mass g B s = mass g B t := by
  have c := KS.GradeCounts.cost_perm g pm
  have m := KS.GradeCounts.tightMass_perm g pm
  let k := B-cost g s
  have left : cost g s + k = B := by dsimp [k]; omega
  have right : cost g t + k = B := c ▸ left
  have a := mass_scale g s (B:=cost g s) k (Nat.le_refl _)
  have b := mass_scale g t (B:=cost g t) k (Nat.le_refl _)
  rw [left] at a; rw [right] at b
  change mass g (cost g s) s = mass g (cost g t) t at m
  rw [a,b,m]

theorem all_zero_smoothing (p : V → P × Interval) (r : Rules V) (w : V → Nat)
    (vs : List V) {B : Nat} (ne : vs ≠ []) (nd : vs.Nodup)
    (zeros : ∀ x ∈ vs, w x=0) (free : ∀ x ∈ vs, ∀ y ∈ vs, ¬r.requires x y)
    (rep : ∀ x ∈ vs, ∀ y ∈ vs, x ≠ y → (r.conflict x y ↔ locatedMeet (p x) (p y)))
    (precision : cost (ordinary r w) vs < B) :
    ∃ z ∈ vs, ∃ tail : List V, vs.Perm (z::tail) ∧
      mass (ordinary r w) B vs = 2*mass (ordinary r (raised r z w)) B tail := by
  obtain ⟨z,hz,cl⟩ := exists_simplicial p r vs ne rep
  let tail := vs.erase z
  have pm : vs.Perm (z::tail) := List.perm_cons_erase hz
  have small : cost (ordinary r w) tail ≤ cost (ordinary r w) vs := by
    rw [KS.GradeCounts.cost_perm _ pm]
    exact cost_mono _ (List.sublist_cons_self ..)
  have member (x) (hx : x∈z::tail) : x∈vs := pm.mem_iff.mpr hx
  refine ⟨z,hz,tail,pm,(mass_perm _ pm (Nat.le_of_lt precision)).trans ?_⟩
  exact deletion_halves r w z tail (zeros z hz) (pm.nodup_iff.mp nd)
    (fun x hx y hy => free x (member _ hx) y (member _ hy))
    (fun x hx y hy => cl x (member _ (by simp [hx])) y (member _ (by simp [hy])))
    (Nat.lt_of_le_of_lt small precision)

theorem empty_unit (r : Rules V) (w : V → Nat) (vs : List V) (B : Nat) :
    2^B ≤ mass (ordinary r w) B vs := by
  have member : []∈choices vs := by
    induction vs with
    | nil => simp [choices]
    | cons v vs ih => exact List.mem_append_left _ ih
  have valid : relaxed (ordinary r w) vs [] := by simp [relaxed]
  have cell : term (ordinary r w) B vs []=2^B := by
    rw [term,if_pos valid]; simp [cost,ordinary,number,units]
  have le (ls : List Nat) {n : Nat} (hn : n∈ls) : n ≤ ls.sum := by
    induction ls <;> grind
  rw [←cell]
  exact le _ (List.mem_map.mpr ⟨[],member,rfl⟩)

theorem violation_descends {old new B C f : Nat} (half : old=2*new)
    (unit : 2^B ≤ new) (lower : 2^(B+C) ≤ old) (upper : old < 2^(B+C)*2)
    (viol : 2^(f+1) < population old * 2^C) :
    ∃ c, C=c+1 ∧ 2^(B+c) ≤ new ∧ new < 2^(B+c)*2 ∧ 2^f < population new * 2^c := by
  cases C with
  | zero => simp only [Nat.add_zero] at upper; omega
  | succ c =>
    have pop : population old=population new := by
      rw [half]; simpa only [Nat.pow_one] using population_scale 1 new
    simp only [Nat.add_succ,Nat.pow_succ,pop] at lower upper viol
    refine ⟨c,rfl,by omega,by omega,?_⟩
    rw [←Nat.mul_assoc] at viol
    omega

theorem all_zero_violation_descends (p : V → P × Interval) (r : Rules V) (w : V → Nat)
    (vs : List V) {B C : Nat} (ne : vs ≠ []) (nd : vs.Nodup)
    (zeros : ∀ x ∈ vs, w x=0) (free : ∀ x ∈ vs, ∀ y ∈ vs, ¬r.requires x y)
    (rep : ∀ x ∈ vs, ∀ y ∈ vs, x ≠ y → (r.conflict x y ↔ locatedMeet (p x) (p y)))
    (precision : cost (ordinary r w) vs < B)
    (lower : 2^(B+C) ≤ mass (ordinary r w) B vs)
    (upper : mass (ordinary r w) B vs < 2^(B+C)*2)
    (viol : 2^vs.length < population (mass (ordinary r w) B vs) * 2^C) :
    ∃ z ∈ vs, ∃ tail : List V, ∃ c : Nat, vs.Perm (z::tail) ∧ C=c+1 ∧
      2^(B+c) ≤ mass (ordinary r (raised r z w)) B tail ∧
      mass (ordinary r (raised r z w)) B tail < 2^(B+c)*2 ∧
      2^tail.length < population (mass (ordinary r (raised r z w)) B tail) * 2^c := by
  obtain ⟨z,hz,tail,pm,half⟩ := all_zero_smoothing p r w vs ne nd zeros free rep precision
  have len := pm.length_eq
  rw [List.length_cons] at len
  obtain ⟨c,eq,lo,hi,bad⟩ := violation_descends half (empty_unit r (raised r z w) tail B) lower upper
    (len ▸ viol)
  exact ⟨z,hz,tail,c,pm,eq,lo,hi,bad⟩

end
end KS.Simplicial

end

/-! ## LayoutMass -/
section

namespace KS.LayoutMass

open KS.PrefixMass KS.LayoutTerms
noncomputable section
open Classical

def Compatible (g : KS.PrefixMass.Graph V A) (s z : List V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ z, ¬g.rules.conflict x y

def compatibleCount (g : KS.PrefixMass.Graph V A) (rs s : List V) : Nat :=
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
  induction p <;> grind

private theorem split_valid (g : KS.PrefixMass.Graph V A) (pos rs s z : List V)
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

theorem mass_decomposes (g : KS.PrefixMass.Graph V A) (pos rs : List V) (e : Nat)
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

theorem value_eq_mass (g : KS.PrefixMass.Graph V A) (pos rs : List V) (e : Nat)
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

end

/-! ## OrdinaryMinimal -/
section

namespace KS.OrdinaryMinimal
open KS.PrefixMass KS.Simplicial KS.DeletionLinks KS.Propagation KS.LayoutTerms
noncomputable section
open Classical

def NoReq (r : Rules V) (vs : List V) : Prop := ∀ x∈vs, ∀ y∈vs, ¬r.requires x y

theorem NoReq.restrict {r : Rules V} {u vs : List V} (h : NoReq r vs)
    (inc : ∀ x∈u, x∈vs) : NoReq r u := fun x hx y hy => h x (inc x hx) y (inc y hy)

private theorem denom_split (g : KS.PrefixMass.Graph V A) (av : List V) {B : Nat} (fit : cost g av ≤ B) :
    mass g B av = tightMass g av * 2^(B-cost g av) := by
  have eq := mass_scale g av (B:=cost g av) (B-cost g av) (Nat.le_refl _)
  rwa [Nat.add_sub_of_le fit] at eq

theorem mass_perm (g : KS.PrefixMass.Graph V A) {u vs : List V} (pm : u.Perm vs) {B : Nat}
    (fit : cost g vs ≤ B) : mass g B u=mass g B vs := by
  have c := KS.GradeCounts.cost_perm g pm
  rw [denom_split g u (c ▸ fit),denom_split g vs fit,c,KS.GradeCounts.tightMass_perm g pm]

private theorem double_one (g : KS.PrefixMass.Graph V A) (v : V) (vs : List V) {B : Nat}
    (new_ : v ∉ vs) (fit : cost g (v::vs) ≤ B) :
    mass g B (v::vs) ≤ 2 * mass g B vs := by
  let q := 2^(g.raw v + fresh g v vs)
  have pos : 0< q := Nat.two_pow_pos _
  have h := one_step g B new_ (fun s hs => Nat.le_trans (cost_mono g ((sublist_of_choice hs).cons_cons v)) fit)
  change mass g B (v::vs)*q ≤ mass g B vs*(q+1) at h
  apply Nat.le_of_mul_le_mul_right _ pos
  calc _ ≤ _ := h
       _ ≤ mass g B vs*(q+q) := Nat.mul_le_mul_left _ (by omega)
       _ = _ := by simp [Nat.mul_add,Nat.two_mul,Nat.add_mul]

theorem projection (g : KS.PrefixMass.Graph V A) (removed kept : List V) {B : Nat}
    (unique : (removed++kept).Nodup) (fit : cost g (removed++kept) ≤ B) :
    mass g B (removed++kept) ≤ 2^removed.length * mass g B kept := by
  induction removed with
  | nil => simp
  | cons v rest ih =>
    have n := List.nodup_cons.mp unique
    have h := double_one g v (rest++kept) n.1 fit
    have t := ih n.2 (Nat.le_trans (cost_mono g (List.sublist_cons_self ..)) fit)
    simpa only [List.length_cons,List.cons_append,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
      using Nat.le_trans h (Nat.mul_le_mul_left 2 t)

def Holds (f B m : Nat) := ∀ c, 2^(B+c) ≤ m → m < 2^(B+(c+1)) →
  population m * 2^c ≤ 2^f

theorem grid_good (g : KS.PrefixMass.Graph V A) (vs : List V) {B : Nat} (fit : cost g vs ≤ B)
    (good : Holds vs.length (cost g vs) (tightMass g vs)) : Holds vs.length B (mass g B vs) := by
  intro c lo hi
  let k := B-cost g vs
  have e : B = k+cost g vs := by dsimp [k]; omega
  have eq : mass g B vs = 2^k*tightMass g vs := (denom_split g vs fit).trans (Nat.mul_comm ..)
  rw [eq,population_scale]
  apply good c
  · rw [eq,show B+c=k+(cost g vs+c) by omega,Nat.pow_add] at lo
    exact Nat.le_of_mul_le_mul_left lo (Nat.two_pow_pos _)
  · rw [eq,show B+(c+1)=k+(cost g vs+(c+1)) by omega,Nat.pow_add] at hi
    exact (Nat.mul_lt_mul_left (Nat.two_pow_pos _)).mp hi

theorem grid_iff (g : KS.PrefixMass.Graph V A) (vs : List V) {B : Nat} (fit : cost g vs ≤ B) :
    Holds vs.length (cost g vs) (tightMass g vs) ↔ Holds vs.length B (mass g B vs) := by
  refine ⟨grid_good g vs fit,?_⟩
  intro good c lo hi
  let k := B-cost g vs
  have e : B=k+cost g vs := by dsimp [k]; omega
  have eq : mass g B vs = 2^k*tightMass g vs := (denom_split g vs fit).trans (Nat.mul_comm ..)
  have go {d : Nat} : 2^(B+d) = 2^k*2^(cost g vs+d) := by
    rw [show B+d=k+(cost g vs+d) by omega,Nat.pow_add]
  have ok := good c (by rw [go,eq]; exact Nat.mul_le_mul_left _ lo)
    (by rw [go,eq]; exact Nat.mul_lt_mul_of_pos_left hi (Nat.two_pow_pos _))
  simpa only [eq,population_scale] using ok


end
end KS.OrdinaryMinimal

end

/-! ## Rectangle -/
section

namespace KS.Rectangle

private theorem polynomial_step {a b : Nat} (h : 8*b ≤ a) : (a+b)^20 ≤ 16*a^20 := by
  have h₁ : 8*(a+b) ≤ 9*a := by omega
  have h₂ := Nat.pow_le_pow_left h₁ 20
  simp only [Nat.mul_pow] at h₂
  have h₃ : (9:Nat)^20 ≤ 8^20*16 := by decide
  have h₄ := Nat.mul_le_mul_right (a^20) h₃
  apply (Nat.mul_le_mul_left_iff (by decide : 0 < 8^20)).mp
  exact Nat.le_trans h₂ (by simpa only [Nat.mul_assoc] using h₄)

private theorem many_from_32 (k : Nat) :
    (2+3*(32+k))^20 < 2^(4*(32+k)+5) := by
  induction k <;> grind

private theorem one_from_32 (k : Nat) :
    2^27*(1+(32+k))^20 < 2^(4*(32+k)) := by
  induction k <;> grind

theorem many_escape_fails (t : Nat) (ht : 32 ≤ t) : (2+3*t)^20 < 2^(4*t+5) := by
  simpa only [show 32+(t-32) = t by omega] using many_from_32 (t-32)

theorem one_escape_fails (r : Nat) (hr : 32 ≤ r) : 2^27*(1+r)^20 < 2^(4*r) := by
  simpa only [show 32+(r-32) = r by omega] using one_from_32 (r-32)

theorem finite_rectangle {r k c : Nat} (hk : 1 ≤ k)
    (hc : 20*c ≤ 16*r+12*k+15)
    (one : k=1 → 2^(4*r) < 2^27*(1+r)^20)
    (many : 2≤ k → 2^(4*(r+2*k)+5) < (2+3*(r+2*k))^20) :
    r ≤ 31 ∧ k ≤ 15 ∧ c ≤ 26 := by
  by_cases e : k=1
  · have limit : r < 32 := by
      apply Nat.lt_of_not_ge
      intro h
      exact Nat.lt_asymm (one e) (one_escape_fails r h)
    omega
  · have limit : r+2*k < 32 := by
      apply Nat.lt_of_not_ge
      intro h
      exact Nat.lt_asymm (many (by omega)) (many_escape_fails (r+2*k) h)
    omega

end KS.Rectangle

end

/-! ## HeavyRanks -/
section

namespace KS.HeavyRanks
open KS.Scalar

private theorem quotient_step (f d cost i : Nat) (hi : 2 ≤ i)
    (hd : 0 < d) (hcost : cost ≤ f) (hscale : 2 * ((i + 1) * d) ≤ f) :
    (f-cost)/(i*d) + 1 ≤ (2*f-cost)/((i+1)*d) := by
  let q := (f-cost)/(i*d)
  have hq : q*(i*d) ≤ f-cost := Nat.div_mul_le_self _ _
  have htwice : 2*(q*d) ≤ q*(i*d) := by
    simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      using Nat.mul_le_mul_right (q*d) hi
  have hsum : q*d + (i+1)*d ≤ f := by omega
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) hd)).mpr
  change (q+1)*((i+1)*d) ≤ 2*f-cost
  calc
    _ = q*(i*d) + (q*d + (i+1)*d) := by simp [Nat.add_mul, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    _ ≤ 2*f-cost := by omega

private def ell (r c : Nat) :=
  let m := massFloor r c
  if m ≤ 1 then 0 else Nat.log2 (m-1)+1

private def raw (r c i : Nat) : Nat :=
  (pow2 (r+i) - ell r c * pow2 c)/(i*pow2 c)

private theorem rank_eq (r c i : Nat) :
    rankBound r c i = max 1 (raw r c i - 2) := by
  simp only [rankBound,raw,ell,pow2,Nat.shiftLeft_eq,Nat.one_mul]

private theorem pow2_succ (n : Nat) : pow2 (n+1) = 2*pow2 n := by
  simp [pow2, Nat.shiftLeft_succ]

private def growthBase (r c : Nat) : Bool :=
  decide (ell r c * pow2 c ≤ pow2 (r+13) ∧ 2*(14*pow2 c) ≤ pow2 (r+13) ∧
    4 ≤ raw r c 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem growthRows : bins.all (fun (r,c) => growthBase r c) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem atRank (r c : Nat) (mem : (r,c) ∈ bins) (k : Nat) :
    ell r c * pow2 c ≤ pow2 (r+(13+k)) ∧
    2*((13+k+1)*pow2 c) ≤ pow2 (r+(13+k)) ∧
    4 ≤ raw r c (13+k) := by
  induction k with
  | zero => simpa [growthBase] using List.all_eq_true.mp growthRows (r,c) mem
  | succ k ih =>
    obtain ⟨hcost, hscale, hraw⟩ := ih
    have hstep := quotient_step (pow2 (r+(13+k))) (pow2 c) (ell r c * pow2 c)
      (13+k) (by omega) (by simpa [pow2, Nat.one_shiftLeft] using Nat.two_pow_pos c) hcost hscale
    have double : pow2 (r+(13+(k+1))) = 2 * pow2 (r+(13+k)) := by
      rw [show r+(13+(k+1)) = r+(13+k)+1 by omega, pow2_succ]
    have twice : pow2 c ≤ (13+k+1)*pow2 c := by
      simpa using Nat.mul_le_mul_right (pow2 c) (show 1 ≤ 13+k+1 by omega)
    have expand : (13+(k+1)+1)*pow2 c = (13+k+1)*pow2 c + pow2 c := by
      rw [show 13+(k+1)+1 = (13+k+1)+1 by omega, Nat.add_mul, Nat.one_mul]
    constructor
    · rw [double]; omega
    constructor
    · rw [double,expand]; omega
    · change 4 ≤ (pow2 (r+(13+(k+1)))-ell r c*pow2 c)/((13+(k+1))*pow2 c)
      rw [double]
      exact Nat.le_trans hraw (Nat.le_trans (Nat.le_succ _) hstep)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem weight_rank_grows {r c : Nat} (mem : (r,c) ∈ bins) (k : Nat) :
    rankBound r c (13+k) + 1 ≤ rankBound r c (13+k+1) := by
  obtain ⟨hcost,hscale,hraw⟩ := atRank r c mem k
  have h := quotient_step (pow2 (r+(13+k))) (pow2 c) (ell r c*pow2 c)
    (13+k) (by omega) (by simpa [pow2, Nat.one_shiftLeft] using Nat.two_pow_pos c) hcost hscale
  have double : pow2 (r+(13+k+1)) = 2*pow2 (r+(13+k)) := by
    rw [show r+(13+k+1)=r+(13+k)+1 by omega, pow2_succ]
  have hr : raw r c (13+k)+1 ≤ raw r c (13+k+1) := by
    simpa only [raw,double] using h
  simp only [rank_eq]
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem weight_rank_tail {r c : Nat} (mem : (r,c) ∈ bins) (k : Nat) :
    rankBound r c 13 + k ≤ rankBound r c (13+k) := by
  induction k with
  | zero => simp
  | succ k ih => exact Nat.le_trans (Nat.succ_le_succ ih) (weight_rank_grows mem k)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem telescope_step {d e : Nat} (hd : 0 < d) (he : 2*d ≤ e) :
    2 * ((d-1)*(e+1)) ≤ e*(2*d-1) := by
  cases d with
  | zero => omega
  | succ n =>
    have h : 2*(n+1)-1 = 2*n+1 := by omega
    rw [h, Nat.add_sub_cancel]
    have ident : e*(2*n+1) = 2*(n*e)+e := by
      simp [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm]
    rw [ident, Nat.mul_add, Nat.mul_one, Nat.mul_add]
    omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem geometric_tail (u : Nat) (ws : List Nat)
    (hw : ∀ i (hi : i < ws.length), u+1+i ≤ ws[i]) :
    (2^u - 1) * (ws.map (fun w => 2^w+1)).prod ≤ 2^u * 2^ws.sum := by
  induction ws generalizing u with
  | nil => simp
  | cons w ws ih =>
    have hhead := hw 0 (by simp)
    have e : 2*(2^u) ≤ 2^w := by
      have := Nat.pow_le_pow_right (n := 2) (by decide) (by simpa using hhead : u+1 ≤ w)
      simpa [Nat.pow_succ,Nat.mul_comm] using this
    have co := telescope_step (Nat.two_pow_pos u) e
    have suff := ih (u+1) (fun i hi => by
      have bound := hw i.succ (by simpa using hi)
      change u+1+(i+1) ≤ ws[i] at bound
      omega)
    rw [Nat.pow_succ, Nat.mul_comm (2^u) 2] at suff
    have first := Nat.mul_le_mul_right (ws.map (fun w => 2^w+1)).prod co
    have second := Nat.mul_le_mul_left (2^w) suff
    rw [Nat.mul_assoc (2^w) (2*2^u-1)] at first
    have both := Nat.le_trans first second
    apply (Nat.mul_le_mul_left_iff (k := 2) (by decide)).mp
    simpa only [List.map_cons,List.prod_cons,List.sum_cons,Nat.pow_add,Nat.mul_assoc,
      Nat.mul_left_comm,Nat.mul_comm] using both

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def ntop (ws : List Nat) := (ws.map (fun w => 2^w+1)).prod
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def nden (ws : List Nat) := 2^ws.sum
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def mweight (r c i : Nat) := max 8 (rankBound r c i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem partial_minima (xs ys : List Nat) (h : xs.length ≤ ys.length)
    (hmin : ∀ i (hi : i < xs.length), ys[i]'(by omega) ≤ xs[i]) :
    ntop xs * nden ys ≤ ntop ys * nden xs := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => simp [ntop,nden]
    | cons x xs =>
      change xs.length+1 ≤ 0 at h
      omega
  | cons y ys ih =>
    cases xs with
    | nil =>
      have rest := ih [] (by simp) (by simp)
      have one : 2^y ≤ 2^y+1 := Nat.le_succ _
      simpa [ntop,nden,Nat.pow_add] using Nat.mul_le_mul one rest
    | cons x xs =>
      have lower := hmin 0 (by simp)
      change y ≤ x at lower
      have powers : 2^y ≤ 2^x := Nat.pow_le_pow_right (by decide) lower
      have one : (2^x+1)*2^y ≤ (2^y+1)*2^x := by
        simp only [Nat.add_mul,Nat.one_mul]
        rw [Nat.mul_comm (2^x)]; omega
      have rest := ih xs (by simpa using h) (fun i hi => by
        exact hmin (i+1) (by simpa using hi))
      simpa only [ntop,nden,List.map_cons,List.sum_cons,List.prod_cons,Nat.pow_add,
        Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul one rest

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def heaped (r c : Nat) (a : Ratio) (i : Nat) : Ratio :=
  let w := mweight r c i
  ⟨a.top * (pow2 w+1), a.bottom <<< w⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem fold_formula (r c : Nat) (inds : List Nat) (a : Ratio) :
    inds.foldl (heaped r c) a =
      ⟨a.top * ntop (inds.map (mweight r c)), a.bottom * nden (inds.map (mweight r c))⟩ := by
  induction inds generalizing a with
  | nil => cases a; simp [ntop,nden]
  | cons i is ih =>
    rw [List.foldl_cons,ih]
    simp [ntop,nden,heaped,pow2,Nat.shiftLeft_eq,Nat.pow_add,Nat.mul_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def geo (r c : Nat) : Ratio :=
  let d := pow2 (rankBound r c 13-1)
  ⟨d,d-1⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def minima (r c q : Nat) : List Nat :=
  ((List.range (12-q)).map (·+q+1)).map (mweight r c)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem tailFactor (r c q : Nat) : tailBound r c q =
    ⟨(geo r c).top * ntop (minima r c q),(geo r c).bottom * nden (minima r c q)⟩ := by
  exact fold_formula r c _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem heavy_continuation_bound {r c : Nat} (mem : (r,c) ∈ bins) (q : Nat) (ws : List Nat)
    (hw : ∀ i (hi : i < ws.length), max 8 (rankBound r c (q+i+1)) ≤ ws[i]) :
    (tailBound r c q).bottom * (ws.map (fun w => 2^w+1)).prod ≤
    (tailBound r c q).top * 2^ws.sum := by
  let k := 12-q
  let head := ws.take k
  let rest := ws.drop k
  have llen : (minima r c q).length = k := by simp [minima,k]
  have correct : head.length ≤ (minima r c q).length := by
    rw [llen]; apply List.length_take_le
  have part := partial_minima head (minima r c q) correct (fun i hi => by
    have hws : i < ws.length := Nat.lt_of_lt_of_le hi (List.length_take_le' _ _)
    simpa [head,minima,mweight,Nat.add_comm i q] using hw i hws)
  have inf : (geo r c).bottom * ntop rest ≤ (geo r c).top * nden rest := by
    simp only [geo,pow2,Nat.one_shiftLeft,ntop,nden]
    apply geometric_tail (rankBound r c 13 - 1) rest
    intro i hi
    have hh : k+i < ws.length := by have := hi; simp [rest] at this; omega
    have lower := Nat.le_trans (Nat.le_max_right _ _) (hw (k+i) hh)
    have offset : 13 ≤ q+(k+i)+1 := by dsimp [k]; omega
    have hupper := weight_rank_tail mem (q+(k+i)+1-13)
    rw [show 13+(q+(k+i)+1-13) = q+(k+i)+1 by omega] at hupper
    have hb : 1 ≤ rankBound r c 13 := Nat.le_max_left _ _
    have offi : i ≤ q+(k+i)+1-13 := by dsimp [k]; omega
    change _ ≤ (ws.drop k)[i]
    rw [List.getElem_drop]
    omega
  have whole := Nat.mul_le_mul part inf
  rw [tailFactor]
  have restore : ws = head ++ rest := (List.take_append_drop _ _).symm
  rw [restore]
  simpa only [ntop,nden,List.map_append,List.prod_append,List.sum_append,
    Nat.pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using whole

end KS.HeavyRanks

end

/-! ## GradeProduct -/
section

namespace KS.GradeProduct

private theorem rank_count (ws : List Nat) (sorted : ws.Pairwise (· ≤ ·))
    (i : Nat) (h : i < ws.length) :
    i+1 ≤ (ws.filter (fun w => decide (w ≤ ws[i]))).length := by
  induction ws generalizing i with
  | nil => simp at h
  | cons a ws ih =>
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < ws.length := by simpa using h
      have le := (List.pairwise_cons.mp sorted).1 _ (List.getElem_mem hi)
      have rest := ih (List.pairwise_cons.mp sorted).2 i hi
      simpa [le] using Nat.succ_le_succ rest

private theorem upper_tail (ws : List Nat) (hw : ∀ i (h : i < ws.length), 2+i ≤ ws[i]) :
    3*(ws.map (fun w => 2^w+1)).prod ≤ 5*2^ws.sum := by
  cases ws with
  | nil => decide
  | cons w ws =>
    have first : 2 ≤ w := hw 0 (by simp)
    have tail := KS.HeavyRanks.geometric_tail 2 ws (fun i hi => by
      have := hw (i+1) (by simpa using hi)
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using this)
    change 3*(ws.map (fun w => 2^w+1)).prod ≤ 4*2^ws.sum at tail
    have large : 4 ≤ 2^w := Nat.pow_le_pow_right (n := 2) (by decide) first
    have lead : (2^w+1)*4 ≤ 5*2^w := by omega
    simp only [List.map_cons,List.prod_cons,List.sum_cons,Nat.pow_add]
    calc
      _ = (2^w+1) * (3*(ws.map (fun v => 2^v+1)).prod) := by ac_rfl
      _ ≤ (2^w+1) * (4*2^ws.sum) := Nat.mul_le_mul_left _ tail
      _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (2^ws.sum) lead

theorem sorted_rank (ws : List Nat) (sorted : ws.Pairwise (· ≤ ·))
    (k : Nat) (pos : ∀ w ∈ ws, 1 ≤ w)
    (counts : ∀ j, 1 ≤ j → (ws.filter (fun w => decide (w ≤ j))).length ≤ k+j-1)
    (i : Nat) (hi : i < (ws.drop k).length) : 2+i ≤ (ws.drop k)[i] := by
  have idx : k+i < ws.length := by simp at hi; omega
  have rank := rank_count ws sorted (k+i) idx
  have cap := counts ws[k+i] (pos _ (List.getElem_mem idx))
  rw [List.getElem_drop]
  omega

theorem product_of_cumulative (gs : List Nat) (k : Nat) (pos : ∀ w ∈ gs, 1 ≤ w)
    (counts : ∀ j, 1 ≤ j → (gs.filter (fun w => decide (w ≤ j))).length ≤ k+j-1) :
    3 * 2^k * (gs.map (fun w => 2^w+1)).prod ≤ 5 * 3^k * 2^gs.sum := by
  let ws := gs.mergeSort (fun x y => decide (x ≤ y))
  have perm : ws.Perm gs := List.mergeSort_perm _ _
  have sorted : ws.Pairwise (· ≤ ·) := by
    have s := List.pairwise_mergeSort (le := fun x y : Nat => decide (x ≤ y))
      (by intro a b c hab hbc; simp at *; omega)
      (by intro a b; simp; omega) gs
    simpa only [decide_eq_true_eq] using s
  have wsPos (w) (h : w ∈ ws) : 1 ≤ w := pos _ (perm.mem_iff.mp h)
  have wsCount (j) (hj : 1 ≤ j) : (ws.filter (fun w => decide (w ≤ j))).length ≤ k+j-1 := by
    rw [(perm.filter (fun w => decide (w ≤ j))).length_eq]; exact counts j hj
  have right := upper_tail _ (sorted_rank ws sorted k wsPos wsCount)
  have left := KS.Scalar.raw_suffix_bound 1 k (ws.take k) (List.length_take_le _ _)
    (fun w h => wsPos w ((List.take_sublist k ws).mem h))
  simp only [Nat.pow_one] at left
  have both := Nat.mul_le_mul left right
  rw [← (perm.map (fun w => 2^w+1)).prod_nat, ← perm.sum_nat]
  rw [←List.take_append_drop k ws]
  simpa only [List.map_append,List.prod_append,List.sum_append,Nat.pow_add,
    Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using both

end KS.GradeProduct

end

/-! ## FactorMap -/
section

namespace KS.FactorMap

variable {V : Type*} [Fintype V] [DecidableEq V]

def isolated (neighbors : V → Finset V) (B : Finset V) : Finset V :=
  Finset.univ.filter (fun x => x ∉ B ∧ neighbors x ⊆ B)

theorem neighbor_capacity (neighbors : V → Finset V)
    (symmetric : ∀ x y, y ∈ neighbors x → x ∈ neighbors y)
    (criterion : ∀ B, (isolated neighbors B).card ≤ 2 * B.card)
    (s : Finset V) : s.card ≤ 2 * (s.biUnion neighbors).card := by
  let N := s.biUnion neighbors
  have hsub : s \ N ⊆ isolated neighbors (N \ s) := by
    intro x hx
    obtain ⟨hxs, hxn⟩ := Finset.mem_sdiff.mp hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp h).2 hxs, ?_⟩
    intro y hy
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hxs, hy⟩, ?_⟩
    intro hys
    exact hxn (Finset.mem_biUnion.mpr ⟨y, hys, symmetric x y hy⟩)
  have left := (Finset.card_le_card hsub).trans (criterion (N \ s))
  have sizesS := Finset.card_sdiff_add_card_inter s N
  have sizesN := Finset.card_sdiff_add_card_inter N s
  rw [Finset.inter_comm N s] at sizesN
  change s.card ≤ 2 * N.card
  omega

theorem slot_assignment (neighbors : V → Finset V)
    (symmetric : ∀ x y, y ∈ neighbors x → x ∈ neighbors y)
    (criterion : ∀ B, (isolated neighbors B).card ≤ 2 * B.card) :
    ∃ f : V → V × Fin 2, Function.Injective f ∧ ∀ x, (f x).1 ∈ neighbors x := by
  let slots := fun x => (neighbors x).product (Finset.univ : Finset (Fin 2))
  have hall (s : Finset V) : s.card ≤ (s.biUnion slots).card := by
    have expand : s.biUnion slots =
        (s.biUnion neighbors).product (Finset.univ : Finset (Fin 2)) := by
      ext a
      simp [slots]
    rw [expand]
    rw [show ((s.biUnion neighbors).product (Finset.univ : Finset (Fin 2))).card =
      (s.biUnion neighbors).card * (Finset.univ : Finset (Fin 2)).card from Finset.card_product _ _]
    simpa [Nat.mul_comm] using neighbor_capacity neighbors symmetric criterion s
  obtain ⟨f, inj, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' slots).mp hall
  exact ⟨f, inj, fun x => (Finset.mem_product.mp (hmem x)).1⟩

theorem bounded_neighbor_map (neighbors : V → Finset V)
    (symmetric : ∀ x y, y ∈ neighbors x → x ∈ neighbors y)
    (criterion : ∀ B, (isolated neighbors B).card ≤ 2 * B.card) :
    ∃ g : V → V, (∀ x, g x ∈ neighbors x) ∧
      ∀ y, (Finset.univ.filter (fun x => g x = y)).card ≤ 2 := by
  obtain ⟨f, inj, adjacent⟩ := slot_assignment neighbors symmetric criterion
  refine ⟨fun x => (f x).1, adjacent, ?_⟩
  intro y
  let fiber := Finset.univ.filter (fun x => (f x).1 = y)
  have htag : Set.InjOn (fun x => (f x).2) (↑fiber : Set V) := by
    intro a ha b hb hab
    exact inj (Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hab)
  change fiber.card ≤ 2
  rw [← Finset.card_image_of_injOn htag]
  exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)

end KS.FactorMap

end

/-! ## ZeroCore -/
section

namespace KS.ZeroCore
open KS.FactorMap

variable {V : Type} [Fintype V] [DecidableEq V]

def score (N : V → Finset V) (S : Finset V) : Int :=
  ((isolated N S).card : Int) - 2 * S.card

structure Optimal (N : V → Finset V) (S : Finset V) : Prop where
  maximum : ∀ T, score N T ≤ score N S
  smallest : ∀ T, score N T = score N S → S.card ≤ T.card

theorem exists_optimal (N : V → Finset V) : ∃ S, Optimal N S := by
  classical
  obtain ⟨U,_,best⟩ := Finset.univ.exists_max_image (score N) Finset.univ_nonempty
  let winners := Finset.univ.filter (fun T => score N T = score N U)
  have uw : U ∈ winners := by simp [winners]
  obtain ⟨S,hs,small⟩ := winners.exists_min_image Finset.card ⟨U,uw⟩
  have hs' := (Finset.mem_filter.mp hs).2
  refine ⟨S,⟨fun T => ?_,fun T ht => ?_⟩⟩
  · rw [hs']
    exact best T (Finset.mem_univ _)
  · apply small T
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.trans hs'⟩

def residual (N : V → Finset V) (S : Finset V) : Finset V :=
  Finset.univ \ (S ∪ isolated N S)

def induced (N : V → Finset V) (R : Finset V) (v : R) : Finset R :=
  Finset.univ.filter (fun u => u.val ∈ N v)

private theorem in_residual {N : V → Finset V} {S : Finset V} {v : V} :
    v ∈ residual N S ↔ v ∉ S ∧ v ∉ isolated N S := by simp [residual]

theorem residual_criterion (N : V → Finset V)
    (symm : ∀ x y, y ∈ N x → x ∈ N y) {S : Finset V} (opt : Optimal N S)
    (B : Finset (residual N S)) :
    (isolated (induced N (residual N S)) B).card ≤ 2*B.card := by
  classical
  let R := residual N S
  let J := isolated (induced N R) B
  let emb : R ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let lift := fun (X : Finset R) => X.map emb
  have inLift {X : Finset R} {v : R} : v.val ∈ lift X ↔ v ∈ X := by
    change emb v ∈ X.map emb ↔ v ∈ X
    simp
  have range {X : Finset R} {x : V} (h : x ∈ lift X) : x ∈ R := by
    rcases Finset.mem_map.mp h with ⟨u,_,rfl⟩
    exact u.property
  have apart : Disjoint (isolated N S) (lift J) :=
    Finset.disjoint_left.mpr fun z hz hj => (in_residual.mp (range hj)).2 hz
  have bound : isolated N S ∪ lift J ⊆ isolated N (S ∪ lift B) := by
    intro z hz
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨_,hs,hn⟩ := Finset.mem_filter.mp hz
      refine ⟨?_,fun y hy => Finset.mem_union_left _ (hn hy)⟩
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact hs h
      · exact (in_residual.mp (range h)).2 hz
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨_,hb,hn⟩ := Finset.mem_filter.mp hu
      change (u.val ∉ S ∪ lift B) ∧ (N u.val ⊆ S ∪ lift B)
      have ur := in_residual.mp u.property
      refine ⟨fun h => (Finset.mem_union.mp h).elim ur.1 (fun x => hb (inLift.mp x)), ?_⟩
      intro y hy
      by_cases ys : y ∈ S
      · exact Finset.mem_union_left _ ys
      · have yz : y ∉ isolated N S := by
          intro bad
          exact ur.1 ((Finset.mem_filter.mp bad).2.2 (symm _ _ hy))
        let v : R := ⟨y,in_residual.mpr ⟨ys,yz⟩⟩
        have hh : v ∈ induced N R u := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩
        exact Finset.mem_union_right _ (inLift.mpr (hn hh))
  have h := Finset.card_le_card bound
  rw [Finset.card_union_of_disjoint apart] at h
  have cnt : ∀ X : Finset R, (lift X).card = X.card := fun X => Finset.card_map _ (s := X)
  rw [cnt J] at h
  have comparison := opt.maximum (S ∪ lift B)
  have add := Finset.card_union_le S (lift B)
  rw [cnt B] at add
  unfold score at comparison
  change J.card ≤ _
  omega

theorem restore_touches (N : V → Finset V) (symm : ∀ x y, y ∈ N x → x ∈ N y)
    {S T : Finset V} (opt : Optimal N S) (inside : T ⊆ S) (nonempty : T.Nonempty) :
    2*T.card < ((isolated N S) ∩ T.biUnion N).card := by
  classical
  let Z := isolated N S
  let J := Z ∩ T.biUnion N
  have retained : Z \ J ⊆ isolated N (S \ T) := by
    intro z hz
    obtain ⟨hZ,hJ⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨_,outside,hn⟩ := Finset.mem_filter.mp hZ
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,fun h => outside (Finset.mem_sdiff.mp h).1,?_⟩
    intro v hv
    apply Finset.mem_sdiff.mpr
    refine ⟨hn hv,fun vt => hJ (Finset.mem_inter.mpr ⟨hZ,?_⟩)⟩
    exact Finset.mem_biUnion.mpr ⟨v,vt,symm _ _ hv⟩
  have keep := Finset.card_le_card retained
  have hj : J ⊆ Z := Finset.inter_subset_left
  have hsplit := Finset.card_sdiff_add_card_eq_card hj
  have splitS := Finset.card_sdiff_add_card_eq_card inside
  have pos := Finset.card_pos.mpr nonempty
  have cmp := opt.maximum (S \ T)
  have strict : score N (S \ T) < score N S := by
    apply lt_of_le_of_ne cmp
    intro eq
    have := opt.smallest _ eq
    omega
  unfold score at strict
  change 2*T.card < J.card
  dsimp [Z] at keep hsplit
  omega

theorem deleted_vertex_touches_three (N : V → Finset V)
    (symm : ∀ x y, y ∈ N x → x ∈ N y) {S : Finset V} (opt : Optimal N S)
    {x : V} (hx : x ∈ S) : 3 ≤ ((isolated N S) ∩ N x).card := by
  have h := restore_touches N symm (T := {x}) opt (Finset.singleton_subset_iff.mpr hx)
    (Finset.singleton_nonempty x)
  simp at h
  omega

end KS.ZeroCore

end

/-! ## ZeroPacking -/
section

namespace KS.ZeroPacking

inductive Block (V : Type) where
  | edge (x y : V)
  | path (x y z : V)

def Block.vertices : Block V → List V
  | .edge x y => [x,y]
  | .path x y z => [x,y,z]

def Block.supported (g : V → V → Prop) : Block V → Prop
  | .edge x y => g x y
  | .path x y z => g x y ∧ g y z

def Independent (g : V → V → Prop) (s : V → Bool) : Prop :=
  ∀ x y, g x y → s x = true → s y = false

def Block.bits (s : V → Bool) (b : Block V) := b.vertices.map s

def Block.localChoices : Block V → List (List Bool)
  | .edge _ _ => [[false,false],[true,false],[false,true]]
  | .path _ _ _ => [[false,false,false],[false,false,true],[false,true,false],
      [true,false,false],[true,false,true]]

theorem Block.bits_allowed (b : Block V) (g : V → V → Prop) (s : V → Bool)
    (hs : Independent g s) (hb : b.supported g) : b.bits s ∈ b.localChoices := by
  cases b with
  | edge x y =>
    have h := hs x y hb
    cases hx : s x <;> cases hy : s y <;> simp_all [bits,vertices,localChoices]
  | path x y z =>
    have h₁ := hs x y hb.1
    have h₂ := hs y z hb.2
    cases hx : s x <;> cases hy : s y <;> cases hz : s z <;>
      simp_all [bits,vertices,localChoices]

def code (bs : List (Block V)) (s : V → Bool) := bs.map (Block.bits s)

def allCodes : List (Block V) → List (List (List Bool))
  | [] => [[]]
  | b :: bs => b.localChoices.flatMap (fun localBits => (allCodes bs).map (List.cons localBits))

theorem code_allowed (bs : List (Block V)) (g : V → V → Prop) (s : V → Bool)
    (hi : Independent g s) (hs : ∀ b ∈ bs, b.supported g) :
    code bs s ∈ allCodes bs := by
  induction bs with
  | nil => simp [code,allCodes]
  | cons b bs ih =>
    apply List.mem_flatMap_of_mem (b.bits_allowed g s hi (hs b (by simp)))
    apply List.mem_map.mpr
    exact ⟨code bs s, ih (fun c hc => hs c (by simp [hc])), rfl⟩

theorem code_injective (bs : List (Block V))
    (covers : ∀ i, ∃ b ∈ bs, i ∈ b.vertices)
    (s t : V → Bool) (same : code bs s = code bs t) : s = t := by
  funext i
  obtain ⟨b,hb,hi⟩ := covers i
  have h := List.map_inj_left.mp same b hb
  exact List.map_inj_left.mp h i hi

def edges : List (Block V) → Nat
  | [] => 0
  | .edge _ _ :: bs => edges bs + 1
  | .path _ _ _ :: bs => edges bs

def paths : List (Block V) → Nat
  | [] => 0
  | .edge _ _ :: bs => paths bs
  | .path _ _ _ :: bs => paths bs + 1

theorem count_codes (bs : List (Block V)) :
    (allCodes bs).length = 3^(edges bs) * 5^(paths bs) := by
  induction bs with
  | nil => simp [allCodes,edges,paths]
  | cons b bs ih =>
    cases b with
    | edge x y =>
      simp [allCodes, Block.localChoices, paths, edges, ih, Nat.pow_succ]
      rw [Nat.mul_right_comm (3^edges bs) 3]
      omega
    | path x y z =>
      simp [allCodes, Block.localChoices, paths, edges, ih, Nat.pow_succ]
      rw [←Nat.mul_assoc]
      omega

theorem independent_count (bs : List (Block V)) (g : V → V → Prop)
    (covers : ∀ i, ∃ b ∈ bs, i ∈ b.vertices)
    (supported : ∀ b ∈ bs, b.supported g)
    (sets : List (V → Bool)) (unique : sets.Nodup)
    (independent : ∀ s ∈ sets, Independent g s) :
    sets.length ≤ 3^(edges bs) * 5^(paths bs) := by
  have uniqueCodes : (sets.map (code bs)).Nodup :=
    List.Pairwise.map (code bs) (fun s t h eq => h (code_injective bs covers s t eq)) unique
  have sub : sets.map (code bs) ⊆ allCodes bs := by
    intro c hc
    obtain ⟨s,hmem,rfl⟩ := List.mem_map.mp hc
    exact code_allowed bs g s (independent s hmem) supported
  simpa [count_codes] using uniqueCodes.length_le_of_subset sub

def H (r : Nat) : Nat :=
  if r % 2 = 0 then 3^(r/2) else 5*3^((r-3)/2)

private theorem H_six (r : Nat) (hr : r ≠ 1) : H (r+6) = H r * 27 := by
  have same : (r+6)%2 = r%2 := by omega
  by_cases even : r%2=0
  · simp only [H,same,even,if_true]
    rw [show (r+6)/2=r/2+3 by omega, Nat.pow_add]
  · simp only [H,same,even,if_false]
    rw [show (r+6-3)/2=(r-3)/2+3 by omega, Nat.pow_add]
    ac_rfl

theorem packing_cap (e t : Nat) : 3^e * 5^t ≤ H (2*e + 3*t) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    match t with
    | 0 =>
      have hm : (2*e)%2=0 := by omega
      have hd : (2*e)/2=e := by omega
      simp [H,hm,hd]
    | 1 =>
      simp [H, Nat.mul_comm]
    | t+2 =>
      have h := ih t (by omega)
      rw [show 2*e + 3*(t+2) = (2*e+3*t)+6 by omega,
          H_six _ (by omega), Nat.pow_add, ←Nat.mul_assoc]
      exact Nat.mul_le_mul h (by decide)

theorem residual_count (r : Nat) (bs : List (Block V)) (g : V → V → Prop)
    (size : r = 2 * edges bs + 3 * paths bs)
    (covers : ∀ i, ∃ b ∈ bs, i ∈ b.vertices) (supported : ∀ b ∈ bs, b.supported g)
    (sets : List (V → Bool)) (unique : sets.Nodup)
    (independent : ∀ s ∈ sets, Independent g s) : sets.length ≤ H r := by
  rw [size]
  exact Nat.le_trans (independent_count bs g covers supported sets unique independent) (packing_cap _ _)

end KS.ZeroPacking

end

/-! ## FactorCover -/
section

namespace KS.FactorCover

open KS.ZeroPacking

variable {V : Type} [DecidableEq V]

def adjacent (f : V → V) (x y : V) : Prop := f x = y ∨ f y = x

def TwoToOne (f : V → V) : Prop :=
  ∀ x u v, f u = f x → f v = f x → x = u ∨ x = v ∨ u = v

def vertices (bs : List (Block V)) : List V := bs.flatMap Block.vertices

def supported (f : V → V) (bs : List (Block V)) : Prop :=
  ∀ b ∈ bs, b.supported (adjacent f)

private def points (f : V → V) : Block V → Nat
  | .edge _ _ => 4
  | .path a b c => if f a = b ∧ f c = b then 7 else 6

private def score (f : V → V) : List (Block V) → Nat
  | [] => 0
  | b::bs => points f b + score f bs

private theorem score_perm (f : V → V) {bs cs : List (Block V)} (h : bs.Perm cs) :
    score f bs = score f cs := by
  induction h with
  | nil => rfl
  | cons _ _ h => simp only [score,h]
  | swap => simp only [score]; omega
  | trans _ _ a b => exact a.trans b

private theorem score_bound (f : V → V) (bs : List (Block V)) :
    score f bs ≤ 3*(vertices bs).length := by
  induction bs with
  | nil => simp [score,vertices]
  | cons b bs ih =>
    cases b <;> simp only [score,points,vertices,List.flatMap_cons,Block.vertices,
      List.length_append,List.length_cons,List.length_nil] at * <;> (try split) <;> omega

private theorem supported_cons :
    supported f (b :: bs) ↔ b.supported (adjacent f) ∧ supported f bs := by
  simp [supported]

private theorem grow_at (f : V → V) (hin : TwoToOne f) (x : V)
    (b : Block V) (bs : List (Block V))
    (uniq : (vertices (b::bs)).Nodup) (sup : supported f (b::bs))
    (free : x ∉ vertices (b::bs)) (hit : f x ∈ b.vertices) :
    ∃ cs : List (Block V), (vertices cs).Nodup ∧ supported f cs ∧
      score f (b::bs) < score f cs := by
  obtain ⟨hb,hr⟩ := supported_cons.mp sup
  cases b with
  | edge a c =>
    simp [vertices,Block.vertices,List.nodup_cons] at uniq free
    simp [Block.vertices] at hit
    change adjacent f a c at hb
    rcases hit with ha | hc
    · refine ⟨.path x a c :: bs, ?_, ?_, ?_⟩
      · simp [vertices,Block.vertices,List.nodup_cons]; grind
      · exact supported_cons.mpr ⟨⟨Or.inl ha,hb⟩,hr⟩
      · simp only [score,points]; split <;> omega
    · refine ⟨.path a c x :: bs, ?_, ?_, ?_⟩
      · simp [vertices,Block.vertices,List.nodup_cons]; grind
      · exact supported_cons.mpr ⟨⟨hb,Or.inr hc⟩,hr⟩
      · simp only [score,points]; split <;> omega
  | path a c d =>
    simp [vertices,Block.vertices,List.nodup_cons] at uniq free
    simp [Block.vertices] at hit
    change adjacent f a c ∧ adjacent f c d at hb
    rcases hit with ha | hc | hd
    · refine ⟨.edge x a :: .edge c d :: bs, ?_, ?_, ?_⟩
      · simp [vertices,Block.vertices,List.nodup_cons]; grind
      · exact supported_cons.mpr ⟨Or.inl ha,supported_cons.mpr ⟨hb.2,hr⟩⟩
      · simp only [score,points]; split <;> omega
    · by_cases ac : f a = c
      · have dc : f d ≠ c := by
          intro h
          have := hin x a d (ac.trans hc.symm) (h.trans hc.symm)
          grind
        refine ⟨.path a c x :: bs, ?_, ?_, ?_⟩
        · simp [vertices,Block.vertices,List.nodup_cons]; grind
        · exact supported_cons.mpr ⟨⟨hb.1, Or.inr hc⟩,hr⟩
        · simp [score,points,ac,dc,hc]
      · have dc : f d = c := by
          rcases hb with ⟨h₁,h₂⟩
          unfold adjacent at h₁ h₂
          grind
        refine ⟨.path x c d :: bs, ?_, ?_, ?_⟩
        · simp [vertices,Block.vertices,List.nodup_cons]; grind
        · exact supported_cons.mpr ⟨⟨Or.inl hc,hb.2⟩,hr⟩
        · simp [score,points,ac,dc,hc]
    · refine ⟨.edge a c :: .edge d x :: bs, ?_, ?_, ?_⟩
      · simp [vertices,Block.vertices,List.nodup_cons]; grind
      · exact supported_cons.mpr ⟨hb.1,supported_cons.mpr ⟨Or.inr hd,hr⟩⟩
      · simp only [score,points]; split <;> omega

private theorem bounded_max (P : Nat → Prop) (bound n : Nat) (hn : P n)
    (upper : ∀ j, P j → j ≤ bound) : ∃ m, P m ∧ ∀ j, P j → j ≤ m := by
  classical
  by_cases h : ∃ j, P j ∧ n < j
  · obtain ⟨j,hj,gt⟩ := h
    exact bounded_max P bound j hj upper
  · exact ⟨n,hn,fun j hj => Nat.le_of_not_gt (fun bigger => h ⟨j,hj,bigger⟩)⟩
termination_by bound-n
decreasing_by have := upper j hj; omega

theorem factor_exists (vs : List V) (all : ∀ v, v ∈ vs)
    (f : V → V) (different : ∀ v, f v ≠ v) (hin : TwoToOne f) :
    ∃ bs : List (Block V), (vertices bs).Nodup ∧ supported f bs ∧
      ∀ v, v ∈ vertices bs := by
  classical
  let P := fun n => ∃ bs : List (Block V),
    (vertices bs).Nodup ∧ supported f bs ∧ score f bs = n
  have zero : P 0 := ⟨[],by simp [vertices],by simp [supported],rfl⟩
  have upper (n : Nat) (hn : P n) : n ≤ 3*vs.length := by
    obtain ⟨bs,hb,_,rfl⟩ := hn
    have h := hb.length_le_of_subset (fun x _ => all x)
    exact Nat.le_trans (score_bound f bs) (Nat.mul_le_mul_left 3 h)
  obtain ⟨max,⟨bs,uniq,sup,rfl⟩,best⟩ := bounded_max P _ 0 zero upper
  refine ⟨bs,uniq,sup,fun x => ?_⟩
  apply Classical.byContradiction
  intro free
  by_cases has : f x ∈ vertices bs
  · obtain ⟨b,hb,hit⟩ := List.mem_flatMap.mp has
    obtain ⟨front,back,eq⟩ := List.append_of_mem hb
    let rest := front++back
    have perm : bs.Perm (b::rest) := by rw [eq]; exact List.perm_middle
    have pv := List.Perm.flatMap_right Block.vertices perm
    have s : supported f (b::rest) := fun d hd => sup _ (perm.mem_iff.mpr hd)
    obtain ⟨cs,cu,cv,cg⟩ := grow_at f hin x b rest (pv.nodup uniq) s
      (fun hx => free (pv.mem_iff.mpr hx)) hit
    have hmax := best _ ⟨cs,cu,cv,rfl⟩
    rw [←score_perm f perm] at cg
    omega
  · let cs : List (Block V) := .edge x (f x) :: bs
    have cu : (vertices cs).Nodup := by
      have ne := Ne.symm (different x)
      simpa [cs,vertices,Block.vertices,List.nodup_cons] using
        (show (x ≠ f x ∧ x ∉ vertices bs) ∧ f x ∉ vertices bs ∧ (vertices bs).Nodup from
          ⟨⟨ne, free⟩, has, uniq⟩)
    have cv : supported f cs := supported_cons.mpr ⟨Or.inl rfl,sup⟩
    have hmax := best _ ⟨cs,cu,cv,rfl⟩
    simp [cs,score,points] at hmax <;> omega

end KS.FactorCover

namespace KS.FactorCover

open KS.ZeroPacking
variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem length_vertices (bs : List (Block V)) :
    (vertices bs).length = 2 * edges bs + 3 * paths bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp only [vertices,List.flatMap_cons,List.length_append,Block.vertices,
      List.length_cons,List.length_nil,edges,paths] at * <;> omega

theorem isolated_factor (neighbors : V → Finset V)
    (symmetric : ∀ x y, y ∈ neighbors x → x ∈ neighbors y)
    (loopless : ∀ x, x ∉ neighbors x)
    (criterion : ∀ B, (KS.FactorMap.isolated neighbors B).card ≤ 2*B.card) :
    ∃ bs : List (Block V), (vertices bs).Nodup ∧
      Fintype.card V = 2*edges bs+3*paths bs ∧
      (∀ x, ∃ b ∈ bs, x ∈ b.vertices) ∧
      ∀ b ∈ bs, b.supported (fun x y => y ∈ neighbors x) := by
  classical
  obtain ⟨f,near,cap⟩ := KS.FactorMap.bounded_neighbor_map neighbors symmetric criterion
  have different (v : V) : f v ≠ v := by
    intro eq
    have h := near v
    rw [eq] at h
    exact loopless v h
  have hin : TwoToOne f := by
    intro x u v hu hv
    by_contra bad
    push Not at bad
    have sub : ({x,u,v} : Finset V) ⊆ Finset.univ.filter (fun t => f t = f x) := by
      intro w hw
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> simp_all
    have hcard := (Finset.card_le_card sub).trans (cap (f x))
    simp [bad.1, bad.2.1,bad.2.2] at hcard
  obtain ⟨bs,uniq,sup,covers⟩ := factor_exists (Finset.univ : Finset V).toList
    (by simp) f different hin
  have size₁ := uniq.length_le_of_subset
    (show vertices bs ⊆ (Finset.univ : Finset V).toList from fun x _ => by simp)
  have size₂ := (Finset.univ : Finset V).nodup_toList.length_le_of_subset
    (show (Finset.univ : Finset V).toList ⊆ vertices bs from fun x _ => covers x)
  have size : (vertices bs).length = Fintype.card V := by
    simpa using Nat.le_antisymm size₁ size₂
  refine ⟨bs,uniq,size.symm.trans (length_vertices bs),
    fun x => List.mem_flatMap.mp (covers x), ?_⟩
  have edge (x y : V) : adjacent f x y → y ∈ neighbors x := by
    rintro (eq | eq)
    · exact eq ▸ near x
    · exact symmetric _ _ (eq ▸ near y)
  intro b hb
  have hs := sup b hb
  cases b with
  | edge a c => exact edge a c hs
  | path a c d => exact ⟨edge _ _ hs.1,edge _ _ hs.2⟩

theorem independent_cap_of_isolated (neighbors : V → Finset V)
    (symmetric : ∀ x y, y ∈ neighbors x → x ∈ neighbors y)
    (loopless : ∀ x, x ∉ neighbors x)
    (criterion : ∀ B, (KS.FactorMap.isolated neighbors B).card ≤ 2*B.card)
    (sets : List (V → Bool)) (unique : sets.Nodup)
    (independent : ∀ s ∈ sets, Independent (fun x y => y ∈ neighbors x) s) :
    sets.length ≤ H (Fintype.card V) := by
  obtain ⟨bs,_,size,covers,sup⟩ := isolated_factor neighbors symmetric loopless criterion
  exact residual_count _ bs _ size covers sup sets unique independent

end KS.FactorCover

end

/-! ## ResidualBridge -/
section

namespace KS.ResidualBridge
open KS.PrefixMass KS.ZeroCore KS.FactorMap KS.ZeroPacking

variable {V A : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem recover_choice {av s : List V} (distinct : av.Nodup) (hs : s ∈ choices av) :
    av.filter (fun x => decide (x ∈ s)) = s := by
  induction av generalizing s with
  | nil => simp [choices] at hs; simp [hs]
  | cons v vs ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp distinct
    simp only [choices,List.mem_append,List.mem_map] at hs
    rcases hs with old | ⟨tail,h,rfl⟩
    · have n : v ∉ s := fun hv => fresh ((sublist_of_choice old).mem hv)
      simp [n,ih unique old]
    · simp only [List.filter_cons, List.mem_cons, true_or, decide_true, ↓reduceIte,
        List.cons.injEq,true_and]
      have same : vs.filter (fun x => decide (x ∈ v::tail)) = vs.filter (fun x => decide (x ∈ tail)) := by
        apply List.filter_congr
        intro x hx
        have ne : x ≠ v := fun eq => fresh (eq ▸ hx)
        simp [ne]
      simpa only [List.mem_cons] using same.trans (ih unique h)

omit [Fintype V] [DecidableEq V] in
private theorem choices_nodup {av : List V} (distinct : av.Nodup) : (choices av).Nodup := by
  induction av with
  | nil => simp [choices]
  | cons v vs ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp distinct
    rw [choices,List.nodup_append]
    refine ⟨ih unique, List.Nodup.map (fun {_ _} eq => (List.cons.inj eq).2) (ih unique), ?_⟩
    intro s hs t ht eq
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
    subst s
    exact fresh ((sublist_of_choice hs).mem (by simp))

theorem actual_residual_bound (g : KS.PrefixMass.Graph V A) (N : V → Finset V)
    (symm : ∀ x y, y ∈ N x → x ∈ N y) (loopless : ∀ x, x ∉ N x)
    {S : Finset V} (opt : Optimal N S) (rs : List V) (distinct : rs.Nodup)
    (listed : rs.toFinset = residual N S)
    (edges : ∀ x ∈ rs, ∀ y ∈ rs, y ∈ N x → g.rules.conflict x y) :
    KS.GraphRank.residualCount g rs ≤ H rs.length := by
  classical
  let R := residual N S
  let M := induced N R
  let ok := fun s : List V => ∀ i ∈ s, ∀ j ∈ s, ¬g.rules.conflict i j
  let keep := (choices rs).filter (fun s => decide (ok s))
  let label := fun (s : List V) (u : R) => decide (u.val ∈ s)
  have ofkeep {s : List V} (h : s ∈ keep) : s ∈ choices rs := (List.mem_filter.mp h).1
  have range {x : V} (hx : x ∈ rs) : x ∈ R := by
    change x ∈ residual N S
    rw [←listed]; simpa using hx
  have inj : Set.InjOn label (↑keep.toFinset : Set (List V)) := by
    intro s hs t ht eq
    have hs' : s ∈ keep := by simpa using hs
    have ht' : t ∈ keep := by simpa using ht
    rw [←recover_choice distinct (ofkeep hs'),←recover_choice distinct (ofkeep ht')]
    apply List.filter_congr
    intro x hx
    exact congrFun eq ⟨x,range hx⟩
  have uniq : (keep.map label).Nodup :=
    List.Nodup.map_on (by
      intro s hs t ht eq; exact inj (by simpa using hs) (by simpa using ht) eq) ((choices_nodup distinct).filter _)
  have result := KS.FactorCover.independent_cap_of_isolated M
    (fun x y h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,symm _ _ (Finset.mem_filter.mp h).2⟩)
    (fun x h => loopless _ (Finset.mem_filter.mp h).2) (residual_criterion N symm opt)
    (keep.map label) uniq (by
      intro f hf x y near used
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hf
      have good : ok s := of_decide_eq_true (List.mem_filter.mp hs).2
      have sub := sublist_of_choice (ofkeep hs)
      have xs : x.val ∈ s := of_decide_eq_true used
      apply decide_eq_false
      intro ys
      exact good _ xs _ ys (edges _ (sub.mem xs) _ (sub.mem ys) (Finset.mem_filter.mp near).2))
  have count : KS.GraphRank.residualCount g rs = keep.length := by
    exact KS.GraphRank.residualCount_filter g rs (fun s => decide (ok s)) (fun s => by simp [ok])
  have size : Fintype.card R = rs.length := by
    rw [Fintype.card_coe,show R = rs.toFinset from listed.symm,List.toFinset_card_of_nodup distinct]
  rw [count]
  simpa [size] using result

end KS.ResidualBridge

end

/-! ## Escape -/
section

namespace KS.Escape
open KS.ZeroPacking (H)

private theorem H_pos (r : Nat) : 0 < H r := by
  unfold H
  split
  · exact Nat.pow_pos (by decide)
  · exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

theorem packing_fifth (r : Nat) (notOne : r ≠ 1) :
    H r ^ 5 ≤ 2^(4*r) := by
  have edge (q : Nat) : (3^q)^5 ≤ (2:Nat)^(8*q) := by
    rw [← Nat.pow_mul, Nat.mul_comm q 5, Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) q
  unfold H
  split
  next even =>
    rw [show 4*r=8*(r/2) by omega]
    exact edge _
  next odd =>
    have hr : 3 ≤ r := by omega
    let q := (r-3)/2
    have rep : r=2*q+3 := by dsimp [q]; omega
    change (5*3^q)^5 ≤ _
    rw [Nat.mul_pow, show 4*r=12+8*q by omega, Nat.pow_add]
    exact Nat.mul_le_mul (by decide) (edge q)

private theorem H_width {r : Nat} (notOne : r ≠ 1) : 5 * (H r).log2 ≤ 4*r := by
  have h : 2^(H r).log2 ≤ H r := (Nat.le_log2 (Nat.ne_of_gt (H_pos r))).mp (by omega)
  have p := (Nat.pow_le_pow_left h 5).trans (packing_fifth r notOne)
  rw [←Nat.pow_mul,Nat.mul_comm (H r).log2] at p
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp p

private theorem log_width (r j t : Nat) {F : Nat} (factor : F ≤ 2^(j+2)) :
    (H r*F^t+1).log2 ≤ (H r).log2 + 1 + (j+2)*t := by
  have hH := Nat.lt_log2_self (n := H r)
  have hF := Nat.pow_le_pow_left factor t
  rw [←Nat.pow_mul] at hF
  have := Nat.mul_lt_mul_of_pos_right hH (Nat.two_pow_pos ((j+2)*t))
  have htotal := (Nat.mul_le_mul_left (H r) hF).trans_lt this
  rw [←Nat.pow_add] at htotal
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((Nat.log2_self_le (by omega)).trans (Nat.succ_le_iff.mpr htotal))

private def criterion (r c n : Nat) : Prop :=
  (4*r + 5 + 15*n) * 2^c ≤ 5*2^(r+n)

private theorem first_exists (r c : Nat) : ∃ n, 2 ≤ n ∧ criterion r c n := by
  let n := 2*c+r+8
  refine ⟨n,by dsimp [n]; omega,?_⟩
  have big : c+2*r+4 < 2^(c+2*r+4) := Nat.lt_pow_self (by decide)
  have lin : 4*r+5+15*n ≤ 5*16*2^(c+2*r+4) := by dsimp [n]; omega
  unfold criterion
  have he : r+n=c+(c+2*r+4)+4 := by dsimp [n]; omega
  rw [he,Nat.pow_add,Nat.pow_add]
  calc
    _ ≤ (5*16*2^(c+2*r+4))*2^c := Nat.mul_le_mul_right _ lin
    _ = _ := by ring

private theorem diagonal (r c n : Nat) (hn : 2 ≤ n) (base : criterion r c n)
    (j : Nat) : (4*r+5 + 5*(j+3)*(n+j)) * 2^c ≤ 5*2^(r+(n+j)) := by
  induction j with
  | zero => simpa [criterion] using base
  | succ j ih =>
    have a : (j+4)*(n+j+1) ≤ 2*((j+3)*(n+j)) := by
      grind only
    have scale := Nat.mul_le_mul_right (2^c)
      (show 4*r+5+5*((j+4)*(n+j+1)) ≤ 2*(4*r+5+5*((j+3)*(n+j))) by omega)
    have ih' := Nat.mul_le_mul_left 2 ih
    rw [show r+(n+(j+1))=(r+(n+j))+1 by omega, Nat.pow_succ]
    change _ ≤ _
    calc
      _ = (4*r+5+5*((j+4)*(n+j+1)))*2^c := by ring
      _ ≤ _ := scale
      _ = 2*((4*r+5+5*(j+3)*(n+j))*2^c) := by ring
      _ ≤ _ := ih'
      _ = _ := by ring

def countsPossible (r c : Nat) (gs : List Nat) : Prop :=
  ∀ j, 1 ≤ j → ∀ t, t ≤ (gs.filter (· ≤ j)).length →
    2^(r+t) < (H r * (if j=1 then 6 else 2^(j+2))^t + 1).log2 * 2^c

private theorem coarse {gs : List Nat} {r c : Nat} (ne : r≠1)
    (counts : countsPossible r c gs) {j t : Nat} (positive : 1≤ j)
    (allowed : t ≤ (gs.filter (· ≤ j)).length) :
    5*2^(r+t) < (4*r+5+5*(j+2)*t)*2^c := by
  have F : (if j=1 then 6 else 2^(j+2)) ≤ 2^(j+2) := by
    split
    next h => subst j; decide
    next => omega
  have hi := log_width r j t F
  have rank := H_width ne
  have lo := counts j positive t allowed
  have cap := Nat.mul_le_mul_right (2^c) (show
    5*(H r * (if j=1 then 6 else 2^(j+2))^t + 1).log2 ≤ 4*r+5+5*((j+2)*t) by omega)
  have := Nat.mul_lt_mul_of_pos_left lo (by decide : 0 < 5)
  calc
    _ < _ := this
    _ = _ := Nat.mul_assoc .. |>.symm
    _ ≤ _ := cap
    _ = _ := by ring

private theorem count_limit {r c n : Nat} {gs : List Nat}
    (ne : r ≠ 1) (counts : countsPossible r c gs) (base : criterion r c n)
    (hn : 2 ≤ n) (j : Nat) (positive : 1 ≤ j) :
    (gs.filter (· ≤ j)).length ≤ n+j-2 := by
  obtain ⟨i, rfl⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
  by_contra bad
  have a := coarse ne counts (j := i+1) (t := n+i) (by omega) (by omega)
  have b := diagonal r c n hn base i
  rw [show i+1+2=i+3 by omega] at a
  omega

private theorem mass_to_ratio {gs : List Nat} {r c k : Nat}
    (mass : 2^c * 2^gs.sum ≤ H r * (gs.map (fun w => 2^w+1)).prod)
    (envelope : 3 * 2^k * (gs.map (fun w => 2^w+1)).prod ≤ 5*3^k*2^gs.sum) :
    3*2^(c+k) ≤ H r * 3^k * 5 := by
  apply (Nat.mul_le_mul_right_iff (Nat.two_pow_pos gs.sum)).mp
  calc
    3*2^(c+k)*2^gs.sum = (3*2^k)*(2^c*2^gs.sum) := by rw [Nat.pow_add]; ring
    _ ≤ (3*2^k)*(H r*(gs.map (fun w => 2^w+1)).prod) := Nat.mul_le_mul_left _ mass
    _ = H r*(3*2^k*(gs.map (fun w => 2^w+1)).prod) := by ring
    _ ≤ H r*(5*3^k*2^gs.sum) := Nat.mul_le_mul_left _ envelope
    _ = _ := by ring

private theorem linear_cost {r c k : Nat} (ne : r ≠ 1)
    (ratio : 3*2^(c+k) ≤ H r * 3^k * 5) : 20*c ≤ 16*r + 12*k + 15 := by
  have a := Nat.pow_le_pow_left (packing_fifth r ne) 4
  simp only [← Nat.pow_mul] at a
  have a' : H r ^20 ≤ 2^(16*r) := by
    simpa only [show 4*r*4=16*r by omega] using a
  have b := Nat.pow_le_pow_left (by decide : (3:Nat)^20 ≤ 2^32) k
  simp only [←Nat.pow_mul] at b
  have d : (5:Nat)^20 ≤ 3^20*2^15 := by decide
  have upper := Nat.mul_le_mul (Nat.mul_le_mul a' b) d
  have low := Nat.pow_le_pow_left ratio 20
  simp only [Nat.mul_pow, ←Nat.pow_mul] at low
  rw [Nat.mul_comm k 20] at low
  have cost : 2^((c+k)*20) ≤ 2^(16*r+32*k+15) := by
    apply (Nat.mul_le_mul_left_iff (by decide : 0 < 3^20)).mp
    calc
      _ ≤ _ := low
      _ ≤ _ := upper
      _ = _ := by rw [Nat.pow_add,Nat.pow_add]; ring
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp cost
  omega

private theorem escape_power {x y c z pad : Nat} (step : 2^x < y*2^c)
    (bound : z+20*c ≤ 20*x+pad) : 2^z < 2^pad * y^20 := by
  have low := Nat.pow_lt_pow_left step (by decide : 20 ≠ 0)
  simp only [Nat.mul_pow,←Nat.pow_mul] at low
  apply (Nat.mul_lt_mul_right (Nat.two_pow_pos (20*c))).mp
  calc
    2^z * 2^(20*c) = 2^(z+20*c) := (Nat.pow_add ..).symm
    _ ≤ 2^(20*x+pad) := Nat.pow_le_pow_right (by decide) bound
    _ = 2^pad*2^(x*20) := by rw [Nat.mul_comm 20 x,Nat.add_comm,Nat.pow_add]
    _ < 2^pad*(y^20*2^(c*20)) := Nat.mul_lt_mul_of_pos_left low (Nat.two_pow_pos _)
    _ = _ := by rw [Nat.mul_comm c 20]; ring

private theorem one_from_counts {r c k : Nat} {gs : List Nat} (ne : r≠1)
    (counts : countsPossible r c gs) (linear : 20*c ≤ 16*r+12*k+15) (one : k=1) :
    2^(4*r) < 2^27*(1+r)^20 := by
  have zero := counts 1 (by decide) 0 (by omega)
  simp only [Nat.add_zero, Nat.pow_zero, Nat.mul_one] at zero
  have width := log_width r 1 0 (F := 6) (by decide)
  simp only [Nat.pow_zero,Nat.mul_one,Nat.mul_zero,Nat.add_zero] at width
  have h := H_width ne
  apply escape_power (x := r) (c := c) _ (by omega)
  exact zero.trans_le (Nat.mul_le_mul_right _ (by omega))

private theorem many_from_minimal {r c k : Nat} (prev : ¬criterion r c k)
    (linear : 20*c ≤ 16*r+12*k+15) :
    2^(4*(r+2*k)+5) < (2+3*(r+2*k))^20 := by
  have h := Nat.lt_of_not_ge prev
  change 5*2^(r+k) < (4*r+5+15*k)*2^c at h
  have step : 2^(r+k+1) < (2+3*(r+2*k))*2^c := by
    grind only
  simpa using escape_power (z := 4*(r+2*k)+5) (pad := 0) step (by omega)

private theorem choose_k {r c : Nat} {gs : List Nat}
    (ne : r ≠ 1) (counts : countsPossible r c gs) :
    ∃ k, 1 ≤ k ∧ (∀ j, 1 ≤ j → (gs.filter (fun w => decide (w≤ j))).length ≤ k+j-1) ∧
      (2 ≤ k → ¬criterion r c k) := by
  classical
  let n := Nat.find (first_exists r c)
  have atN : 2 ≤ n ∧ criterion r c n := Nat.find_spec (first_exists r c)
  let k := n-1
  have arith : n=k+1 := by dsimp [k]; omega
  refine ⟨k,by omega,?_,?_⟩
  · intro j hj
    have := count_limit ne counts atN.2 atN.1 j hj
    omega
  · intro hk hk'
    exact (Nat.find_min (first_exists r c) (show k< n by omega)) ⟨hk,hk'⟩

theorem rectangle_from_envelope {gs : List Nat} {r c : Nat} (ne : r ≠ 1)
    (mass : 2^c * 2^gs.sum ≤ H r * (gs.map (fun w => 2^w+1)).prod)
    (counts : countsPossible r c gs)
    (envelope : ∀ k, 1 ≤ k →
      (∀ j, 1 ≤ j → (gs.filter (fun w => decide (w≤ j))).length ≤ k+j-1) →
      3 * 2^k * (gs.map (fun w => 2^w+1)).prod ≤ 5*3^k*2^gs.sum) :
    ∃ k, 1≤ k ∧ k≤15 ∧ r≤31 ∧ c≤26 ∧
      ∀ j, 1≤ j → (gs.filter (fun w => decide (w≤ j))).length ≤ k+j-1 := by
  obtain ⟨k,hk,grades,prev⟩ := choose_k ne counts
  have linear := linear_cost ne (mass_to_ratio mass (envelope k hk grades))
  have bounds := KS.Rectangle.finite_rectangle hk linear (one_from_counts ne counts linear)
    (fun two => many_from_minimal (prev two) linear)
  exact ⟨k,hk,bounds.2.1,bounds.1,bounds.2.2,grades⟩

theorem grade_rectangle {gs : List Nat} {r c : Nat} (ne : r ≠ 1)
    (positive : ∀ w ∈ gs, 1 ≤ w)
    (mass : 2^c * 2^gs.sum ≤ H r * (gs.map (fun w => 2^w+1)).prod)
    (counts : countsPossible r c gs) :
    ∃ k, 1≤ k ∧ k≤15 ∧ r≤31 ∧ c≤26 ∧
      ∀ j, 1≤ j → (gs.filter (fun w => decide (w≤ j))).length ≤ k+j-1 :=
  rectangle_from_envelope ne mass counts
    (fun k _ => KS.GradeProduct.product_of_cumulative gs k positive)

open KS.PrefixMass KS.PortGeometry KS.GraphRank KS.Propagation
open KS.Grades (grade)

theorem graph_rectangle (g : KS.PrefixMass.Graph V A) (p : V → P × Interval) (z : A → P × Interval)
    (u rs : List V) (nd : u.Nodup) (hz : cost g rs=0) (ne : rs.length ≠ 1)
    (as : g.anchors.Pairwise (fun a b => ¬locatedMeet (z a) (z b)))
    (rep : ∀ v a, g.touches v a ↔ locatedMeet (p v) (z a))
    (conflict : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → locatedMeet (p i) (p j) → g.rules.conflict i j)
    {C : Nat} (cap : residualCount g rs ≤ H rs.length)
    (zero : ∀ v ∈ u, g.raw v = 0 → 3 ≤ KS.GradeCounts.degree g v)
    (binade : 2^(C+cost g (u++rs)) ≤ tightMass g (u++rs))
    (viol : 2^(u.length+rs.length) < population (tightMass g (u++rs))*2^C) :
    ∃ k, 1≤ k ∧ k≤15 ∧ rs.length≤31 ∧ C≤26 ∧ ∀ j, 1≤ j →
      ((u.map (grade g)).filter (fun w => decide (w≤ j))).length ≤ k+j-1 := by
  have pos (w) (hw : w ∈ u.map (grade g)) : 1 ≤ w := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    unfold KS.Grades.grade
    by_cases e : g.raw v = 0
    · have h := zero v hv e
      unfold KS.GradeCounts.degree at h
      omega
    · omega
  have mass := KS.Grades.product_bound g p z u rs nd hz as rep conflict cap binade
  apply grade_rectangle ne pos (by simpa [List.map_map, Function.comp_def] using mass)
  intro j hj t ht
  exact KS.GradeCounts.all_grade_counts g u rs hz cap zero viol j hj t ht

open KS.ZeroCore KS.FactorMap

private theorem number_of_embedding [Fintype U] (g : KS.PrefixMass.Graph V A) (x : V)
    (f : U ↪ A) (lands : ∀ i, f i ∈ g.anchors ∧ g.touches x (f i)) :
    Fintype.card U ≤ KS.GradeCounts.degree g x := by
  classical
  let hits := g.anchors.filter (fun a => decide (g.touches x a))
  have inc : Finset.univ.map f ⊆ hits.toFinset := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨(lands i).1,decide_eq_true (lands i).2⟩)
  have cap := (Finset.card_le_card inc).trans hits.toFinset_card_le
  simp only [Finset.card_map,Finset.card_univ] at cap
  unfold KS.GradeCounts.degree
  have eq (xs : List A) : (xs.filter (fun a => decide (g.touches x a))).length =
      number (g.touches x) xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih => by_cases yes : g.touches x a <;> simp [number,yes,ih,Nat.add_comm]
  exact cap.trans_eq (eq g.anchors)

theorem optimized_inputs {V A : Type} [Fintype V] [DecidableEq V]
    (g : KS.PrefixMass.Graph V A) (N : V → Finset V)
    (symm : ∀ x y, y ∈ N x → x ∈ N y) (loopless : ∀ x, x ∉ N x)
    {S : Finset V} (opt : Optimal N S) (u rs : List V)
    (distinct : rs.Nodup) (listed : rs.toFinset = residual N S)
    (edges : ∀ x ∈ rs, ∀ y ∈ rs, y ∈ N x → g.rules.conflict x y)
    (source : ∀ v ∈ u, g.raw v = 0 → v ∈ S)
    (anchors : ∀ x ∈ S, ∃ label : ↥(isolated N S ∩ N x) ↪ A,
      ∀ a, label a ∈ g.anchors ∧ g.touches x (label a)) :
    rs.length ≠ 1 ∧ residualCount g rs ≤ H rs.length ∧
      ∀ v ∈ u, g.raw v = 0 → 3 ≤ KS.GradeCounts.degree g v := by
  classical
  let R := residual N S
  let M := induced N R
  have criterion := residual_criterion N symm opt
  obtain ⟨bs,_,hsize,_,_⟩ := KS.FactorCover.isolated_factor M
    (fun x y h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,symm _ _ (Finset.mem_filter.mp h).2⟩)
    (fun x h => loopless _ (Finset.mem_filter.mp h).2) criterion
  have size : Fintype.card R = rs.length := by
    rw [Fintype.card_coe,show R = rs.toFinset from listed.symm,List.toFinset_card_of_nodup distinct]
  have ne : rs.length ≠ 1 := by rw [←size,hsize]; omega
  refine ⟨ne,KS.ResidualBridge.actual_residual_bound g N symm loopless opt rs distinct listed edges,?_⟩
  intro v hv isZero
  have inS := source v hv isZero
  obtain ⟨f,hf⟩ := anchors v inS
  have big := deleted_vertex_touches_three N symm opt inS
  have pay := number_of_embedding g v f hf
  exact big.trans (by simpa only [Fintype.card_coe] using pay)

end KS.Escape

end

/-! ## OrdinarySplit -/
section

namespace KS.OrdinarySplit
open KS.PrefixMass KS.GraphRank KS.DeletionLinks KS.FactorMap KS.ZeroCore
noncomputable section
open Classical

structure Parts (r : Rules V) (w : V → Nat) (vs u rs az : List V) : Prop where
  cover : ((u++rs)++az).Perm vs
  positive : ∀ x ∈ vs, w x ≠ 0 → x ∈ u
  residual_zero : ∀ x ∈ rs, w x=0
  anchor_zero : ∀ a ∈ az, w a=0
  independent : ∀ a ∈ az, ∀ b ∈ az, ¬r.conflict a b
  separate : ∀ x ∈ rs, ∀ a ∈ az, ¬r.conflict x a
  ne_one : rs.length ≠ 1
  packing : residualCount (KS.Simplicial.ordinary r w) rs ≤ KS.ZeroPacking.H rs.length
  three : ∀ x ∈ u, w x=0 → 3 ≤ number (r.conflict x) az

theorem exists_parts [Fintype V] [DecidableEq V] (r : Rules V) (w : V → Nat)
    (vs : List V) (distinct : vs.Nodup) : ∃ u rs az, Parts r w vs u rs az := by
  let zero := vs.toFinset.filter (fun x => w x=0)
  let N := fun x => zero.filter (fun y => x ∈ zero ∧ r.conflict x y)
  have inN {x y} : y ∈ N x ↔ y∈zero ∧ x∈zero ∧ r.conflict x y := Finset.mem_filter
  have symm (x y) (h : y∈N x) : x∈N y := by
    obtain ⟨a,b,c⟩ := inN.mp h
    exact inN.mpr ⟨b,a,r.symmetric _ _ c⟩
  obtain ⟨S,opt⟩ := exists_optimal N
  let R := residual N S
  let iso := isolated N S
  let Z := iso ∩ zero
  let U := vs.toFinset \ (R ∪ Z)
  let u := U.toList
  let rs := R.toList
  let az := Z.toList
  have inIso (x) : x ∈ iso ↔ x ∉ S ∧ N x ⊆ S := by simp [iso,isolated]
  have inR (x) : x ∈ R ↔ x ∉ S ∧ x ∉ iso := by simp [R,KS.ZeroCore.residual,iso]
  have rZero {x} (hx : x ∈ R) : x ∈ zero := by
    obtain ⟨hs,hi⟩ := (inR x).mp hx
    by_contra bad
    exact hi ((inIso x).mpr ⟨hs,fun y hy => (bad (inN.mp hy).2.1).elim⟩)
  have rz {x} (hx : x ∈ R) : x ∈ vs.toFinset := (Finset.mem_filter.mp (rZero hx)).1
  have azero {x} (hx : x∈Z) : x∈zero := (Finset.mem_inter.mp hx).2
  have azin {x} (hx : x∈Z) : x∈vs.toFinset := (Finset.mem_filter.mp (azero hx)).1
  have ar {x} (hx : x∈R) (hz : x∈Z) : False := ((inR x).mp hx).2 (Finset.mem_inter.mp hz).1
  have um (x) : x∈u ↔ x∈vs.toFinset ∧ x∉R ∧ x∉Z := by simp [u,U]
  have rm (x) : x∈rs ↔ x∈R := Finset.mem_toList
  have am (x) : x∈az ↔ x∈Z := Finset.mem_toList
  have nd : ((u++rs)++az).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.nodup_append.mpr ⟨U.nodup_toList,R.nodup_toList,?_⟩,Z.nodup_toList,?_⟩
    · rintro x hx _ hr rfl; exact ((um x).mp hx).2.1 ((rm x).mp hr)
    · rintro x hx _ ha rfl
      rcases List.mem_append.mp hx with hu|hr
      · exact ((um x).mp hu).2.2 ((am x).mp ha)
      · exact ar ((rm x).mp hr) ((am x).mp ha)
  have cover : ((u++rs)++az).Perm vs := by
    apply (List.perm_ext_iff_of_nodup nd distinct).mpr
    intro x
    rw [←List.mem_toFinset (l:=vs)]
    simp only [List.mem_append,um,rm,am]
    have rr := @rz x; have aa := @azin x
    tauto
  let g : KS.PrefixMass.Graph V V := ⟨r,w,az,r.conflict⟩
  have bounds := KS.Escape.optimized_inputs g N symm (fun x h => r.irreflexive x (inN.mp h).2.2)
    opt u rs R.nodup_toList (Finset.toList_toFinset R)
    (fun _ _ _ _ h => (inN.mp h).2.2)
    (by intro x hx h; have hzero : x∈zero := Finset.mem_filter.mpr ⟨((um x).mp hx).1,h⟩
        by_contra out
        have notIso : x∉iso := fun i => ((um x).mp hx).2.2 (Finset.mem_inter.mpr ⟨i,hzero⟩)
        exact ((um x).mp hx).2.1 ((inR x).mpr ⟨out,notIso⟩))
    (by intro x _
        refine ⟨⟨Subtype.val,Subtype.val_injective⟩,?_⟩
        intro a
        obtain ⟨i,h⟩ := Finset.mem_inter.mp a.property
        exact ⟨(am _).mpr (Finset.mem_inter.mpr ⟨i,(inN.mp h).1⟩),(inN.mp h).2.2⟩)
  have sep {x a} (hx : x ∈ zero) (out : x ∉ S) (ha : a∈Z) : ¬r.conflict x a := by
    intro h
    have inside := ((inIso a).mp (Finset.mem_inter.mp ha).1).2
    exact out (inside (inN.mpr ⟨hx,azero ha,r.symmetric _ _ h⟩))
  refine ⟨u,rs,az,cover,?_,?_,?_,?_,?_,bounds.1,bounds.2.1,bounds.2.2⟩
  · intro x hx nonzero
    exact (um x).mpr ⟨List.mem_toFinset.mpr hx,
      fun hr => nonzero (Finset.mem_filter.mp (rZero hr)).2,
      fun ha => nonzero (Finset.mem_filter.mp (azero ha)).2⟩
  · exact fun x hx => (Finset.mem_filter.mp (rZero ((rm x).mp hx))).2
  · exact fun a ha => (Finset.mem_filter.mp (azero ((am a).mp ha))).2
  · intro a ha b hb
    have azA := (am a).mp ha
    exact sep (azero azA) ((inIso a).mp (Finset.mem_inter.mp azA).1).1 ((am b).mp hb)
  · intro x hx a ha
    exact sep (rZero ((rm x).mp hx)) ((inR x).mp ((rm x).mp hx)).1 ((am a).mp ha)

end
end KS.OrdinarySplit

end

/-! ## BinAdmission -/
section

namespace KS.BinAdmission

def activity (j : Nat) : ℚ := (1/2 : ℚ)^j
def factor (j : Nat) : ℚ := 1 + activity j

private theorem act_pos (j : Nat) : 0 < activity j := pow_pos (by norm_num) _
private theorem fac_one (j : Nat) : 1 ≤ factor j := by unfold factor; linarith [act_pos j]
private theorem fac_pos (j : Nat) : 0 < factor j := lt_of_lt_of_le zero_lt_one (fac_one j)
private theorem act_succ (j : Nat) : activity (j+1) = activity j / 2 := by
  simp [activity,pow_succ,div_eq_mul_inv]
private theorem fac_mono (j : Nat) : factor (j+1) ≤ factor j := by
  simp only [factor,act_succ]; linarith [act_pos j]
private theorem act_cancel (j : Nat) : activity j * (2:ℚ)^j = 1 := by
  rw [activity,←mul_pow]; norm_num

def before (ws : List Nat) (j : Nat) := (ws.filter (fun x => decide (x < j))).length

private theorem before_step (ws : List Nat) (j : Nat) :
    before ws (j+1) = before ws j + ws.count j := by
  induction ws with
  | nil => simp [before]
  | cons x xs ih =>
    by_cases hj : x = j
    · subst x; simp [before] at *; omega
    · by_cases low : x < j
      · have hl : x < j+1 := by omega
        have hle : x ≤ j := by omega
        simp [before,List.filter_cons,hj,low,hl,hle] at * <;> omega
      · have hl : ¬ x < j+1 := by omega
        have hle : ¬ x ≤ j := by omega
        simp [before,List.filter_cons,hj,low,hl,hle] at * <;> omega

def belowProduct (ws : List Nat) (j : Nat) : ℚ :=
  (ws.map (fun x => if x < j then factor x else 1)).prod

def aboveProduct (ws : List Nat) (j : Nat) : ℚ :=
  (ws.map (fun x => if j ≤ x then factor x else 1)).prod

def aboveSum (ws : List Nat) (j : Nat) : ℚ :=
  (ws.map (fun x => if j ≤ x then activity x else 0)).sum

private theorem below_pos (ws : List Nat) (j : Nat) : 0 < belowProduct ws j := by
  induction ws with
  | nil => simp [belowProduct]
  | cons x xs ih =>
    change 0 < (if x < j then factor x else 1) * belowProduct xs j
    split
    · exact mul_pos (fac_pos _) ih
    · simpa using ih

private theorem above_pos (ws : List Nat) (j : Nat) : 0 < aboveProduct ws j := by
  induction ws with
  | nil => simp [aboveProduct]
  | cons x xs ih =>
    change 0 < (if j ≤ x then factor x else 1) * aboveProduct xs j
    split
    · exact mul_pos (fac_pos _) ih
    · simpa using ih

private theorem above_sum_nonneg (ws : List Nat) (j : Nat) : 0 ≤ aboveSum ws j := by
  induction ws with
  | nil => simp [aboveSum]
  | cons x xs ih =>
    change 0 ≤ (if j ≤ x then activity x else 0) + aboveSum xs j
    split
    · exact add_nonneg (act_pos _).le ih
    · simpa using ih

private theorem below_step (ws : List Nat) (j : Nat) :
    belowProduct ws (j+1) = belowProduct ws j * (factor j)^ws.count j := by
  induction ws with
  | nil => simp [belowProduct]
  | cons x xs ih =>
    change (if x < j+1 then factor x else 1) * belowProduct xs (j+1) =
      ((if x < j then factor x else 1) * belowProduct xs j) * factor j ^ (x::xs).count j
    rw [ih,List.count_cons]
    by_cases h : x = j
    · subst x; simp [pow_succ]; ring
    · have eq : x < j+1 ↔ x < j := by omega
      simp [eq,h,mul_assoc]

private theorem above_step (ws : List Nat) (j : Nat) :
    aboveSum ws j = ws.count j * activity j + aboveSum ws (j+1) := by
  induction ws with
  | nil => simp [aboveSum]
  | cons x xs ih =>
    change (if j ≤ x then activity x else 0) + aboveSum xs j = (↑((x::xs).count j):ℚ)*activity j +
      ((if j+1 ≤ x then activity x else 0) + aboveSum xs (j+1))
    rw [ih,List.count_cons]
    by_cases h : x = j
    · subst x; simp; ring
    · have eq : j+1 ≤ x ↔ j ≤ x := by omega
      simp [eq,h,add_comm,add_left_comm,add_assoc]

private theorem above_empty (ws : List Nat) (j : Nat) (h : ∀ x ∈ ws, x < j) : aboveSum ws j = 0 := by
  induction ws with
  | nil => simp [aboveSum]
  | cons x xs ih =>
    have hx : ¬ j ≤ x := Nat.not_le.mpr (h _ (by simp))
    change (if j ≤ x then activity x else 0) + aboveSum xs j = 0
    rw [if_neg hx, ih (fun y hy => h y (by simp [hy]))]; simp

theorem tail_activity_sum (ws : List Nat) (j fuel : Nat)
    (ends : ∀ x ∈ ws, x < j+fuel) (counts : ∀ i, j ≤ i → ws.count i ≤ i+14) :
    aboveSum ws j ≤ (2*((j:ℚ)+15))*activity j := by
  induction fuel generalizing j with
  | zero =>
    rw [above_empty ws j (by simpa using ends)]
    exact mul_nonneg (by linarith [Nat.cast_nonneg (α:=ℚ) j]) (act_pos _).le
  | succ fuel ih =>
    have inductiveBound := ih (j+1) (fun x hx => by have := ends x hx; omega)
      (fun i hi => counts i (by omega))
    rw [above_step]
    have hh : (ws.count j : ℚ) ≤ j + 14 := by exact_mod_cast counts j (by omega)
    have step := mul_le_mul_of_nonneg_right hh (act_pos j).le
    rw [act_succ] at inductiveBound
    push_cast at inductiveBound
    linarith

private theorem tail_deficit (ws : List Nat) (j : Nat) :
    aboveProduct ws j * (1-aboveSum ws j) ≤ 1 := by
  induction ws with
  | nil => simp [aboveProduct,aboveSum]
  | cons x xs ih =>
    by_cases h : j ≤ x
    · change ((if j ≤ x then factor x else 1)*aboveProduct xs j)*
        (1-((if j≤ x then activity x else 0)+aboveSum xs j)) ≤ 1
      simp only [if_pos h,factor]
      have d : (1+activity x)*(1-(activity x+aboveSum xs j)) ≤ 1-aboveSum xs j := by
        nlinarith [mul_nonneg (act_pos x).le (above_sum_nonneg xs j),sq_nonneg (activity x)]
      calc
        _ = aboveProduct xs j * ((1+activity x)*(1-(activity x+aboveSum xs j))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left d (above_pos _ _).le
        _ ≤ _ := ih
    · simpa [aboveSum,aboveProduct,h] using ih

theorem tail48 (ws : List Nat) (counts : ∀ i, 49 ≤ i → ws.count i ≤ i+14) :
    aboveProduct ws 49 * ((2:ℚ)^48-64) ≤ 2^48 := by
  have bounded : ∃ n, ∀ x ∈ ws, x < n := by
    induction ws with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨n,h⟩ := ih (fun i hi => by have ht := counts i hi; simp [List.count_cons] at ht; omega)
      exact ⟨max n (x+1),fun y hy => by rcases List.mem_cons.mp hy with rfl|hy; omega; have := h y hy; omega⟩
  obtain ⟨n,h⟩ := bounded
  have sum := tail_activity_sum ws 49 n (fun x hx => by have := h x hx; omega) counts
  have d := tail_deficit ws 49
  have P := above_pos ws 49
  norm_num [activity] at sum ⊢
  nlinarith [mul_le_mul_of_nonneg_left sum P.le]

private theorem product_split (ws : List Nat) (j : Nat) :
    (ws.map factor).prod = belowProduct ws j * aboveProduct ws j := by
  induction ws with
  | nil => simp [belowProduct,aboveProduct]
  | cons x xs ih =>
    change factor x * (xs.map factor).prod =
      ((if x< j then factor x else 1)*belowProduct xs j) *
      ((if j≤ x then factor x else 1)*aboveProduct xs j)
    rw [ih]
    by_cases lt : x < j
    · simp only [lt,Nat.not_le.mpr lt,↓reduceIte,one_mul]; ring
    · simp only [lt,Nat.le_of_not_lt lt,↓reduceIte,one_mul]; ring

private theorem scaled_factor (j : Nat) : factor j * (2:ℚ)^j = (2:ℚ)^j+1 := by
  unfold factor; rw [add_mul,one_mul,act_cancel]

private theorem scaled_product (ws : List Nat) :
    (ws.map factor).prod * (2:ℚ)^ws.sum = ↑((ws.map (fun w => 2^w+1)).prod : Nat) := by
  induction ws with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,Nat.cast_mul,Nat.cast_add,
      Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,pow_add]
    rw [←scaled_factor,←ih]; ring

private theorem initial_grade (ws : List Nat) (positive : ∀ w ∈ ws, 1 ≤ w) :
    before ws 1 = 0 ∧ belowProduct ws 1 = 1 := by
  induction ws with
  | nil => simp [before,belowProduct]
  | cons x xs ih =>
    have hx : ¬ x < 1 := Nat.not_lt.mpr (positive _ (by simp))
    have h := ih (fun a ha => positive a (by simp [ha]))
    have nz : x ≠ 0 := by omega
    simpa [before,belowProduct,nz] using h

def bitsAt (h j n : Nat) : Nat :=
  if j = 1 then Nat.log2 (h*6^n+1) else Nat.log2 h+(j+2)*n

private theorem grade_count_covers {h r c j d : Nat}
    (must : ∀ n, 1 ≤ n → n ≤ d → Scalar.pow2 (r+n) < bitsAt h j n <<< c)
    (fuel prev n : Nat) (returns : Scalar.gradeCount h r c j fuel prev = some n) :
    prev ≤ n ∧ d ≤ n := by
  induction fuel generalizing prev with
  | zero => simp [Scalar.gradeCount] at returns
  | succ fuel ih =>
    change (if bitsAt h j (prev+1) <<< c ≤ Scalar.pow2 (r+prev+1) then some prev else Scalar.gradeCount h r c j fuel (prev+1)) = some n at returns
    split at returns <;> rename_i test
    · have eq := Option.some.inj returns
      subst n
      refine ⟨le_rfl,?_⟩
      by_contra! bad
      have contra := must (prev+1) (by omega) (by omega)
      simp only [Nat.add_assoc] at test contra
      omega
    · exact ⟨by have := (ih (prev+1) returns).1; omega,(ih (prev+1) returns).2⟩

def prefixPaid (h : Nat) (ws : List Nat) (j prev top den : Nat) : Prop :=
  before ws j ≤ prev ∧
  (h:ℚ)*belowProduct ws j*(factor j)^(prev-before ws j)*(2:ℚ)^den ≤ top

private theorem pay_step (h : Nat) (ws : List Nat) (j prev top den n : Nat)
    (old : prefixPaid h ws j prev top den) (up : prev ≤ n) (enough : before ws (j+1) ≤ n) :
    prefixPaid h ws (j+1) n (top*(Scalar.pow2 j+1)^(n-prev)) (den+j*(n-prev)) := by
  refine ⟨enough,?_⟩
  have seen := before_step ws j
  have free : ws.count j + (n-before ws (j+1)) = (prev-before ws j)+(n-prev) := by
    have := old.1; omega
  have mono := pow_le_pow_left₀ (fac_pos (j+1)).le (fac_mono j) (n-before ws (j+1))
  have mult := mul_le_mul_of_nonneg_left mono
    (mul_nonneg (Nat.cast_nonneg (α:=ℚ) h) (below_pos ws (j+1)).le)
  have keep := mul_le_mul_of_nonneg_right mult (pow_nonneg (by norm_num : (0:ℚ) ≤ 2) (den+j*(n-prev)))
  apply le_trans keep
  have price : factor j^(n-prev)*(2:ℚ)^(j*(n-prev)) = ((2:ℚ)^j+1)^(n-prev) := by
    rw [pow_mul,←mul_pow,scaled_factor]
  have eq : (h:ℚ)*belowProduct ws (j+1)*factor j^(n-before ws (j+1))*(2:ℚ)^(den+j*(n-prev)) =
      ((h:ℚ)*belowProduct ws j*factor j^(prev-before ws j)*(2:ℚ)^den) * ((2:ℚ)^j+1)^(n-prev) := by
    rw [below_step,pow_add,←price]
    calc
      _ = ((h:ℚ)*belowProduct ws j*(factor j)^(ws.count j+(n-before ws (j+1))))*
          ((2:ℚ)^den*2^(j*(n-prev))) := by rw [pow_add]; ring
      _ = _ := by rw [free,pow_add]; ring
  rw [eq]
  have mul := mul_le_mul_of_nonneg_right old.2
    (pow_nonneg (by linarith [pow_nonneg (by norm_num : (0:ℚ) ≤ 2) j] : 0 ≤ (2:ℚ)^j+1) (n-prev))
  simpa [Scalar.pow2,Nat.one_shiftLeft] using mul

private theorem paid_unscaled (h : Nat) (ws : List Nat) (j prev top den : Nat)
    (old : prefixPaid h ws j prev top den) :
    (h:ℚ)*belowProduct ws j*(2:ℚ)^den ≤ top := by
  have lb := one_le_pow₀ (fac_one j) (n:=prev-before ws j)
  have l := mul_le_mul_of_nonneg_left lb (mul_nonneg (Nat.cast_nonneg (α:=ℚ) h) (below_pos ws j).le)
  exact le_trans (by simpa using mul_le_mul_of_nonneg_right l (pow_nonneg (by norm_num : (0:ℚ) ≤ 2) den)) old.2

private theorem visit_admits (h r c : Nat) (ws : List Nat)
    (entrance : (2:ℚ)^c ≤ (h:ℚ)*(ws.map factor).prod)
    (counts : ∀ i, 49 ≤ i → ws.count i ≤ i+14)
    (need : ∀ j, 1 ≤ j → j ≤ 48 → ∀ n, 1 ≤ n → n ≤ before ws (j+1) →
      Scalar.pow2 (r+n) < bitsAt h j n <<< c)
    (fuel j prev top den : Nat) (pos : 1 ≤ j) (end_ : j+fuel=49)
    (paid : prefixPaid h ws j prev top den) :
    Scalar.candidateVisit r c h (List.range' j fuel) prev top den = true := by
  induction fuel generalizing j prev top den with
  | zero =>
    have e : j=49 := by omega
    subst j
    have A := paid_unscaled h ws 49 prev top den paid
    have T := tail48 ws counts
    rw [product_split ws 49] at entrance
    have B := mul_le_mul_of_nonneg_right entrance (by norm_num : (0:ℚ) ≤ 2^48-64)
    have D := mul_le_mul_of_nonneg_left T (mul_nonneg (Nat.cast_nonneg (α:=ℚ) h) (below_pos ws 49).le)
    have E : (2:ℚ)^c*(2^48-64) ≤ h*belowProduct ws 49*2^48 := by
      apply le_trans B
      simpa [mul_assoc] using D
    have F := mul_le_mul_of_nonneg_right E (pow_nonneg (by norm_num : (0:ℚ) ≤ 2) den)
    have G := mul_le_mul_of_nonneg_right A (pow_nonneg (by norm_num : (0:ℚ) ≤ 2) 48)
    have rr : ((2:ℚ)^48-64)*2^(c+den) ≤ top*(2:ℚ)^48 := by
      rw [pow_add]
      calc
        _ = _ := (show ((2:ℚ)^48-64)*(2^c*2^den) = 2^c*(2^48-64)*2^den by ring)
        _ ≤ _ := F
        _ ≤ _ := (by simpa only [mul_right_comm] using G)
    simp only [List.range'_zero,Scalar.candidateVisit,decide_eq_true_eq,Scalar.pow2,Nat.shiftLeft_eq,one_mul]
    norm_num at rr ⊢
    exact_mod_cast rr
  | succ fuel ih =>
    simp only [List.range'_succ,Scalar.candidateVisit]
    split <;> rename_i he
    · rfl
    · rename_i n
      have grad := grade_count_covers (need j pos (by omega)) 40 prev n he
      exact ih (j+1) n _ _ (by omega) (by omega) (pay_step h ws j prev top den n paid grad.1 grad.2)

theorem candidate_of_grade_data (r c : Nat) (ws : List Nat)
    (positive : ∀ w ∈ ws, 1 ≤ w)
    (mass : 2^c*2^ws.sum ≤ Scalar.packing r * (ws.map (fun w => 2^w+1)).prod)
    (empty : Scalar.pow2 r < Nat.log2 (Scalar.packing r+1) <<< c)
    (need : ∀ j, 1 ≤ j → j ≤ 48 → ∀ n, 1 ≤ n → n ≤ before ws (j+1) →
      Scalar.pow2 (r+n) < bitsAt (Scalar.packing r) j n <<< c)
    (counts : ∀ i, 49 ≤ i → ws.count i ≤ i+14) :
    Scalar.candidate r c = true := by
  have rat : (2:ℚ)^c * (2:ℚ)^ws.sum ≤ (Scalar.packing r:ℚ)* ↑((ws.map (fun w => 2^w+1)).prod : Nat) := by exact_mod_cast mass
  rw [← scaled_product ws,←mul_assoc] at rat
  have en := le_of_mul_le_mul_right rat (pow_pos (by norm_num : (0:ℚ)<2) _)
  have init := initial_grade ws positive
  have paid : prefixPaid (Scalar.packing r) ws 1 0 (Scalar.packing r) 0 := by simp [prefixPaid,init.1,init.2]
  simp only [Scalar.candidate,not_le.mpr empty,↓reduceIte]
  rw [show ((List.range 48).map (·+1)) = List.range' 1 48 by decide]
  exact visit_admits _ _ _ _ en counts need 48 1 0 _ 0 (by decide) (by decide) paid

end KS.BinAdmission

end

/-! ## Admission -/
section

namespace KS.Admission
open KS.PrefixMass KS.PortGeometry KS.GraphRank KS.Propagation
open KS.Grades (grade)
open KS.ZeroPacking (H)

private theorem packing_eq (r : Nat) : Scalar.packing r = H r := by
  simp [Scalar.packing,H]

theorem graph_in_bins (g : KS.PrefixMass.Graph V A) (p : V → P × Interval) (z : A → P × Interval)
    (u rs : List V) (nd : u.Nodup) (hz : cost g rs=0) (ne : rs.length ≠ 1)
    (as : g.anchors.Pairwise (fun a b => ¬locatedMeet (z a) (z b)))
    (rep : ∀ v a, g.touches v a ↔ locatedMeet (p v) (z a))
    (conflict : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → locatedMeet (p i) (p j) → g.rules.conflict i j)
    {C : Nat} (cap : residualCount g rs ≤ H rs.length)
    (zero : ∀ v ∈ u, g.raw v = 0 → 3 ≤ KS.GradeCounts.degree g v)
    (binade : 2^(C+cost g (u++rs)) ≤ tightMass g (u++rs))
    (viol : 2^(u.length+rs.length) < population (tightMass g (u++rs))*2^C) :
    (rs.length,C) ∈ Scalar.bins := by
  obtain ⟨k,_,hk,hr,hc,grades⟩ :=
    KS.Escape.graph_rectangle g p z u rs nd hz ne as rep conflict cap zero binade viol
  let ws := u.map (grade g)
  have positive (w) (hw : w ∈ ws) : 1 ≤ w := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    unfold KS.Grades.grade
    by_cases e : g.raw v = 0
    · have h := zero v hv e
      unfold KS.GradeCounts.degree at h
      omega
    · omega
  have mass := KS.Grades.product_bound g p z u rs nd hz as rep conflict cap binade
  have good : Scalar.candidate rs.length C = true := by
    apply KS.BinAdmission.candidate_of_grade_data _ _ ws positive
    · simpa [ws,packing_eq,List.map_map,Function.comp_def] using mass
    · simpa [Scalar.pow2,packing_eq,Nat.one_shiftLeft] using KS.GradeCounts.empty_grade_test g u rs hz cap zero viol
    · intro j lo _ n pos hn
      have h := KS.GradeCounts.executable_grade_test g u rs hz cap zero viol lo pos
        (j:=j) (n:=n) (by simpa [KS.BinAdmission.before,ws,Nat.lt_succ_iff] using hn)
      simpa [KS.BinAdmission.bitsAt,Scalar.pow2,packing_eq,Nat.one_shiftLeft] using h
    · intro i hi
      have upper := grades i (by omega)
      have sub : ws.count i ≤ (ws.filter (fun w => decide (w≤ i))).length := by
        have : ws.count i = (ws.filter (fun w => decide (w≤ i))).count i := by simp
        rw [this]; exact List.count_le_length
      dsimp [ws] at sub ⊢
      omega
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨rs.length,?_,List.mem_map.mpr ⟨C,List.mem_range.mpr (by omega),rfl⟩⟩,good⟩
  simp [ne,show rs.length < 32 by omega]

end KS.Admission

end

/-! ## WeightAdmission -/
section

namespace KS.WeightAdmission
open KS.Scalar KS.Marked

def num (ws : List Nat) := (ws.map (fun w => 2^w+1)).prod
def den (ws : List Nat) := 2^ws.sum

private theorem num_append (a b : List Nat) : num (a++b) = num a * num b := by simp [num]
private theorem den_append (a b : List Nat) : den (a++b) = den a * den b := by simp [den,Nat.pow_add]

private theorem transfer {need base n d top bot : Nat} (pos : 0< d)
    (reaches : need*d ≤ base*n) (cap : n*bot ≤ d*top) : need*bot ≤ base*top := by
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    (need*bot)*d = (need*d)*bot := by ac_rfl
    _ ≤ (base*n)*bot := Nat.mul_le_mul_right _ reaches
    _ = base*(n*bot) := Nat.mul_assoc ..
    _ ≤ base*(d*top) := Nat.mul_le_mul_left _ cap
    _ = _ := by ac_rfl

private theorem tail_cap {r c q : Nat} (mem : (r,c) ∈ bins)
    (xs : List Nat) (weights : ∀ i (hi : i< xs.length), max 8 (rankBound r c (q+i+1)) ≤ xs[i]) :
    num xs * (tailBound r c q).bottom ≤ den xs * (tailBound r c q).top := by
  simpa only [num,den,Nat.mul_comm] using KS.HeavyRanks.heavy_continuation_bound mem q xs weights

theorem coarse_cut {r c m q fuel lo : Nat} (mem : (r,c) ∈ bins) (steps : q+fuel=13)
    (pre rem : List Nat) (cheapest : ∀ w ∈ rem, lo ≤ w)
    (rank : ∀ i (hi : i < rem.length), rankBound r c (q+i+1) ≤ rem[i])
    (heavy : ∀ i (hi : i < rem.length), fuel ≤ i → 8 ≤ rem[i])
    (reach : 2^c * den (pre++rem) ≤ m*num (pre++rem)) :
    pow2 (c+pre.sum+lo*fuel)*(tailBound r c 13).bottom ≤
    m*num pre*(pow2 lo+1)^fuel*(tailBound r c 13).top := by
  let a := rem.take fuel
  let b := rem.drop fuel
  have ranks (i) (hi : i < b.length) : max 8 (rankBound r c (13+i+1)) ≤ b[i] := by
    have idx : fuel+i < rem.length := by dsimp [b] at hi; simp at hi; omega
    change _ ≤ (rem.drop fuel)[i]
    rw [List.getElem_drop]
    exact Nat.max_le.mpr ⟨heavy _ idx (by omega), by simpa [←steps,Nat.add_assoc] using rank _ idx⟩
  have hc := tail_cap mem b ranks
  have ha := KS.Scalar.raw_suffix_bound lo fuel a (List.length_take_le _ _)
    (fun w hw => cheapest w (List.mem_of_mem_take hw))
  have hcap : num rem * ((2^lo)^fuel * (tailBound r c 13).bottom) ≤
      den rem * ((2^lo+1)^fuel * (tailBound r c 13).top) := by
    rw [← List.take_append_drop fuel rem,num_append,den_append]
    simpa only [a,b,num,den,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul ha hc
  rw [num_append,den_append,←Nat.mul_assoc,←Nat.mul_assoc] at reach
  have h := transfer (Nat.two_pow_pos rem.sum) reach hcap
  simp only [pow2,Nat.one_shiftLeft]
  rw [Nat.pow_add,Nat.pow_add,Nat.pow_mul]
  simpa only [pow2,Nat.one_shiftLeft,den,Nat.mul_assoc] using h

theorem word_cut {r c m : Nat} (mem : (r,c) ∈ bins) (pre heavy : List Nat)
    (rank : ∀ i (hi : i < heavy.length), max 8 (rankBound r c (pre.length+i+1)) ≤ heavy[i])
    (reach : 2^c*den (pre++heavy) ≤ m*num (pre++heavy)) :
    pow2 (c+pre.sum)*(tailBound r c pre.length).bottom ≤ m*num pre*(tailBound r c pre.length).top := by
  rw [num_append,den_append,←Nat.mul_assoc,←Nat.mul_assoc] at reach
  have h := transfer (Nat.two_pow_pos heavy.sum) reach (tail_cap mem heavy rank)
  simpa only [pow2,Nat.one_shiftLeft,den,Nat.pow_add] using h

private def table (r c : Nat) := (List.range 14).map (tailBound r c)

private theorem lookup (r c i : Nat) (hi : i ≤ 13) :
    (table r c)[i]?.getD ⟨1,1⟩ = tailBound r c i := by
  have h : i < (table r c).length := by simp [table]; omega
  rw [List.getElem?_eq_getElem h]
  simp [table]

private theorem visit {r c m : Nat} (mem : (r,c) ∈ bins) (t : Trace)
    (heavy : List Nat) (high : ∀ w ∈ heavy, 8 ≤ w) (light : List Nat) (pre : List Nat)
    (fuel lo : Nat) (steps : pre.length+fuel=13) (fits : light.length ≤ fuel)
    (small : ∀ w ∈ light, w < 8) (ordered : light.Pairwise (· ≤ ·))
    (low : ∀ w ∈ light++heavy, lo ≤ w)
    (rank : ∀ i (hi : i < (light++heavy).length),
      rankBound r c (pre.length+i+1) ≤ (light++heavy)[i])
    (reach : 2^c * den ((pre++light)++heavy) ≤ m * num ((pre++light)++heavy))
    (enough : ∀ j, j< light.length →
      enoughOnes ((m * num (pre++light.take (j+1))) <<< (2*(pre.length+j+1)))
        r (pre.length+j+1) c = true)
    (anchor : t ∈ anchorSearch r c m (num (pre++light)) (pre++light).sum
      (tailBound r c (pre++light).length) (pre++light) [] 0 0 1 0 m c) :
    t ∈ searchWeights r c m (table r c) fuel pre.length lo pre.reverse (num pre) pre.sum := by
  induction light generalizing pre fuel lo with
  | nil =>
    have ranked (i) (hi : i< heavy.length) : max 8 (rankBound r c (pre.length+i+1)) ≤ heavy[i] := by
      exact Nat.max_le.mpr ⟨high _ (List.getElem_mem hi),by simpa using rank i (by simpa using hi)⟩
    have stop := word_cut mem pre heavy ranked (by simpa using reach)
    have start := coarse_cut (m:=m) mem steps pre heavy (by simpa using low)
      (by simpa using rank) (fun i hi _ => high _ (List.getElem_mem hi)) (by simpa using reach)
    have here := anchor
    simp only [List.append_nil] at here
    cases fuel <;> rw [searchWeights] <;>
      simp only [lookup r c 13 (by decide),lookup r c pre.length (by omega),
        Nat.not_lt.mpr start,Nat.not_lt.mpr stop,↓reduceIte,List.reverse_reverse] <;>
      first | exact here | exact List.mem_append_left _ here
  | cons w ws ih =>
    cases fuel with
    | zero => simp at fits
    | succ f =>
      have remainingHigh (i) (hi : i < ((w::ws)++heavy).length) (last : f+1 ≤ i) :
          8 ≤ ((w::ws)++heavy)[i] := by
        have p : (w::ws).length ≤ i := by omega
        rw [List.getElem_append_right p]
        exact high _ (List.getElem_mem _)
      have start := coarse_cut mem steps pre ((w::ws)++heavy) low rank remainingHigh
        (by simpa [List.append_assoc] using reach)
      have m1 : max lo (rankBound r c (pre.length+1)) ≤ w := Nat.max_le.mpr
        ⟨low _ (by simp),by simpa using rank 0 (by simp)⟩
      have wsmall := small w (by simp)
      let j := w - max lo (rankBound r c (pre.length+1))
      have choice : max lo (rankBound r c (pre.length+1)) + j = w := by dsimp [j]; omega
      have inside : j < 8-max lo (rankBound r c (pre.length+1)) := by omega
      have test := enough 0 (by simp)
      simp only [Nat.zero_add,Nat.add_zero,List.take_succ_cons,List.take_zero] at test
      have stepRank (i) (hi : i<(ws++heavy).length) :
          rankBound r c ((pre++[w]).length+i+1) ≤ (ws++heavy)[i] := by
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using rank (i+1) (by simpa using hi)
      have next := ih (pre++[w]) f w (by simp; omega) (by simpa using fits)
        (fun x hx => small x (by simp [hx])) (List.pairwise_cons.mp ordered).2
        (fun x hx => (List.mem_append.mp hx).elim ((List.pairwise_cons.mp ordered).1 x)
          (fun hh => Nat.le_trans (by omega) (high x hh))) stepRank
        (by simpa [List.append_assoc] using reach) (by
          intro i hi
          simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.take_succ_cons,List.append_assoc]
            using enough (i+1) (by simpa using hi))
        (by simpa [List.append_assoc] using anchor)
      rw [searchWeights]
      simp only [lookup r c 13 (by decide),Nat.not_lt.mpr start,↓reduceIte]
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨j,List.mem_range.mpr inside,?_⟩
      rw [choice]
      have et : enoughOnes ((m*(num pre*(pow2 w+1))) <<< (2*(pre.length+1))) r (pre.length+1) c = true := by
        simpa only [num,List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Nat.mul_one,pow2,Nat.one_shiftLeft] using test
      rw [if_pos et]
      simpa only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,
        List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
        List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,List.map_append,List.prod_append,num,
        List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Nat.mul_one,pow2,Nat.one_shiftLeft] using next

theorem word_reaches_survivors {r c : Nat} (mem : (r,c) ∈ bins) (t : Trace)
    (light heavy : List Nat) (len : light.length ≤ 13)
    (small : ∀ w ∈ light, w < 8) (high : ∀ w ∈ heavy, 8 ≤ w)
    (positive : ∀ w ∈ light++heavy, 1 ≤ w) (sorted : light.Pairwise (· ≤ ·))
    (rank : ∀ i (hi : i < (light++heavy).length), rankBound r c (i+1) ≤ (light++heavy)[i])
    (reach : 2^c * den (light++heavy) ≤ massFloor r c * num (light++heavy))
    (enough : ∀ j, j< light.length → enoughOnes ((massFloor r c * num (light.take (j+1))) <<<
      (2*(j+1))) r (j+1) c = true)
    (anchor : t ∈ anchorSearch r c (massFloor r c) (num light) light.sum
      (tailBound r c light.length) light [] 0 0 1 0 (massFloor r c) c) :
    t ∈ survivors r c := by
  exact visit mem t heavy high light [] 13 1 (by decide) len small sorted positive
    (by simpa using rank) (by simpa using reach) (by simpa using enough) (by simpa using anchor)

end KS.WeightAdmission

end

/-! ## AnchorAdmission -/
section

namespace KS.AnchorAdmission
open KS.PrefixMass KS.GraphRank KS.Propagation KS.Scalar
noncomputable section
open Classical

def rawWeight (g : KS.PrefixMass.Graph V A) (vs : List V) := (vs.map g.raw).sum
def rawProduct (g : KS.PrefixMass.Graph V A) (vs : List V) := (vs.map (fun v => 2^g.raw v+1)).prod

theorem clipped_step (g : KS.PrefixMass.Graph V A) {v : V} {av : List V} {C U : Nat}
    (new_ : v ∉ av) (upper : tightMass g av ≤ U)
    (proper : tightMass g av < 2^(C + cost g av)) :
    tightMass g (v::av) ≤ min U (2^(C+cost g av)-1) * (2^(g.raw v+fresh g v av)+1) :=
  Nat.le_trans (next_numerator g new_)
    (Nat.mul_le_mul_right _ (Nat.le_min.mpr ⟨upper,by omega⟩))

theorem suffix_raw_upper (g : KS.PrefixMass.Graph V A) (vs av : List V)
    (unique : (vs++av).Nodup) :
    tightMass g (vs++av) * 2^(rawWeight g vs) ≤
      tightMass g av * rawProduct g vs * 2^(cost g (vs++av) - cost g av) := by
  induction vs with
  | nil => simp [rawWeight,rawProduct]
  | cons v vs ih =>
    obtain ⟨new_,nd⟩ := List.nodup_cons.mp unique
    have next := next_numerator g new_
    have tail := ih nd
    let w := g.raw v
    let s := w+fresh g v (vs++av)
    have powOrder : 2^w ≤ 2^s := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
    have ratio : (2^s+1)*2^w ≤ (2^w+1)*2^s := by
      rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.one_mul,Nat.mul_comm (2^s)]; omega
    have ge := cost_mono g (List.sublist_append_right vs av)
    have costNext : cost g (v::(vs++av))-cost g av = (cost g (vs++av)-cost g av)+s := by
      rw [cost_cons]; dsimp [s,w]; omega
    change tightMass g (v::(vs++av)) * 2^(w+rawWeight g vs) ≤
      tightMass g av * ((2^w+1)*rawProduct g vs) * 2^(cost g (v::(vs++av))-cost g av)
    rw [Nat.pow_add,costNext,Nat.pow_add]
    calc
      _ ≤ (tightMass g (vs++av)*(2^s+1))*(2^w*2^rawWeight g vs) :=
        Nat.mul_le_mul_right _ next
      _ = (tightMass g (vs++av)*2^rawWeight g vs)*((2^s+1)*2^w) := by ac_rfl
      _ ≤ _ := by
        simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul tail ratio

theorem suffix_product_needed (g : KS.PrefixMass.Graph V A) (vs av : List V) (C : Nat)
    (unique : (vs++av).Nodup) (enters : 2^(C+cost g (vs++av)) ≤ tightMass g (vs++av)) :
    2^(C+cost g av) * 2^(rawWeight g vs) ≤ tightMass g av * rawProduct g vs := by
  have ge := cost_mono g (List.sublist_append_right vs av)
  let d := cost g (vs++av) - cost g av
  have split : C+cost g (vs++av) = (C+cost g av)+d := by dsimp [d]; omega
  have bound := Nat.le_trans (Nat.mul_le_mul_right (2^rawWeight g vs) enters) (suffix_raw_upper g vs av unique)
  rw [split,Nat.pow_add] at bound
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos d)
  simpa only [d,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using bound

theorem continuation_needed (g : KS.PrefixMass.Graph V A) (heavy light av : List V) {C U : Nat}
    (ratio : Ratio) (unique : ((heavy++light)++av).Nodup)
    (enters : 2^(C+cost g ((heavy++light)++av)) ≤ tightMass g ((heavy++light)++av))
    (upper : tightMass g av ≤ U)
    (cap : ratio.bottom*rawProduct g heavy ≤ ratio.top*2^rawWeight g heavy) :
    2^(C+cost g av) * 2^(rawWeight g light) * ratio.bottom ≤ U * rawProduct g light * ratio.top := by
  have b := suffix_product_needed g (heavy++light) av C unique enters
  have raw : rawWeight g (heavy++light) = rawWeight g heavy + rawWeight g light := by simp [rawWeight]
  have prod : rawProduct g (heavy++light) = rawProduct g heavy * rawProduct g light := by simp [rawProduct]
  rw [raw,Nat.pow_add 2 (rawWeight g heavy),prod] at b
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (rawWeight g heavy))
  calc
    _ = (2^(C+cost g av) * (2^rawWeight g heavy * 2^rawWeight g light)) * ratio.bottom := by ring
    _ ≤ (tightMass g av*(rawProduct g heavy*rawProduct g light))*ratio.bottom := Nat.mul_le_mul_right _ b
    _ = (tightMass g av * rawProduct g light) * (ratio.bottom*rawProduct g heavy) := by ac_rfl
    _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul (Nat.mul_le_mul_right _ upper) cap

theorem endpoint_excess {whole U e : Nat} (en : 2^e ≤ whole) (upper : whole ≤ U)
    (binade : whole < 2^e + 2^e) : population whole ≤ 1+(U-2^e+1).log2 := by
  let excess := whole-2^e
  have split : 2^e+excess = whole := by dsimp [excess]; omega
  have leading := population_leading e excess (by dsimp [excess]; omega)
  rw [split] at leading
  have bits : population excess ≤ (U-2^e+1).log2 :=
    (Nat.le_log2 (by omega)).mpr (Nat.le_trans (ones_lower_bound excess) (by dsimp [excess]; omega))
  omega

def placements (g : KS.PrefixMass.Graph V A) (av : List V) : List V → List (Nat × Nat)
  | [] => []
  | v::vs => (g.raw v, fresh g v av) :: placements g (v::av) vs

structure ProperCuts (g : KS.PrefixMass.Graph V A) (light heavy rs : List V) (C : Nat) : Prop where
  below : ∀ pre todo : List V, light = pre.reverse ++ todo → heavy ≠ [] ∨ todo ≠ [] →
    tightMass g (pre++rs) < 2^(C+cost g (pre++rs))
  noSeed : ∀ pre todo : List V, light = pre.reverse ++ todo → heavy ≠ [] ∨ todo ≠ [] →
    ¬ (6 ≤ C+cost g (pre++rs) ∧
      (C+cost g (pre++rs))*2^C ≤ 2^(rs.length+pre.length+1))

private theorem rawWeight_reverse (g : KS.PrefixMass.Graph V A) (ls : List V) :
    rawWeight g ls.reverse = rawWeight g ls := by simp [rawWeight,List.map_reverse]

private theorem rawProduct_reverse (g : KS.PrefixMass.Graph V A) (ls : List V) :
    rawProduct g ls.reverse = rawProduct g ls := by simp [rawProduct,List.map_reverse]

private theorem touched_below (g : KS.PrefixMass.Graph V A) (pre rs : List V) :
    rawWeight g pre + touched g pre ≤ cost g (pre++rs) :=
  cost_mono g (List.sublist_append_left pre rs)

private theorem enough_mono {B B' r t C : Nat} (b : B ≤ B') (h : enoughOnes B r t C = true) :
    enoughOnes B' r t C = true := by
  apply (enoughOnes_spec _ _ _ _).2
  have base := (enoughOnes_spec _ _ _ _).1 h
  have lo := (Nat.le_log2 (n:=B'+1) (by omega)).mpr (Nat.le_trans
      (Nat.log2_self_le (n:=B+1) (by omega)) (by omega : B+1 ≤ B'+1))
  rw [Nat.shiftLeft_eq] at base ⊢
  exact Nat.lt_of_lt_of_le base (Nat.mul_le_mul_right _ lo)

private theorem complete_prefix {g : KS.PrefixMass.Graph V A} {light heavy rs : List V} {C M : Nat}
    (ratio : Ratio) (rcap : residualCount g rs ≤ M) (hz : cost g rs=0)
    (two : ∀ v ∈ light, number (g.touches v) g.anchors ≤ 2)
    (cap : ratio.bottom * rawProduct g heavy ≤ ratio.top * 2^rawWeight g heavy)
    (allNodes : ((heavy++light.reverse)++rs).Nodup)
    (pos : 0 < light.length+heavy.length)
    (cuts : ProperCuts g light heavy rs C)
    (en : 2^(C+cost g ((heavy++light.reverse)++rs)) ≤ tightMass g ((heavy++light.reverse)++rs))
    (hi : tightMass g ((heavy++light.reverse)++rs) < 2^(C+cost g ((heavy++light.reverse)++rs))
       + 2^(C+cost g ((heavy++light.reverse)++rs)))
    (viol : 2^(heavy.length+light.length+rs.length) <
       population (tightMass g ((heavy++light.reverse)++rs))*2^C)
    (todo pre : List V) (split : light=pre.reverse++todo) (chosen : List (Nat×Nat))
    (d U prev : Nat)
    (prec : cost g (pre++rs) = rawWeight g pre+d)
    (upper : tightMass g (pre++rs) ≤ U)
    (before : pre≠[] → prev=C+cost g (pre.tail++rs)) :
    ⟨rs.length,C,chosen.reverse++placements g (pre++rs) todo⟩ ∈
      anchorSearch rs.length C M (rawProduct g light) (rawWeight g light) ratio
        (todo.map g.raw) chosen pre.length (rawWeight g pre) (rawProduct g pre) d U prev := by
  induction todo generalizing pre chosen d U prev with
  | nil =>
    have shape : light.reverse = pre := by simp [split]
    have full : (heavy++light.reverse)++rs = heavy++(pre++rs) := by rw [shape,List.append_assoc]
    have len : light.length=pre.length := by rw [split]; simp
    have lexp : C+rawWeight g pre+d = C+cost g (pre++rs) := by rw [prec]; omega
    let scaled := 2^(C+cost g (pre++rs))
    have actual : 2^(heavy.length+pre.length+rs.length) < population (tightMass g (heavy++(pre++rs)))*2^C := by
      simpa only [full,len] using viol
    have e := enoughOnes_of_violation g heavy pre rs hz rcap actual
    have le := touched_below g pre rs
    rw [prec] at le
    have lp : 2^(touched g pre) ≤ 2^d := Nat.pow_le_pow_right (by decide) (by omega)
    have ee : enoughOnes (M*rawProduct g pre <<< d) rs.length pre.length C = true := by
      apply enough_mono _ e
      rw [Nat.shiftLeft_eq]
      unfold rawProduct
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left
        (M*(pre.map (fun v => 2^g.raw v+1)).prod) lp
    have cont := continuation_needed g heavy [] (pre++rs) ratio (by simpa [full] using allNodes)
      (by simpa [full] using en) upper cap
    have mass : ¬ U*ratio.top < scaled*ratio.bottom := by
      simpa [scaled,rawWeight,rawProduct] using Nat.not_lt.mpr cont
    have safe : ¬ ((6 ≤ C+cost g (pre++rs) ∧ (C+cost g (pre++rs))*2^C ≤ 2^(rs.length+pre.length+1)) ∧
      (pre.length=0 ∨ U< scaled ∨ (1+(U-scaled+1).log2)*2^C ≤ 2^(rs.length+pre.length) ∨
        prev*2^C ≤ 2^(rs.length+pre.length))) := by
      rintro ⟨seed,danger⟩
      by_cases present : heavy = []
      · subst heavy
        have non : pre ≠ [] := by intro h; simp [h,len] at pos
        have sc : scaled ≤ tightMass g (pre++rs) := by simpa [scaled,shape] using en
        have sc2 : tightMass g (pre++rs) < scaled+scaled := by simpa [scaled,shape] using hi
        have bad : 2^(rs.length+pre.length) < population (tightMass g (pre++rs))*2^C := by
          simpa [Nat.add_comm] using actual
        rcases danger with d0 | d1 | d2 | d3
        · exact non (List.length_eq_zero_iff.mp d0)
        · omega
        · have capBits := endpoint_excess sc upper sc2
          exact (Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_right _ capBits) d2)) bad
        · cases pre with
          | nil => contradiction
          | cons v vs =>
            have precut := cuts.below vs [v] (by simpa using split) (.inr (by simp))
            have freshV : v ∉ vs++rs := (List.nodup_cons.mp (by simpa only [List.nil_append,shape,List.cons_append] using allNodes)).1
            have last := terminal_graph g freshV precut sc sc2
            rw [before non] at d3
            exact (Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_right _ last) d3)) bad
      · exact cuts.noSeed pre [] split (.inl present) seed
    simp only [Nat.shiftLeft_eq] at ee
    rw [List.map_nil,anchorSearch]
    simp only [pow2,Nat.shiftLeft_eq,Nat.one_mul,ee,Bool.not_true,Bool.and_false,
      Bool.false_eq_true,if_false,lexp,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,or_assoc,
      ←show 2^(C+cost g (pre++rs))=scaled from rfl] at *
    simp_all only [placements,List.append_nil,List.mem_singleton,ite_false]
  | cons v todo ih =>
    let av := pre++rs
    let b := fresh g v av
    let scaled := 2^(C+cost g av)
    have more : heavy≠[] ∨ v::todo ≠ [] := .inr (by simp)
    have proper := cuts.below pre (v::todo) split more
    have noSeed := cuts.noSeed pre (v::todo) split more
    have lexp : C+rawWeight g pre+d = C+cost g av := by dsimp [av]; rw [prec]; omega
    have shape : (heavy++light.reverse)++rs = (heavy++(v::todo).reverse)++av := by
      simp [split,av,List.append_assoc]
    have len : light.length=pre.length+(v::todo).length := by rw [split]; simp
    have actual : 2^((heavy++(v::todo).reverse).length+pre.length+rs.length) <
        population (tightMass g ((heavy++(v::todo).reverse)++(pre++rs)))*2^C := by
      simpa [shape,len,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,av] using viol
    have e := enoughOnes_of_violation g (heavy++(v::todo).reverse) pre rs hz rcap actual
    have le := touched_below g pre rs
    rw [prec] at le
    have lp : 2^(touched g pre) ≤ 2^d := Nat.pow_le_pow_right (by decide) (by omega)
    have ee : enoughOnes (M*rawProduct g pre <<< d) rs.length pre.length C = true := by
      apply enough_mono _ e
      rw [Nat.shiftLeft_eq]
      unfold rawProduct
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left
        (M*(pre.map (fun u => 2^g.raw u+1)).prod) lp
    have cont := continuation_needed g heavy (v::todo).reverse av ratio (shape ▸ allNodes) (shape ▸ en) upper cap
    rw [rawWeight_reverse,rawProduct_reverse] at cont
    have prod : rawProduct g light = rawProduct g pre * rawProduct g (v::todo) := by
      simp [rawProduct,split,List.map_reverse]
    have weights : rawWeight g light-rawWeight g pre = rawWeight g (v::todo) := by
      simp [rawWeight,split,List.map_reverse]
    have mass : ¬ U*rawProduct g light*ratio.top <
        (scaled*2^(rawWeight g light-rawWeight g pre)*rawProduct g pre)*ratio.bottom := by
      apply Nat.not_lt.mpr
      rw [prod,weights]
      simpa only [scaled,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
        Nat.mul_le_mul_right (rawProduct g pre) cont
    have nextSplit : light = (v::pre).reverse ++ todo := by simpa [List.append_assoc] using split
    have nodePerm : ((heavy++light.reverse)++rs) = (heavy++todo.reverse)++(v::av) := by
      simp [nextSplit,av,List.append_assoc]
    have nd : (v::av).Nodup := (List.nodup_append.mp (nodePerm ▸ allNodes)).2.1
    have vn : v ∉ av := (List.nodup_cons.mp nd).1
    have beta : b ≤ 2 := by
      have hm := number_mono (p:=fun a => g.touches v a ∧ ¬hit g av a) (q:=g.touches v)
        (fun _ hh => hh.1) g.anchors
      exact Nat.le_trans hm (two v (by simp [split]))
    have bm : b ∈ [0,1,2] := by simp; omega
    let nextU := min U (scaled-1)*(2^(g.raw v+b)+1)
    have nextPrec : cost g ((v::pre)++rs)=rawWeight g (v::pre)+(d+b) := by
      simp_all [cost_cons, rawWeight, b, av, List.map_cons] <;> omega
    have ctrl := ih (v::pre) nextSplit ((g.raw v,b)::chosen) (d+b) nextU (C+cost g av)
      nextPrec (clipped_step g vn upper proper) (by simp [av])
    have has : KS.Marked.Trace.mk rs.length C (chosen.reverse++placements g av (v::todo)) ∈
        [0,1,2].flatMap (fun β => anchorSearch rs.length C M (rawProduct g light) (rawWeight g light)
          ratio (todo.map g.raw) ((g.raw v,β)::chosen) (pre.length+1) (rawWeight g pre+g.raw v)
            (rawProduct g pre*(2^g.raw v+1)) (d+β) (min U (scaled-1)*(2^(g.raw v+β)+1)) (C+cost g av)) := by
      apply List.mem_flatMap.mpr
      refine ⟨b,bm,?_⟩
      simpa only [List.reverse_cons,List.append_assoc,List.nil_append,List.length_cons,List.cons_append,
        rawWeight,rawProduct,List.map_cons,List.sum_cons,List.prod_cons,Nat.add_comm (g.raw v),
        Nat.mul_comm (2^g.raw v+1),placements,av,b,nextU] using ctrl
    simp only [Nat.shiftLeft_eq] at ee
    rw [List.map_cons,anchorSearch]
    simpa only [ee,Bool.not_true,Bool.and_false,Bool.false_eq_true,if_false,lexp,pow2,Nat.one_shiftLeft,
      Nat.shiftLeft_eq,Nat.one_mul,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,noSeed,mass,
      false_or,or_false,scaled,av] using has

theorem anchor_search_admits (g : KS.PrefixMass.Graph V A) (light heavy rs : List V) {C M : Nat}
    (mem : (rs.length,C) ∈ bins)
    (rcap : residualCount g rs ≤ M) (hz : cost g rs=0)
    (free : ∀ x ∈ rs, ∀ y ∈ rs, ¬g.rules.requires x y)
    (two : ∀ v ∈ light, number (g.touches v) g.anchors ≤ 2)
    (heavyRanks : ∀ i (hi : i<(heavy.map g.raw).length),
      max 8 (rankBound rs.length C (light.length+i+1)) ≤ (heavy.map g.raw)[i])
    (allNodes : ((heavy++light.reverse)++rs).Nodup)
    (pos : 0 < light.length+heavy.length)
    (cuts : ProperCuts g light heavy rs C)
    (en : 2^(C+cost g ((heavy++light.reverse)++rs)) ≤ tightMass g ((heavy++light.reverse)++rs))
    (hi : tightMass g ((heavy++light.reverse)++rs) < 2^(C+cost g ((heavy++light.reverse)++rs))
       + 2^(C+cost g ((heavy++light.reverse)++rs)))
    (viol : 2^(heavy.length+light.length+rs.length) <
       population (tightMass g ((heavy++light.reverse)++rs))*2^C) :
    ⟨rs.length,C,placements g rs light⟩ ∈ anchorSearch rs.length C M
      (rawProduct g light) (rawWeight g light) (tailBound rs.length C light.length)
      (light.map g.raw) [] 0 0 1 0 M C := by
  have cap := KS.HeavyRanks.heavy_continuation_bound mem light.length (heavy.map g.raw) heavyRanks
  simp only [List.map_map,Function.comp_def] at cap
  have initial : tightMass g rs ≤ M := by rw [←residualCount_mass g rs hz free]; exact rcap
  have cert := complete_prefix (g:=g) (light:=light) (heavy:=heavy) (rs:=rs)
    (tailBound rs.length C light.length) rcap hz two cap allNodes pos cuts en hi viol
    light [] (by simp) [] 0 M C (by simp [hz,rawWeight]) (by simpa using initial) (by simp)
  simpa [rawWeight,rawProduct] using cert

end
end KS.AnchorAdmission

end

/-! ## GraphWords -/
section

namespace KS.GraphWords
open KS.Propagation (population)
open KS.PrefixMass KS.GraphRank KS.WeightAdmission KS.Scalar KS.Marked

private theorem prefix_violation (g : KS.PrefixMass.Graph V A) (u rs : List V) (C j : Nat)
    (viol : 2^(u.length+rs.length) < population (tightMass g (u++rs))*2^C) :
    2^((u.drop j).length+(u.take j).length+rs.length) <
      population (tightMass g (u.drop j ++ (u.take j ++ rs)))*2^C := by
  have perm : u.Perm (u.drop j ++ u.take j) := by
    have h := List.perm_append_comm (l₁ := u.take j) (l₂ := u.drop j)
    rwa [List.take_append_drop] at h
  have full := KS.GradeCounts.tightMass_perm g (perm.append_right rs)
  have len := perm.length_eq
  simp only [List.length_append,List.append_assoc] at len full
  rwa [←full,←len]

theorem rank_all (g : KS.PrefixMass.Graph V A) (u rs : List V) {C : Nat}
    (hz : cost g rs=0) (hM : residualCount g rs ≤ massFloor rs.length C)
    (positive : ∀ v ∈ u, 1 ≤ g.raw v)
    (ordered : (u.map g.raw).Pairwise (· ≤ ·))
    (two : ∀ v ∈ u, number (g.touches v) g.anchors ≤ 2)
    (viol : 2^(u.length+rs.length) < population (tightMass g (u++rs))*2^C)
    (i : Nat) (hi : i < (u.map g.raw).length) :
    rankBound rs.length C (i+1) ≤ (u.map g.raw)[i] := by
  have h : i < u.length := by simpa using hi
  have len : (u.take (i+1)).length = i+1 := by simp; omega
  have raw (v) (hv : v ∈ u.take (i+1)) : g.raw v ≤ (u.map g.raw)[i] := by
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hv
    have below : j≤ i := by omega
    have jfit : j < (u.map g.raw).length := by omega
    have eq' : (u.map g.raw)[j] = g.raw v := by
      rw [List.getElem_map]; simpa only [List.getElem_take] using congrArg g.raw eq
    rw [←eq']
    rcases Nat.lt_or_eq_of_le below with earlier|rfl
    · exact List.pairwise_iff_getElem.mp ordered j i jfit hi earlier
    · exact Nat.le_refl _
  have b := rankBound_of_violation g (u.drop (i+1)) (u.take (i+1)) rs hz
    (w := (u.map g.raw)[i]) (by simpa only [List.getElem_map] using positive u[i] (List.getElem_mem _))
    (by omega) raw (fun v hv => two v (List.mem_of_mem_take hv)) hM
    (prefix_violation g u rs C (i+1) viol)
  simpa only [len] using b

private theorem enough_mono {b d r t c : Nat} (le : b ≤ d)
    (old : enoughOnes b r t c=true) : enoughOnes d r t c=true := by
  apply (enoughOnes_spec ..).mpr
  have mono : (b+1).log2 ≤ (d+1).log2 := (Nat.le_log2 (by omega)).mpr
    (Nat.le_trans (Nat.log2_self_le (by omega)) (by omega))
  have prev := (enoughOnes_spec ..).mp old
  simp only [Nat.shiftLeft_eq] at prev ⊢
  exact Nat.lt_of_lt_of_le prev (Nat.mul_le_mul_right _ mono)

theorem enough_prefix (g : KS.PrefixMass.Graph V A) (u rs : List V) {C : Nat}
    (hz : cost g rs=0) (hM : residualCount g rs ≤ massFloor rs.length C)
    (two : ∀ v ∈ u, number (g.touches v) g.anchors ≤ 2)
    (viol : 2^(u.length+rs.length) < population (tightMass g (u++rs))*2^C)
    (j : Nat) (hj : j ≤ u.length) :
    enoughOnes ((massFloor rs.length C * num ((u.map g.raw).take j)) <<< (2*j))
      rs.length j C = true := by
  let pre := u.take j
  have len : pre.length = j := by simp [pre,Nat.min_eq_left hj]
  have touch : touched g pre ≤ 2*j := len ▸ anchor_cap g pre (fun v hv => two v (List.mem_of_mem_take hv))
  have test := enoughOnes_of_violation g (u.drop j) pre rs hz hM (prefix_violation g u rs C j viol)
  rw [len] at test
  apply enough_mono _ test
  have le := Nat.mul_le_mul_left (massFloor rs.length C * num (pre.map g.raw))
    (Nat.pow_le_pow_right (n:=2) (by decide) touch)
  simpa only [pre,num,List.map_take,List.map_map,Function.comp_def,Nat.shiftLeft_eq,
    Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using le

private theorem rank14 {r c : Nat} (mem : (r,c) ∈ bins) : 8 ≤ rankBound r c 14 := by
  obtain ⟨rmem,can⟩ := List.mem_filter.mp mem
  obtain ⟨a,ha,hc⟩ := List.mem_flatMap.mp rmem
  obtain ⟨b,hb,hab⟩ := List.mem_map.mp hc
  cases hab
  obtain ⟨ra,ne⟩ := List.mem_filter.mp ha
  exact (light_length_cutoff (List.mem_range.mp ra) (by simpa using ne)
    (List.mem_range.mp hb) can).1

theorem graph_word_survives (g : KS.PrefixMass.Graph V A) (light heavy rs : List V) {C : Nat}
    (mem : (rs.length,C) ∈ bins) (hz : cost g rs=0)
    (hM : residualCount g rs ≤ massFloor rs.length C)
    (free : ∀ x ∈ rs, ∀ y ∈ rs, ¬g.rules.requires x y)
    (nd : ((light++heavy)++rs).Nodup)
    (pos : ∀ v ∈ light++heavy, 1 ≤ g.raw v)
    (sorted : ((light++heavy).map g.raw).Pairwise (· ≤ ·))
    (small : ∀ v ∈ light, g.raw v < 8) (high : ∀ v ∈ heavy, 8 ≤ g.raw v)
    (two : ∀ v ∈ light++heavy, number (g.touches v) g.anchors ≤ 2)
    (en : 2^(C+cost g ((light++heavy)++rs)) ≤ tightMass g ((light++heavy)++rs))
    (viol : 2^((light++heavy).length+rs.length) < population (tightMass g ((light++heavy)++rs))*2^C)
    (t : Trace)
    (anchor : t ∈ anchorSearch rs.length C (massFloor rs.length C) (num (light.map g.raw))
      (light.map g.raw).sum (tailBound rs.length C light.length) (light.map g.raw)
      [] 0 0 1 0 (massFloor rs.length C) C) : t ∈ survivors rs.length C := by
  let u := light++heavy
  let ws := light.map g.raw
  let hs := heavy.map g.raw
  have ranks (i) (hi : i < (ws++hs).length) :
      rankBound rs.length C (i+1) ≤ (ws++hs)[i] := by
    simpa only [u,ws,hs,List.map_append] using rank_all g u rs hz hM pos sorted two viol i
      (by simpa only [u,List.map_append] using hi)
  have len : ws.length ≤ 13 := by
    apply Classical.byContradiction
    intro neg
    have bad : 13 < ws.length := by omega
    have index : 13 < (ws++hs).length := by simp; omega
    have cut := Nat.le_trans (rank14 mem) (ranks 13 index)
    rw [List.getElem_append_left bad] at cut
    have ⟨v,hv,hval⟩ := List.mem_map.mp (List.getElem_mem (l:=ws) (n:=13) bad)
    have lt := small v hv
    omega
  have prod := KS.AnchorAdmission.suffix_product_needed g u rs C nd en
  have old := (residualCount_mass g rs hz free).symm ▸ hM
  have reachable : 2^C * den (ws++hs) ≤ massFloor rs.length C * num (ws++hs) := by
    have b := Nat.le_trans prod (Nat.mul_le_mul_right (KS.AnchorAdmission.rawProduct g u) old)
    simpa only [hz,Nat.add_zero,den,num,KS.AnchorAdmission.rawWeight,KS.AnchorAdmission.rawProduct,
      u,ws,hs,List.map_append,List.map_map,Function.comp_def] using b
  apply word_reaches_survivors mem t ws hs len
  · intro w hw; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw; exact small v hv
  · intro w hw; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw; exact high v hv
  · intro w hw; have h : w ∈ u.map g.raw := by simpa only [u,List.map_append] using hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h; exact pos v hv
  · exact (List.pairwise_append.mp (by simpa only [List.map_append] using sorted)).1
  · exact ranks
  · exact reachable
  · intro j hj
    have fit : j+1 ≤ ws.length := by omega
    have test := enough_prefix g u rs hz hM two viol (j+1) (by simp [u,ws] at *; omega)
    simp only [u,List.map_append] at test
    change enoughOnes ((massFloor rs.length C * num ((ws++hs).take (j+1))) <<< (2*(j+1)))
      rs.length (j+1) C = true at test
    rwa [List.take_append_of_le_length fit] at test
  · simpa [ws] using anchor

end KS.GraphWords

end

/-! ## TraceAdmission -/
section

namespace KS.TraceAdmission
open KS.PrefixMass KS.Scalar KS.Marked

theorem sorted_light_heavy (g : KS.PrefixMass.Graph V A) (vs : List V) :
    ∃ light heavy : List V, (light++heavy).Perm vs ∧
      (light++heavy).Pairwise (fun x y => g.raw x ≤ g.raw y) ∧
      (∀ v ∈ light, g.raw v < 8) ∧ (∀ v ∈ heavy, 8 ≤ g.raw v) := by
  let cmp := fun x y : V => decide (g.raw x ≤ g.raw y)
  let ws := vs.mergeSort cmp
  have sorted : ws.Pairwise (fun x y => g.raw x ≤ g.raw y) := by
    have h := List.pairwise_mergeSort (le:=cmp)
      (by intro a b c h₁ h₂; simp [cmp] at *; omega)
      (by intro a b; simp [cmp]; omega) vs
    simpa only [cmp,decide_eq_true_eq] using h
  suffices split : ∀ ys : List V, ys.Pairwise (fun x y => g.raw x ≤ g.raw y) →
      ∃ l h, l++h=ys ∧ (∀ v ∈ l, g.raw v < 8) ∧ (∀ v ∈ h, 8 ≤ g.raw v) by
    obtain ⟨l,h,eq,lo,hi⟩ := split ws sorted
    exact ⟨l,h,eq ▸ List.mergeSort_perm _ _,eq ▸ sorted,lo,hi⟩
  intro ys order
  induction ys with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons v tail ih =>
    by_cases small : g.raw v < 8
    · obtain ⟨l,h,eq,lo,hi⟩ := ih (List.pairwise_cons.mp order).2
      exact ⟨v::l,h,by simp [eq],by simpa using And.intro small lo,hi⟩
    · refine ⟨[],v::tail,rfl,by simp,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact Nat.le_trans (by omega) ((List.pairwise_cons.mp order).1 x hx)

theorem listed {r c : Nat} {t : Trace} (bin : (r,c) ∈ bins)
    (h : t ∈ survivors r c) : t ∈ traces := by
  obtain ⟨rect,good⟩ := List.mem_filter.mp bin
  obtain ⟨a,ha,hpair⟩ := List.mem_flatMap.mp rect
  obtain ⟨b,hb,eq⟩ := List.mem_map.mp hpair
  cases eq
  have cutoff := List.mem_filter.mp ha
  have row : r ≠ 1 := by simpa using cutoff.2
  apply ((scalar_survivor_iff (List.mem_range.mp cutoff.1) row (List.mem_range.mp hb) t).mp _).1
  simpa [reported,good] using h

theorem graph_in_traces (g : KS.PrefixMass.Graph V A) (light heavy rs : List V) {C : Nat}
    (bin : (rs.length,C) ∈ bins) (hz : cost g rs = 0)
    (pack : KS.GraphRank.residualCount g rs ≤ packing rs.length)
    (free : ∀ x ∈ rs, ∀ y ∈ rs, ¬g.rules.requires x y)
    (nd : ((light++heavy)++rs).Nodup) (has : 0 < light.length+heavy.length)
    (positive : ∀ v ∈ light++heavy, 1 ≤ g.raw v)
    (sorted : ((light++heavy).map g.raw).Pairwise (· ≤ ·))
    (small : ∀ v ∈ light, g.raw v < 8) (high : ∀ v ∈ heavy, 8 ≤ g.raw v)
    (two : ∀ v ∈ light++heavy, number (g.touches v) g.anchors ≤ 2)
    (cuts : KS.AnchorAdmission.ProperCuts g light heavy rs C)
    (entry : 2^(C+cost g ((light++heavy)++rs)) ≤ tightMass g ((light++heavy)++rs))
    (upper : tightMass g ((light++heavy)++rs) < 2^(C+cost g ((light++heavy)++rs)) * 2)
    (viol : 2^((light++heavy).length+rs.length) <
      KS.Propagation.population (tightMass g ((light++heavy)++rs))*2^C) :
    (⟨rs.length,C,KS.AnchorAdmission.placements g rs light⟩ : Trace) ∈ traces := by
  have nz : heavy ≠ [] ∨ light ≠ [] := by
    by_contra! both
    simp [both.1,both.2] at has
  have below := cuts.below [] light (by simp) nz
  simp only [List.nil_append,hz,Nat.add_zero] at below
  rw [← KS.GraphRank.residualCount_mass g rs hz free] at below
  have cap : KS.GraphRank.residualCount g rs ≤ massFloor rs.length C :=
    Nat.le_min.mpr ⟨pack,by simpa [pow2,Nat.one_shiftLeft] using Nat.le_pred_of_lt below⟩
  have rank (i) (hi : i < (heavy.map g.raw).length) :
      max 8 (rankBound rs.length C (light.length+i+1)) ≤ (heavy.map g.raw)[i] := by
    have fits : light.length+i < ((light++heavy).map g.raw).length := by simp at *; omega
    have ord := KS.GraphWords.rank_all g (light++heavy) rs hz cap positive sorted two viol
      (light.length+i) fits
    simp only [List.map_append,List.getElem_append_right (by simp : (light.map g.raw).length ≤ light.length+i),
      List.length_map,Nat.add_sub_cancel_left] at ord
    exact Nat.max_le.mpr ⟨by simpa only [List.getElem_map] using high _ (List.getElem_mem (l:=heavy) (by simpa using hi)),ord⟩
  have rearrange : ((heavy++light.reverse)++rs).Perm ((light++heavy)++rs) :=
    ((List.Perm.append_left heavy (List.reverse_perm light)).trans List.perm_append_comm).append_right rs
  have mass := KS.GradeCounts.tightMass_perm g rearrange
  have scale := KS.GradeCounts.cost_perm g rearrange
  have anchor := KS.AnchorAdmission.anchor_search_admits g light heavy rs bin cap hz free
    (fun v hv => two v (List.mem_append_left _ hv)) rank (rearrange.nodup_iff.mpr nd) has cuts
    (by simpa only [mass,scale] using entry)
    (by simpa only [mass,scale,Nat.mul_two] using upper)
    (by simpa only [mass,List.length_append,Nat.add_comm heavy.length light.length] using viol)
  apply listed bin
  apply KS.GraphWords.graph_word_survives g light heavy rs bin hz cap free nd positive sorted small high two entry viol
  simpa only [KS.AnchorAdmission.rawProduct,KS.AnchorAdmission.rawWeight,KS.WeightAdmission.num,
    List.map_map,Function.comp_def] using anchor

theorem actual_trace_shape (g : KS.PrefixMass.Graph V A) (light rs : List V) (C : Nat)
    (listed : (⟨rs.length,C,KS.AnchorAdmission.placements g rs light⟩ : Trace) ∈ traces) :
    rs.length ≤ 6 ∧ C ≤ 5 ∧ 1 ≤ light.length ∧ light.length ≤ 4 ∧
      ∀ v ∈ light, g.raw v ≤ 3 := by
  have cert : traces.all (fun t => decide (t.residual ≤ 6 ∧ t.binade ≤ 5 ∧
      1 ≤ t.light.length ∧ t.light.length ≤ 4) && t.light.all (fun e => decide (e.1 ≤ 3))) = true := by decide
  have val := Bool.and_eq_true_iff.mp (List.all_eq_true.mp cert _ listed)
  have proj (av xs : List V) :
      (KS.AnchorAdmission.placements g av xs).map Prod.fst = xs.map g.raw := by
    induction xs generalizing av with
    | nil => rfl
    | cons x xs ih => simp [KS.AnchorAdmission.placements,ih]
  have len := congrArg List.length (proj rs light)
  simp only [List.length_map] at len
  obtain ⟨a,b,c,d⟩ := of_decide_eq_true val.1
  refine ⟨a,b,by simpa only [←len] using c,by simpa only [←len] using d,?_⟩
  intro v hv
  have inMap : g.raw v ∈ (KS.AnchorAdmission.placements g rs light).map Prod.fst := by
    rw [proj]; exact List.mem_map_of_mem hv
  obtain ⟨e,he,eq⟩ := List.mem_map.mp inMap
  exact eq ▸ of_decide_eq_true (List.all_eq_true.mp val.2 e he)

end KS.TraceAdmission

end

/-! ## ProperCuts -/
section

namespace KS.ProperCuts
open KS.PrefixMass KS.GradeCounts KS.AnchorAdmission
noncomputable section
open Classical

private def item (d : V) (xs : List V) (i : Nat) := xs[i]?.getD d
private def atCut (av xs : List V) (i : Nat) := (xs.take i).reverse ++ av

private structure Ordered (g : KS.PrefixMass.Graph V A) (av xs : List V) (d : V) : Prop where
  before : ∀ i j, i < j → j < xs.length → i+2 < xs.length →
    g.raw (item d xs i) ≤ g.raw (item d xs j)
  pair : ∀ i, i+2=xs.length →
    own g (item d xs i) (item d xs (i+1)) (atCut av xs i) ≤
    own g (item d xs (i+1)) (item d xs i) (atCut av xs i)

private theorem two_ordered (g : KS.PrefixMass.Graph V A) (av : List V) (d x y : V)
    (h : own g x y av ≤ own g y x av) : Ordered g av [x,y] d := by
  constructor
  · simp <;> omega
  · intro i hi
    have : i = 0 := by simpa using hi
    subst i; simpa [item,atCut] using h

private theorem atCut_cons (av : List V) (x : V) (xs : List V) (i : Nat) :
    atCut av (x::xs) (i+1) = atCut (x::av) xs i := by
  simp [atCut,List.append_assoc]

private theorem reorder_sorted (g : KS.PrefixMass.Graph V A) (d : V) (av xs : List V)
    (sorted : xs.Pairwise (fun x y => g.raw x ≤ g.raw y)) :
    ∃ ord : List V, ord.Perm xs ∧ Ordered g av ord d := by
  match xs with
  | [] => exact ⟨[],.nil,⟨by simp,by simp⟩⟩
  | [x] => exact ⟨[x],.refl _,⟨by simp,by simp⟩⟩
  | [x,y] =>
    by_cases h : own g x y av ≤ own g y x av
    · exact ⟨[x,y],.refl _,two_ordered g av d x y h⟩
    · exact ⟨[y,x],.swap _ _ _,two_ordered g av d y x (by omega)⟩
  | x::y::z::tail =>
    obtain ⟨ord,p,good⟩ := reorder_sorted g d (x::av) (y::z::tail) (List.pairwise_cons.mp sorted).2
    have len : ord.length = tail.length+2 := by simpa using p.length_eq
    refine ⟨x::ord,p.cons x,?_⟩
    constructor
    · intro i j ij bound early
      cases j with
      | zero => omega
      | succ j =>
        have jb : j < ord.length := by simpa using bound
        cases i with
        | zero =>
          have mem : ord[j] ∈ y::z::tail := p.mem_iff.mp (List.getElem_mem jb)
          simpa [item,List.getElem?_eq_getElem jb] using (List.pairwise_cons.mp sorted).1 _ mem
        | succ i =>
          apply good.before i j (by omega) jb
          simp only [List.length_cons] at early; omega
    · intro i eq
      cases i with
      | zero => simp at eq; omega
      | succ i =>
        change own g (item d ord i) (item d ord (i+1)) _ ≤ own g _ _ _
        rw [atCut_cons]; exact good.pair i (by simpa using eq)
termination_by xs.length

private theorem reorder (g : KS.PrefixMass.Graph V A) (d : V) (av xs : List V) :
    ∃ ord : List V, ord.Perm xs ∧ Ordered g av ord d := by
  let le := fun (x y : V) => decide (g.raw x ≤ g.raw y)
  have p := List.mergeSort_perm xs le
  have sorted := List.pairwise_mergeSort (le:=le)
    (fun a b c h k => by simpa [le] using Nat.le_trans (by simpa [le] using h) (by simpa [le] using k))
    (fun a b => by simp [le]; omega) xs
  obtain ⟨ord,q,good⟩ := reorder_sorted g d av (xs.mergeSort le) (by simpa [le] using sorted)
  exact ⟨ord,q.trans p,good⟩

private theorem split_perm (xs : List V) (i : Nat) :
    (xs.drop i ++ (xs.take i).reverse).Perm xs := by
  have h : (xs.drop i ++ (xs.take i).reverse).Perm (xs.take i ++ xs.drop i) :=
    (List.Perm.append_left _ (List.reverse_perm _)).trans List.perm_append_comm
  simpa using h

theorem no_seed (g : KS.PrefixMass.Graph V A) (av xs : List V) (C : Nat)
    (nonempty : xs ≠ []) (unique : (xs++av).Nodup)
    (two : ∀ v ∈ xs, number (g.touches v) g.anchors ≤ 2)
    (proper : ∀ missing chosen : List V, (missing++chosen).Perm xs → missing ≠ [] →
      tightMass g (chosen++av) < 2^(C+cost g (chosen++av)))
    (en : 2^(C+cost g (xs++av)) ≤ tightMass g (xs++av))
    (hi : tightMass g (xs++av) < 2^(C+cost g (xs++av))+2^(C+cost g (xs++av)))
    (viol : 2^(xs.length+av.length) < KS.Propagation.population (tightMass g (xs++av)) * 2^C) :
    ¬(6≤ C+cost g av ∧ (C+cost g av)*2^C ≤ 2^(av.length+1)) := by
  obtain ⟨x,mem⟩ := List.exists_mem_of_ne_nil xs nonempty
  obtain ⟨ord,perm,good⟩ := reorder g x av xs
  let last := ord.length-1
  have lengths := perm.length_eq
  have lenPos : 0 < xs.length := List.length_pos_iff.mpr nonempty
  have elen : last+1=ord.length := by dsimp [last]; omega
  let a := atCut av ord
  let v := item x ord
  have inside (i : Nat) (bound : i ≤ last) : i < ord.length := by omega
  have step (i : Nat) (_ : 0≤ i) (bound : i ≤ last) : a (i+1)=v i::a i := by
    have ib := inside i bound
    change (ord.take (i+1)).reverse++av = (ord[i]?.getD x)::((ord.take i).reverse++av)
    rw [List.take_succ_eq_append_getElem ib,List.getElem?_eq_getElem ib,List.reverse_append]
    rfl
  have sub (i : Nat) : (ord.drop i ++ a i).Perm (xs++av) := by
    simpa only [a,atCut,List.append_assoc] using ((split_perm ord i).trans perm).append_right av
  have fresh_ (i : Nat) (h : 0≤ i) (bound : i≤ last) : v i ∉ a i := by
    have unique' := (sub (i+1)).symm.nodup unique
    have nd := (List.nodup_append.mp unique').2.1
    rw [step i h bound] at nd
    exact (List.nodup_cons.mp nd).1
  have proper' (i : Nat) (_ : 0≤ i) (bound : i ≤ last) :
      tightMass g (a i) < 2^(C+cost g (a i)) := by
    apply proper (ord.drop i) (ord.take i).reverse ((split_perm ord i).trans perm)
    intro he
    have z := congrArg List.length he
    simp only [List.length_drop,List.length_nil] at z; omega
  have finalP : (a (last+1)).Perm (xs++av) := by simpa [elen] using sub (last+1)
  have F := tightMass_perm g finalP
  have K := cost_perm g finalP
  have geom := order_from_two_anchors g a v (t:=0) (last:=last) step
    (fun i _ bound => two _ (perm.mem_iff.mp (by simp [v,item,List.getElem?_eq_getElem (inside i bound)])))
    (fun i j _ ij bound head => good.before i j ij (inside j bound) (by omega))
    (fun i _ eq => by rw [←eq]; exact good.pair i (by omega))
  intro ⟨big,seed⟩
  have done_ := ordered_graph_seed g a v (C:=C) (r:=av.length) (Nat.zero_le last)
    step fresh_ proper' (by rwa [F,K]) (by rwa [F,K]) geom.1 geom.2
    (by simpa [a,atCut] using big) (by simpa [a,atCut,Nat.add_comm] using seed)
  rw [F,elen,lengths] at done_; omega

theorem of_minimal (g : KS.PrefixMass.Graph V A) (light heavy rs : List V) (C : Nat)
    (unique : ((heavy++light.reverse)++rs).Nodup)
    (two : ∀ v ∈ heavy++light.reverse, number (g.touches v) g.anchors ≤ 2)
    (proper : ∀ missing chosen : List V, (missing++chosen).Perm (heavy++light.reverse) →
      missing ≠ [] → tightMass g (chosen++rs) < 2^(C+cost g (chosen++rs)))
    (en : 2^(C+cost g ((heavy++light.reverse)++rs)) ≤ tightMass g ((heavy++light.reverse)++rs))
    (hi : tightMass g ((heavy++light.reverse)++rs) < 2^(C+cost g ((heavy++light.reverse)++rs))
        + 2^(C+cost g ((heavy++light.reverse)++rs)))
    (viol : 2^(heavy.length+light.length+rs.length) <
      KS.Propagation.population (tightMass g ((heavy++light.reverse)++rs)) * 2^C) :
    AnchorAdmission.ProperCuts g light heavy rs C := by
  have shape (pre todo : List V) (split : light=pre.reverse++todo) :
      (heavy++todo.reverse)++pre = heavy++light.reverse := by
    simp [split,List.append_assoc]
  have rem (todo : List V) (nonempty : heavy≠[] ∨ todo≠[]) : heavy++todo.reverse ≠ [] := by
    simp; intro h; exact nonempty.resolve_left (by simpa using h)
  constructor
  · intro pre todo split nonempty
    exact proper (heavy++todo.reverse) pre ((shape pre todo split) ▸ List.Perm.refl _) (rem todo nonempty)
  · intro pre todo split nonempty seed
    have s := shape pre todo split
    have full : (heavy++todo.reverse)++(pre++rs) = (heavy++light.reverse)++rs := by
      rw [←List.append_assoc,s]
    have handle := no_seed g (pre++rs) (heavy++todo.reverse) C (rem todo nonempty)
      (by rwa [full]) (fun v hv => two _ (by rw [←s]; exact List.mem_append_left _ hv))
      (fun missing chosen p ne => by
        have pp : (missing++(chosen++pre)).Perm (heavy++light.reverse) := by
          rw [←s,←List.append_assoc]; exact p.append_right pre
        simpa only [List.append_assoc] using proper missing (chosen++pre) pp ne)
      (by rwa [full]) (by rwa [full])
      (by simpa [full,split,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using viol)
    exact handle (by simpa [Nat.add_comm] using seed)

end
end KS.ProperCuts

end

/-! ## AbsorbedMass -/
section

namespace KS.AbsorbedMass
open KS.PrefixMass KS.PortGeometry
noncomputable section
open Classical

def absorb (g : KS.PrefixMass.Graph V A) (move : V → A → Prop) : KS.PrefixMass.Graph V A where
  rules := g.rules
  raw := fun v => g.raw v + number (move v) g.anchors
  anchors := g.anchors
  touches := fun v a => g.touches v a ∧ ¬ move v a

structure Valid (g : KS.PrefixMass.Graph V A) (move : V → A → Prop) (av : List V) : Prop where
  touched : ∀ v ∈ av, ∀ a, move v a → g.touches v a
  exclusive : ∀ v ∈ av, ∀ u ∈ av, v ≠ u → ∀ a, move v a → g.touches u a → g.rules.conflict v u

private theorem num_none (p : V → Prop) (s : List V) (h : ∀ v ∈ s, ¬p v) :
    number p s = 0 := by
  induction s <;> grind [number]

private theorem num_unique (p : V → Prop) (s : List V) (nd : s.Nodup)
    {v : V} (hv : v ∈ s) (singleton : ∀ w ∈ s, p w ↔ w = v) : number p s = 1 := by
  induction s with
  | nil => contradiction
  | cons u us ih =>
    obtain ⟨hn,hnd⟩ := List.nodup_cons.mp nd
    by_cases eq : u=v
    · subst u
      have no := num_none p us (fun w hw h => hn (((singleton w (by simp [hw])).mp h) ▸ hw))
      simp [number,no,(singleton v (by simp)).mpr rfl]
    · have no : ¬p u := fun x => eq ((singleton u (by simp)).mp x)
      have inTail : v∈us := (List.mem_cons.mp hv).resolve_left (Ne.symm eq)
      simp [number,no,ih hnd inTail (fun w hw => singleton w (by simp [hw]))]

private theorem anchor_split (g : KS.PrefixMass.Graph V A) (move : V → A → Prop) (av s : List V)
    (valid : Valid g move av) (sub : s.Sublist av) (nd : s.Nodup) (ok : relaxed g av s) (a : A) :
    (if hit g s a then 1 else 0) = number (fun v => move v a) s +
      (if hit (absorb g move) s a then 1 else 0) := by
  by_cases ex : ∃ v ∈ s, move v a
  · obtain ⟨v,hv,yes⟩ := ex
    have touch := valid.touched v (sub.mem hv) a yes
    have only (w) (hw : w ∈ s) (ht : g.touches w a) : w = v := by
      by_contra ne
      exact ok.1 v hv w hw (valid.exclusive v (sub.mem hv) w (sub.mem hw) (Ne.symm ne) a yes ht)
    have one := num_unique (fun w => move w a) s nd hv (fun w hw =>
      ⟨fun h => only w hw (valid.touched w (sub.mem hw) a h),fun eq => eq ▸ yes⟩)
    have gone : ¬hit (absorb g move) s a := by
      rintro ⟨w,hw,near,nmov⟩
      exact nmov (only w hw near ▸ yes)
    simp [one,gone,show hit g s a from ⟨v,hv,touch⟩]
  · have zero := num_none (fun w => move w a) s (fun w hw h => ex ⟨w,hw,h⟩)
    have iff : hit (absorb g move) s a ↔ hit g s a :=
      ⟨fun ⟨w,hw,h,_⟩ => ⟨w,hw,h⟩,fun ⟨w,hw,h⟩ => ⟨w,hw,h,fun m => ex ⟨w,hw,m⟩⟩⟩
    simp [zero,iff]

private theorem add_counts (move : V → A → Prop) (s : List V) (a : A) (as : List A) :
    (s.map (fun v => number (move v) (a::as))).sum =
      number (fun v => move v a) s + (s.map (fun v => number (move v) as)).sum := by
  induction s with
  | nil => rfl
  | cons v s ih =>
    simp only [List.map_cons,List.sum_cons,number] at *
    omega

private theorem sum_zero (s : List V) : (s.map (fun _ => (0:Nat))).sum = 0 := by
  induction s <;> simp_all

private theorem anchor_total (g : KS.PrefixMass.Graph V A) (move : V → A → Prop) (av s : List V)
    (valid : Valid g move av) (sub : s.Sublist av) (nd : s.Nodup) (ok : relaxed g av s) (zs : List A) :
    number (hit g s) zs = (s.map (fun v => number (move v) zs)).sum +
      number (hit (absorb g move) s) zs := by
  induction zs with
  | nil => simpa [number] using (sum_zero s).symm
  | cons z zs ih =>
    rw [add_counts]
    change (if hit g s z then 1 else 0)+number (hit g s) zs =
      _+((if hit (absorb g move) s z then 1 else 0)+_)
    rw [anchor_split g move av s valid sub nd ok z,ih]
    omega

theorem admissible_cost (g : KS.PrefixMass.Graph V A) (move : V → A → Prop) (av s : List V)
    (valid : Valid g move av) (sub : s.Sublist av) (nd : s.Nodup) (ok : relaxed g av s) :
    cost g s = cost (absorb g move) s := by
  have totals := anchor_total g move av s valid sub nd ok g.anchors
  have add : (s.map (absorb g move).raw).sum =
      (s.map g.raw).sum + (s.map (fun v => number (move v) g.anchors)).sum := by
    clear totals valid sub nd ok
    induction s with
    | nil => rfl
    | cons v s ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [ih]
      change (g.raw v + number (move v) g.anchors) + _ = _
      omega
  unfold cost
  rw [add,totals]; change _ = _ + number (hit (absorb g move) s) g.anchors; omega

theorem mass_eq (g : KS.PrefixMass.Graph V A) (move : V → A → Prop) (av : List V)
    (valid : Valid g move av) (nd : av.Nodup) (B : Nat) :
    mass g B av = mass (absorb g move) B av := by
  unfold mass
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  have sub := sublist_of_choice hs
  by_cases ok : relaxed g av s
  · have ok' : relaxed (absorb g move) av s := ok
    simp only [term,if_pos ok,if_pos ok',admissible_cost g move av s valid sub (sub.nodup nd) ok]
  · have ok' : ¬ relaxed (absorb g move) av s := ok
    simp only [term,if_neg ok,if_neg ok']

section geometry

def containedAt (p z : P × Interval) : Prop := p.1=z.1 ∧ KS.Absorption.contains p.2 z.2

private theorem inside_meets {x a : P × Interval} (h : containedAt x a) : locatedMeet x a := by
  obtain ⟨eq,le,ge⟩ := h
  exact ⟨eq, by have ordered := a.2.ordered; unfold meet; omega⟩

private theorem share_meets {x y a : P × Interval} (inside : containedAt x a) (other : locatedMeet y a) :
    locatedMeet x y := by
  obtain ⟨eq,le,ge⟩ := inside
  obtain ⟨eq',left,right⟩ := other
  exact ⟨eq.trans eq'.symm, by unfold meet; omega⟩

def containedIn (g : KS.PrefixMass.Graph V A) (p : V → P × Interval) (z : A → P × Interval)
    (u : List V) (v : V) (a : A) : Prop :=
  v ∈ u ∧ a ∈ g.anchors ∧ containedAt (p v) (z a)

private theorem number_zero_at {f : A → Prop} {as : List A} (zero : number f as=0)
    {a : A} (mem : a ∈ as) : ¬f a := by
  induction as with
  | nil => contradiction
  | cons b bs ih =>
    change (if f b then 1 else 0) + number f bs = 0 at zero
    rcases List.mem_cons.mp mem with rfl | h
    · intro yes; simp [yes] at zero
    · exact ih (by omega) h

private theorem residual_no_touches (g : KS.PrefixMass.Graph V A) (rs : List V) (zero : cost g rs=0)
    {v : V} (hv : v∈rs) {a : A} (ha : a∈g.anchors) : ¬g.touches v a := by
  unfold cost at zero
  exact fun t => number_zero_at (f:=hit g rs) (by omega) ha ⟨v,hv,t⟩

theorem residual_cost (g : KS.PrefixMass.Graph V A) (p : V → P × Interval) (z : A → P × Interval)
    (u rs : List V) (disjoint : ∀ v ∈ rs, v ∉ u) :
    cost (absorb g (containedIn g p z u)) rs = cost g rs := by
  have rawEq : rs.map (absorb g (containedIn g p z u)).raw = rs.map g.raw := by
    apply List.map_congr_left
    intro v hv
    change g.raw v + number _ _ = g.raw v
    rw [num_none _ _ (fun a _ h => disjoint v hv h.1),Nat.add_zero]
  have hitEq : hit (absorb g (containedIn g p z u)) rs = hit g rs := by
    funext a
    apply propext
    exact ⟨fun ⟨v,hv,t,_⟩ => ⟨v,hv,t⟩,
      fun ⟨v,hv,t⟩ => ⟨v,hv,t,fun h => disjoint v hv h.1⟩⟩
  unfold cost
  rw [rawEq,hitEq]
  rfl

theorem residual_zero (g : KS.PrefixMass.Graph V A) (p : V → P × Interval) (z : A → P × Interval)
    (u rs : List V) (disjoint : ∀ v ∈ rs, v ∉ u) (zero : cost g rs = 0) :
    cost (absorb g (containedIn g p z u)) rs = 0 :=
  (residual_cost g p z u rs disjoint).trans zero

theorem valid_arena (g : KS.PrefixMass.Graph V A) (p : V → P × Interval) (z : A → P × Interval) (u rs : List V)
    (zero : cost g rs=0)
    (rep : ∀ v ∈ u, ∀ a ∈ g.anchors, g.touches v a ↔ locatedMeet (p v) (z a))
    (conflict : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → locatedMeet (p i) (p j) → g.rules.conflict i j) :
    Valid g (containedIn g p z u) (u++rs) := by
  refine ⟨fun v _ a h => (rep v h.1 a h.2.1).mpr (inside_meets h.2.2),?_⟩
  intro v _ w hw ne a h t
  rcases List.mem_append.mp hw with hw | hw
  · exact conflict _ h.1 _ hw ne (share_meets h.2.2 ((rep _ hw a h.2.1).mp t))
  · exact (residual_no_touches g rs zero hw h.2.1 t).elim

private def onPath (x : P × Interval) (z : A → P × Interval) (as : List A) : List Interval :=
  (as.filter (fun a => decide (x.1=(z a).1))).map (fun a => (z a).2)

private theorem projected_number (x : P × Interval) (z : A → P × Interval) (as : List A)
    (q : A → Prop) (f : Interval → Prop)
    (equiv : ∀ a ∈ as, q a ↔ x.1=(z a).1 ∧ f (z a).2) :
    number q as = KS.Absorption.tally f (onPath x z as) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have ih' := ih (fun b hb => equiv _ (by simp [hb]))
    have e := equiv a (by simp)
    by_cases same : x.1=(z a).1
    · by_cases good : f (z a).2
      · simp [number,e.mpr ⟨same,good⟩,onPath,same,KS.Absorption.tally,KS.Absorption.sumL,
          KS.Absorption.oneIf,good] at ih' ⊢
        exact ih'
      · have no : ¬q a := fun yes => good (e.mp yes).2
        simp [number,no,onPath,same,KS.Absorption.tally,KS.Absorption.sumL,KS.Absorption.oneIf,good] at ih' ⊢
        exact ih'
    · have no : ¬q a := fun yes => same (e.mp yes).1
      simpa [number,no,onPath,same] using ih'

private theorem onPath_disjoint (x : P × Interval) (z : A → P × Interval) (as : List A)
    (d : as.Pairwise (fun a b => ¬locatedMeet (z a) (z b))) :
    (onPath x z as).Pairwise (fun a b => ¬meet a b) := by
  induction as with
  | nil => simp [onPath]
  | cons a as ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp d
    by_cases same : x.1=(z a).1
    · simp only [onPath,List.filter_cons,same,decide_true,↓reduceIte,List.map_cons,List.pairwise_cons]
      refine ⟨?_,by simpa only [onPath,same] using ih rest⟩
      intro i hi close
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
      obtain ⟨old,other⟩ := List.mem_filter.mp hb
      exact first b old ⟨of_decide_eq_true other,close⟩
    · simpa [onPath,same] using ih rest

theorem at_most_two (g : KS.PrefixMass.Graph V A) (p : V → P × Interval) (z : A → P × Interval)
    (u : List V) {v : V} (hv : v∈u)
    (disjoint : g.anchors.Pairwise (fun a b => ¬locatedMeet (z a) (z b)))
    (rep : ∀ a ∈ g.anchors, g.touches v a ↔ locatedMeet (p v) (z a)) :
    number ((absorb g (containedIn g p z u)).touches v) g.anchors ≤ 2 := by
  apply le_trans (le_of_eq (projected_number (p v) z g.anchors _
    (KS.Absorption.stays (p v).2) (fun a ha => ?_)))
    (KS.Absorption.at_most_two_remain _ _ (onPath_disjoint _ _ _ disjoint))
  change g.touches v a ∧ ¬containedIn g p z u v a ↔ _
  rw [rep _ ha]
  simp only [containedIn,containedAt,hv,ha,true_and,locatedMeet,KS.Absorption.stays]
  tauto

theorem positive_after (g : KS.PrefixMass.Graph V A) (p : V → P × Interval) (z : A → P × Interval)
    (u : List V) {v : V} (hv : v∈u)
    (disjoint : g.anchors.Pairwise (fun a b => ¬locatedMeet (z a) (z b)))
    (rep : ∀ a ∈ g.anchors, g.touches v a ↔ locatedMeet (p v) (z a))
    (three : g.raw v=0 → 3 ≤ number (g.touches v) g.anchors) :
    0 < (absorb g (containedIn g p z u)).raw v := by
  change 0 < g.raw v + number _ _
  by_cases zero : g.raw v = 0
  · have old := projected_number (p v) z g.anchors (g.touches v) (meet (p v).2) rep
    have gainEq := projected_number (p v) z g.anchors (containedIn g p z u v)
      (KS.Absorption.contains (p v).2) (fun a ha => by simp [containedIn,containedAt,hv,ha])
    have gain := KS.Absorption.raises_zero_of_three _ _ (onPath_disjoint _ _ _ disjoint)
      (old ▸ three zero)
    omega
  · omega
end geometry

theorem tight_scaled (g : KS.PrefixMass.Graph V A) (move : V → A → Prop) (av : List V)
    (valid : Valid g move av) (nd : av.Nodup) :
    tightMass g av * 2^(cost (absorb g move) av) =
      tightMass (absorb g move) av * 2^(cost g av) := by
  let g' := absorb g move
  have e := mass_eq g move av valid nd (cost g av + cost g' av)
  rw [mass_scale g av _ (Nat.le_refl _),Nat.add_comm (cost g av),mass_scale g' av _ (Nat.le_refl _)] at e
  exact e

theorem population_eq (g : KS.PrefixMass.Graph V A) (move : V → A → Prop) (av : List V)
    (valid : Valid g move av) (nd : av.Nodup) :
    KS.Propagation.population (tightMass g av) = KS.Propagation.population (tightMass (absorb g move) av) := by
  have e := congrArg KS.Propagation.population (tight_scaled g move av valid nd)
  simpa only [Nat.mul_comm (tightMass g av),Nat.mul_comm (tightMass (absorb g move) av),KS.Propagation.population_scale] using e

theorem crosses_iff (g : KS.PrefixMass.Graph V A) (move : V → A → Prop) (av : List V)
    (valid : Valid g move av) (nd : av.Nodup) (C : Nat) :
    2^(C+cost g av) ≤ tightMass g av ↔
    2^(C+cost (absorb g move) av) ≤ tightMass (absorb g move) av := by
  let g' := absorb g move
  have e := tight_scaled g move av valid nd
  simp only [Nat.pow_add]
  constructor
  · intro le
    have h := Nat.mul_le_mul_right (2^(cost g' av)) le
    rw [e] at h
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (cost g av))
    simpa [g',Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
  · intro le
    have h := Nat.mul_le_mul_right (2^(cost g av)) le
    rw [←e] at h
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (cost g' av))
    simpa [g',Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

theorem proper_iff (g : KS.PrefixMass.Graph V A) (move : V → A → Prop) (av : List V)
    (valid : Valid g move av) (nd : av.Nodup) (C : Nat) :
    tightMass g av < 2^(C+cost g av) ↔ tightMass (absorb g move) av < 2^(C+cost (absorb g move) av) := by
  simpa only [not_le] using not_congr (crosses_iff g move av valid nd C)

end
end KS.AbsorbedMass

end

/-! ## Coverage -/
section

namespace KS.Coverage
open KS.PrefixMass KS.PortGeometry KS.AbsorbedMass KS.GraphRank KS.GradeCounts
open KS.Propagation (population)

theorem interval_graph_trace (g : KS.PrefixMass.Graph V A) (p : V → P × Interval) (z : A → P × Interval)
    (u rs : List V) (nd : (u++rs).Nodup) (has : u ≠ []) (hz : cost g rs=0)
    (ne : rs.length ≠ 1) (pack : residualCount g rs ≤ KS.ZeroPacking.H rs.length)
    (zero : ∀ v ∈ u, g.raw v=0 → 3 ≤ degree g v)
    (free : ∀ x ∈ rs, ∀ y ∈ rs, ¬g.rules.requires x y)
    (as : g.anchors.Pairwise (fun a b => ¬locatedMeet (z a) (z b)))
    (rep : ∀ v a, g.touches v a ↔ locatedMeet (p v) (z a))
    (conflict : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → locatedMeet (p i) (p j) → g.rules.conflict i j)
    (C : Nat)
    (proper : ∀ missing chosen : List V, (missing++chosen).Perm u → missing ≠ [] →
      tightMass g (chosen++rs) < 2^(C+cost g (chosen++rs)))
    (enters : 2^(C+cost g (u++rs)) ≤ tightMass g (u++rs))
    (upper : tightMass g (u++rs) < 2^((C+1)+cost g (u++rs)))
    (viol : 2^(u.length+rs.length) < population (tightMass g (u++rs))*2^C) :
    let g' := absorb g (containedIn g p z u)
    ∃ light heavy : List V, (light++heavy).Perm u ∧
      ((light++heavy).map g'.raw).Pairwise (· ≤ ·) ∧
      (∀ v ∈ light, g'.raw v < 8) ∧ (∀ v ∈ heavy, 8 ≤ g'.raw v) ∧
      (⟨rs.length,C,KS.AnchorAdmission.placements g' rs light⟩ : KS.Marked.Trace) ∈ KS.Marked.traces := by
  let move := containedIn g p z u
  let g' := absorb g move
  have valid := valid_arena g p z u rs hz (fun v _ a _ => rep v a) conflict
  have bin := KS.Admission.graph_in_bins g p z u rs (List.nodup_append.mp nd).1 hz ne as rep conflict pack zero enters viol
  obtain ⟨light,heavy,order,sort0,small,high⟩ := KS.TraceAdmission.sorted_light_heavy g' u
  have sorted : ((light++heavy).map g'.raw).Pairwise (· ≤ ·) := List.pairwise_map.mpr sort0
  refine ⟨light,heavy,order,sorted,small,high,?_⟩
  have complete := order.append_right rs
  have perm : (heavy++light.reverse).Perm (light++heavy) :=
    (List.Perm.append_left heavy (List.reverse_perm light)).trans List.perm_append_comm
  have orig := perm.trans order
  have selValid (av : List V) (within : ∀ v ∈ av, v ∈ u++rs) : Valid g move av :=
    ⟨fun v hv a => valid.touched v (within v hv) a,
     fun v hv w hw => valid.exclusive v (within v hv) w (within w hw)⟩
  have postEntry : 2^(C+cost g' (u++rs)) ≤ tightMass g' (u++rs) :=
    (crosses_iff g move _ valid nd C).mp enters
  have postUpper : tightMass g' (u++rs) < 2^((C+1)+cost g' (u++rs)) :=
    Nat.lt_of_not_ge (fun h => (Nat.not_le_of_lt upper) ((crosses_iff g move _ valid nd (C+1)).mpr h))
  have postViol : 2^(u.length+rs.length) < population (tightMass g' (u++rs))*2^C := by
    rw [←population_eq g move _ valid nd]; exact viol
  have preCut (missing chosen : List V) (eq : (missing++chosen).Perm u) (unavailable : missing ≠ []) :
      tightMass g' (chosen++rs) < 2^(C+cost g' (chosen++rs)) := by
    have q : (missing++(chosen++rs)).Perm (u++rs) := by simpa only [List.append_assoc] using eq.append_right rs
    have sub := List.sublist_append_right missing (chosen++rs)
    have ok := selValid _ (fun v hv => q.mem_iff.mp (sub.mem hv))
    have unique := (q.nodup_iff.mpr nd).sublist sub
    exact Nat.lt_of_not_ge (fun h => (Nat.not_le_of_lt (proper _ _ eq unavailable))
      ((crosses_iff g move _ ok unique C).mpr h))
  have two (v) (hv : v ∈ u) : number (g'.touches v) g'.anchors ≤ 2 :=
    at_most_two g p z u hv as (fun a _ => rep v a)
  have positive (v) (hv : v ∈ u) : 1 ≤ g'.raw v :=
    positive_after g p z u hv as (fun a _ => rep v a) (zero v hv)
  have eqPower (a : Nat) : 2^((C+1)+a) = 2^(C+a)*2 := by rw [show C+1+a=C+a+1 by omega,Nat.pow_succ]
  rw [eqPower] at postUpper
  have whole := orig.append_right rs
  have cuts := KS.ProperCuts.of_minimal g' light heavy rs C (whole.nodup_iff.mpr nd)
    (fun v hv => two v (orig.mem_iff.mp hv)) (fun m s q => preCut m s (q.trans orig))
    (by simpa only [cost_perm g' whole,tightMass_perm g' whole] using postEntry)
    (by simpa only [cost_perm g' whole,tightMass_perm g' whole,Nat.mul_two] using postUpper)
    (by simpa only [tightMass_perm g' whole,←order.length_eq,List.length_append,Nat.add_comm light.length heavy.length] using postViol)
  apply KS.TraceAdmission.graph_in_traces g' light heavy rs bin
  · exact residual_zero g p z u rs (fun v hrs hu => (List.nodup_append.mp nd).2.2 v hu v hrs rfl) hz
  · change residualCount g rs ≤ KS.Scalar.packing rs.length
    simpa [KS.Scalar.packing,KS.ZeroPacking.H] using pack
  · exact free
  · exact complete.nodup_iff.mpr nd
  · have h : 0 < u.length := List.length_pos_iff.mpr has
    simpa only [←order.length_eq,List.length_append] using h
  · exact fun v hv => positive v (order.mem_iff.mp hv)
  · exact sorted
  · exact small
  · exact high
  · exact fun v hv => two v (order.mem_iff.mp hv)
  · exact cuts
  · simpa only [tightMass_perm g' complete,cost_perm g' complete] using postEntry
  · simpa only [tightMass_perm g' complete,cost_perm g' complete] using postUpper
  · simpa only [tightMass_perm g' complete,order.length_eq] using postViol

end KS.Coverage

end

/-! ## LayoutVerdict -/
section

namespace KS.LayoutVerdict
open KS.PrefixMass KS.Propagation KS.AnchorAdmission
noncomputable section
open Classical

theorem placement_length (g : KS.PrefixMass.Graph V A) (av ls : List V) :
    (placements g av ls).length = ls.length := by
  induction ls generalizing av with
  | nil => rfl
  | cons v ls ih => simp [placements,ih]

theorem heavy_cap (g : KS.PrefixMass.Graph V A) (light heavy rs : List V) {C : Nat}
    (listed : (⟨rs.length,C,placements g rs light⟩ : KS.Marked.Trace) ∈ KS.Marked.traces)
    (bin : (rs.length,C) ∈ KS.Scalar.bins)
    (ranks : ∀ i (hi : i<(heavy.map g.raw).length),
      max 8 (KS.Scalar.rankBound rs.length C (light.length+i+1)) ≤ (heavy.map g.raw)[i]) :
    50*rawProduct g heavy ≤ 51*2^rawWeight g heavy := by
  have cap := KS.HeavyRanks.heavy_continuation_bound bin light.length _ ranks
  have tail := KS.Scalar.trace_tail_bound listed
  simp only [placement_length] at tail
  change 0 < (KS.Scalar.tailBound rs.length C light.length).bottom ∧
    50*(KS.Scalar.tailBound rs.length C light.length).top ≤
        51*(KS.Scalar.tailBound rs.length C light.length).bottom at tail
  simp only [List.map_map,Function.comp_def] at cap
  apply Nat.le_of_mul_le_mul_right _ tail.1
  calc
    _ = 50 * ((KS.Scalar.tailBound rs.length C light.length).bottom * rawProduct g heavy) := by ac_rfl
    _ ≤ 50 * ((KS.Scalar.tailBound rs.length C light.length).top * 2^rawWeight g heavy) :=
      Nat.mul_le_mul_left _ cap
    _ ≤ _ := by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
      (Nat.mul_le_mul_right (2^rawWeight g heavy) tail.2)

theorem heavy_cap_of_graph (g : KS.PrefixMass.Graph V A) (light heavy rs : List V) {C : Nat}
    (listed : (⟨rs.length,C,placements g rs light⟩ : KS.Marked.Trace) ∈ KS.Marked.traces)
    (bin : (rs.length,C) ∈ KS.Scalar.bins)
    (hz : cost g rs=0) (bounded : KS.GraphRank.residualCount g rs ≤ KS.Scalar.massFloor rs.length C)
    (positive : ∀ v ∈ light++heavy, 1 ≤ g.raw v)
    (sorted : ((light++heavy).map g.raw).Pairwise (· ≤ ·))
    (high : ∀ v ∈ heavy, 8 ≤ g.raw v)
    (two : ∀ v ∈ light++heavy, number (g.touches v) g.anchors ≤ 2)
    (viol : 2^((light++heavy).length+rs.length) <
      population (tightMass g ((light++heavy)++rs))*2^C) :
    50*rawProduct g heavy ≤ 51*2^rawWeight g heavy := by
  apply heavy_cap g light heavy rs listed bin
  intro i hi
  have fit : light.length+i < ((light++heavy).map g.raw).length := by simp at *; omega
  have ord := KS.GraphWords.rank_all g (light++heavy) rs hz bounded positive sorted two viol
    (light.length+i) fit
  simp only [List.map_append,List.getElem_append_right (by simp : (light.map g.raw).length ≤ light.length+i),
    List.length_map,Nat.add_sub_cancel_left] at ord
  exact Nat.max_le.mpr ⟨by simpa only [List.getElem_map] using high _ (List.getElem_mem (l:=heavy) (by simpa using hi)),ord⟩

theorem product_needed (g : KS.PrefixMass.Graph V A) (todo heavy av : List V) (C : Nat)
    (nd : (heavy++(todo.reverse++av)).Nodup)
    (entry : 2^(C+cost g (heavy++(todo.reverse++av))) ≤ tightMass g (heavy++(todo.reverse++av)))
    (cap : 50*rawProduct g heavy ≤ 51*2^rawWeight g heavy) :
    2^(C+cost g av)*(KS.Layouts.factor (placements g av todo)).2 ≤
      tightMass g av*(KS.Layouts.factor (placements g av todo)).1 := by
  induction todo generalizing av with
  | nil =>
    have cont := continuation_needed g heavy [] av (C:=C) (U:=tightMass g av)
      ⟨51,50⟩ (by simpa using nd) (by simpa using entry) (Nat.le_refl _) cap
    simpa [placements,KS.Layouts.factor,rawWeight,rawProduct] using cont
  | cons v todo ih =>
    have step := ih (v::av) (by simpa [List.append_assoc] using nd)
      (by simpa [List.append_assoc] using entry)
    have nd' : ((heavy++todo.reverse)++(v::av)).Nodup := by simpa [List.append_assoc] using nd
    have nv := (List.nodup_cons.mp (List.nodup_append.mp nd').2.1).1
    let w := g.raw v + fresh g v av
    let q := KS.Layouts.factor (placements g (v::av) todo)
    have weight : 2^(C+cost g (v::av)) = 2^(C+cost g av)*2^w := by
      rw [cost_cons,←Nat.add_assoc,Nat.pow_add]
    rw [weight] at step
    have next := next_numerator g nv
    change 2^(C+cost g av)*(2^w*q.2) ≤ tightMass g av*((2^w+1)*q.1)
    calc
      _ = (2^(C+cost g av)*2^w)*q.2 := by ac_rfl
      _ ≤ tightMass g (v::av)*q.1 := step
      _ ≤ (tightMass g av*(2^w+1))*q.1 := Nat.mul_le_mul_right _ next
      _ = _ := by ac_rfl

theorem actual_prefix (g : KS.PrefixMass.Graph V A) (light heavy rs : List V) {C : Nat}
    (nd : ((heavy++light.reverse)++rs).Nodup)
    (cuts : ProperCuts g light heavy rs C)
    (entry : 2^(C+cost g ((heavy++light.reverse)++rs)) ≤ tightMass g ((heavy++light.reverse)++rs))
    (viol : 2^(heavy.length+light.length+rs.length) <
      population (tightMass g ((heavy++light.reverse)++rs))*2^C)
    (cap : 50*rawProduct g heavy ≤ 51*2^rawWeight g heavy)
    (pre todo : List V) (split : light=pre.reverse++todo)
    (rows : List Nat) (terms : List KS.Layouts.Term) (W D : Nat)
    (prec : W+D=cost g (pre++rs))
    (num : KS.Layouts.value rows (W+D) terms=tightMass g (pre++rs)) :
    KS.Layouts.verdict rows rs.length C pre.length W D terms (placements g (pre++rs) todo) ≠ some true := by
  let av := pre++rs
  have whole : (heavy++light.reverse)++rs = heavy++(todo.reverse++av) := by
    simp [av,split,List.append_assoc]
  have prod := product_needed g todo heavy av C (whole ▸ nd) (whole ▸ entry) cap
  have E : W+D+C = C+cost g av := by dsimp [av]; omega
  have num' : KS.Layouts.value rows (W+D) terms=tightMass g av := num
  change KS.Layouts.verdict rows rs.length C pre.length W D terms (placements g av todo) ≠ some true
  by_cases more : heavy ≠ [] ∨ todo ≠ []
  · have below := cuts.below pre todo split more
    have seed := cuts.noSeed pre todo split more
    change tightMass g av < 2^(C+cost g av) at below
    change ¬(6≤ C+cost g av ∧ (C+cost g av)*2^C ≤ 2^(rs.length+pre.length+1)) at seed
    simp only [KS.Layouts.verdict,num',E,Nat.not_le_of_lt below,↓reduceIte,
      Bool.and_eq_true,decide_eq_true_eq,Nat.shiftLeft_eq,seed,Nat.not_lt_of_ge prod]
    decide
  · have hn : heavy=[] := Classical.byContradiction (fun h => more (.inl h))
    have tn : todo=[] := Classical.byContradiction (fun h => more (.inr h))
    subst heavy; subst todo
    have eq : light.reverse=pre := by simp [split]
    have len : light.length=pre.length := by simp [split]
    have en : 2^(C+cost g av) ≤ tightMass g av := by simpa [eq,av] using entry
    have bad : 2^(rs.length+pre.length) < population (tightMass g av)*2^C := by
      simpa [eq,av,len,Nat.add_comm pre.length rs.length] using viol
    simp only [KS.Layouts.verdict,num',E,en,↓reduceIte,placements,List.isEmpty_nil,
      Bool.not_true,Bool.false_or,Nat.shiftLeft_eq,Nat.not_le_of_lt bad,decide_false]
    decide

end
end KS.LayoutVerdict

end

/-! ## LayoutLabels -/
section

namespace KS.LayoutLabels
open KS.PrefixMass KS.Propagation
noncomputable section
open Classical

def code (p : A → Prop) : List A → Nat
  | [] => 0
  | x::xs => (if p x then 1 else 0) + 2*code p xs

theorem code_bit (p : A → Prop) (xs : List A) (i : Nat) :
    (code p xs).testBit i = decide (∃ h : i < xs.length, p xs[i]) := by
  induction xs generalizing i with
  | nil => simp [code]
  | cons a xs ih =>
    cases i with
    | zero => by_cases h : p a <;> simp [code,h,Nat.add_mod]
    | succ i =>
      rw [Nat.testBit_succ,code]
      have half : ((if p a then 1 else 0) + 2*code p xs)/2 = code p xs := by split <;> omega
      rw [half,ih]
      simp

theorem code_lt (p : A → Prop) (xs : List A) : code p xs < 2^xs.length := by
  induction xs with
  | nil => simp [code]
  | cons a xs ih => simp only [code,List.length_cons,Nat.pow_succ]; split <;> omega

theorem population_code (p : A → Prop) (xs : List A) : population (code p xs) = number p xs := by
  induction xs with
  | nil => simp [code,number]
  | cons x xs ih =>
    rw [population_step,code,number]
    by_cases h : p x
    · rw [if_pos h,show (1+2*code p xs)/2=code p xs by omega,ih]; omega
    · rw [if_neg h,show (0+2*code p xs)/2=code p xs by omega,ih]; omega

theorem number_length (p : A → Prop) (xs : List A) : number p xs = (xs.filter (fun x => decide (p x))).length := by
  induction xs with
  | nil => rfl
  | cons a as ih => by_cases h : p a <;> simp [number,h,ih,Nat.add_comm]

theorem code_append (p : A → Prop) (xs ys : List A) :
    code p (xs++ys) = code p xs ||| (code p ys <<< xs.length) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,code_bit,code_bit,code_bit]
  by_cases hi : i < xs.length
  · have hsum : i < xs.length + ys.length := by omega
    simp [hi,hsum,Nat.not_le.mpr hi,List.getElem_append_left]
  · have cmp := Nat.le_of_not_gt hi
    by_cases inY : i-xs.length < ys.length
    · have ix : i < xs.length+ys.length := by omega
      simp [hi,cmp,inY,ix,List.getElem_append_right]
    · have ix : ¬i < xs.length+ys.length := by omega
      simp [hi,cmp,inY,ix]

theorem code_all (p : A → Prop) (xs : List A) (h : ∀ x ∈ xs, p x) :
    code p xs = 2^xs.length - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [code_bit,Nat.testBit_two_pow_sub_one]
  by_cases hi : i< xs.length <;> simp [hi,fun hj => h _ (List.getElem_mem hj)]

theorem code_none (p : A → Prop) (xs : List A) (h : ∀ x ∈ xs, ¬p x) : code p xs=0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [code_bit]
  simp [fun hi => h _ (List.getElem_mem hi)]

theorem code_at [DecidableEq A] (p : A → Prop) {xs : List A} {x : A} (mem : x ∈ xs) :
    (code p xs).testBit (xs.idxOf x) = decide (p x) := by
  rw [code_bit]
  simp [List.idxOf_lt_length_of_mem mem]

def Seen (g : KS.PrefixMass.Graph V A) (av : List V) (old : List A) : Prop :=
  old.Perm (g.anchors.filter (fun a => decide (hit g av a)))

def newly (g : KS.PrefixMass.Graph V A) (av : List V) (v : V) :=
  g.anchors.filter (fun a => decide (g.touches v a ∧ ¬hit g av a))

private theorem partition (xs : List A) (p q : A → Bool) :
    ((xs.filter p) ++ xs.filter (fun a => q a && !p a)).Perm
      (xs.filter (fun a => p a || q a)) := by
  induction xs <;> grind

theorem seen_step (g : KS.PrefixMass.Graph V A) (av : List V) (old : List A) (v : V)
    (ok : Seen g av old) : Seen g (v::av) (old++newly g av v) := by
  apply (ok.append_right _).trans
  have h := partition g.anchors (fun a => decide (hit g av a)) (fun a => decide (g.touches v a))
  have a : (fun a => decide (g.touches v a ∧ ¬hit g av a)) =
      (fun a => decide (g.touches v a) && !decide (hit g av a)) := by funext a; by_cases j : hit g av a <;> simp [j]
  have b : (fun a => decide (hit g (v::av) a)) =
      (fun a => decide (hit g av a) || decide (g.touches v a)) := by
        funext a
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true,decide_eq_true_eq]
        simp [hit,or_comm]
  simpa only [newly,a,b] using h

theorem fresh_length (g : KS.PrefixMass.Graph V A) (av : List V) (v : V) :
    (newly g av v).length = fresh g v av := by simp [newly,fresh,number_length]

theorem seen_length (g : KS.PrefixMass.Graph V A) (av : List V) (old : List A) (ok : Seen g av old) :
    old.length = number (hit g av) g.anchors := ok.length_eq.trans (number_length _ _).symm

theorem new_mask (g : KS.PrefixMass.Graph V A) (av : List V) (old : List A) (v : V) :
    code (g.touches v) (old++newly g av v) =
      ((2^fresh g v av-1) <<< old.length) ||| code (g.touches v) old := by
  rw [code_append,code_all _ (newly g av v) (fun a ha => (of_decide_eq_true (p:=g.touches v a ∧ ¬hit g av a) (List.mem_filter.mp ha).2).1),
    fresh_length,Nat.or_comm]

theorem old_mask (g : KS.PrefixMass.Graph V A) (av : List V) (old : List A) (v : V) {x : V} (hx : x ∈ av) :
    code (g.touches x) (old++newly g av v) = code (g.touches x) old := by
  rw [code_append,code_none _ (newly g av v) (fun a ha hx' => (of_decide_eq_true (p:=g.touches v a ∧ ¬hit g av a) (List.mem_filter.mp ha).2).2 ⟨x,hx,hx'⟩)]
  simp

theorem seen_count (g : KS.PrefixMass.Graph V A) (av : List V) (old : List A) (ok : Seen g av old) (p : A → Prop) :
    number p old = number p (g.anchors.filter (fun a => decide (hit g av a))) := by
  simp only [number_length]
  exact (ok.filter _).length_eq

private theorem split_count (p q : A → Prop) (xs : List A) :
    number p (xs.filter (fun a => decide (q a))) + number (fun a => p a ∧ ¬q a) xs =
    number p xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases a : p x <;> by_cases b : q x <;> simp [number,a,b] at * <;> omega

theorem shared_plus_fresh (g : KS.PrefixMass.Graph V A) (av : List V) (old : List A) (v : V) (ok : Seen g av old) :
    population (code (g.touches v) old) + fresh g v av = number (g.touches v) g.anchors := by
  rw [population_code,seen_count g av old ok]
  exact split_count (g.touches v) (hit g av) g.anchors

theorem selection_population (g : KS.PrefixMass.Graph V A) (av : List V) (old : List A) (ok : Seen g av old)
    (s : List V) (sub : ∀ v ∈ s, v ∈ av) :
    population (KS.LayoutTerms.unionMask (fun v => code (g.touches v) old) s) =
      number (hit g s) g.anchors := by
  have un : KS.LayoutTerms.unionMask (fun v => code (g.touches v) old) s = code (hit g s) old := by
    apply Nat.eq_of_testBit_eq; intro i; apply Bool.eq_iff_iff.mpr
    simp only [KS.LayoutTerms.unionMask_bit,code_bit,decide_eq_true_eq]
    constructor
    · rintro ⟨v,hv,hi,t⟩; exact ⟨hi,v,hv,t⟩
    · rintro ⟨hi,v,hv,t⟩; exact ⟨v,hv,hi,t⟩
  have count := split_count (hit g s) (hit g av) g.anchors
  have nowhere (a : A) : ¬(hit g s a ∧ ¬hit g av a) := by
    rintro ⟨⟨v,hv,t⟩,no⟩; exact no ⟨v,sub v hv,t⟩
  rw [number_length (fun a => hit g s a ∧ ¬hit g av a)] at count
  simpa only [un,population_code,seen_count g av old ok] using
    (by simpa [nowhere] using count : number (hit g s) (g.anchors.filter (fun a => decide (hit g av a))) =
      number (hit g s) g.anchors)

end
end KS.LayoutLabels

end

/-! ## LayoutDescent -/
section

namespace KS.LayoutDescent
open KS.PrefixMass KS.Propagation KS.Layouts KS.LayoutLabels KS.AnchorAdmission
noncomputable section
open Classical

def nextTerms (terms : List Term) (depth D w b shared clashes : Nat) : List Term :=
  terms ++ ((terms.filter (fun t => (t.used &&& clashes) == 0)).map
    (fun t => { used := t.used ||| (1 <<< depth),
                anchors := t.anchors ||| (((2^b-1) <<< D) ||| shared),
                raw := t.raw+w }))

abbrev prefixTerms (g : KS.PrefixMass.Graph V A) (idx : V → Nat) (pre : List V) (old : List A) : List Term :=
  KS.LayoutTerms.terms g idx (fun v => code (g.touches v) old) pre

def Numerators (g : KS.PrefixMass.Graph V A) (idx : V → Nat) (light rs : List V) (rows : List Nat) : Prop :=
  ∀ pre todo : List V, light=pre.reverse++todo → ∀ old : List A, Seen g (pre++rs) old →
    value rows (rawWeight g pre+old.length) (prefixTerms g idx pre old) = tightMass g (pre++rs)

def Children (g : KS.PrefixMass.Graph V A) (idx : V → Nat) (light rs : List V) : Prop :=
  ∀ (pre : List V) (v : V) (tail : List V), light=pre.reverse++(v::tail) →
    ∀ old : List A, Seen g (pre++rs) old → ∃ shared clashes : Nat,
      shared < 2^old.length ∧ population shared + fresh g v (pre++rs) ≤ 2 ∧ clashes < 2^pre.length ∧
      prefixTerms g idx (v::pre) (old++newly g (pre++rs) v) =
        nextTerms (prefixTerms g idx pre old) pre.length old.length (g.raw v) (fresh g v (pre++rs)) shared clashes

private theorem seed_seen (g : KS.PrefixMass.Graph V A) (rs : List V) (hz : cost g rs=0) : Seen g rs [] := by
  have h : number (hit g rs) g.anchors=0 := by unfold cost at hz; omega
  rw [number_length] at h
  unfold Seen
  rw [List.length_eq_zero_iff.mp h]

theorem prefix_precision (g : KS.PrefixMass.Graph V A) (pre rs : List V) (old : List A)
    (seen : Seen g (pre++rs) old) (hz : cost g rs=0) : rawWeight g pre+old.length=cost g (pre++rs) := by
  have z : (rs.map g.raw).sum=0 := by unfold cost at hz; omega
  simp only [rawWeight,seen_length _ _ _ seen,cost,List.map_append,List.sum_append,z,Nat.add_zero]

private theorem checked_child (rows : List Nat) {r c depth W D w b : Nat} {terms : List Term}
    {later : List (Nat×Nat)} (parent : tree rows r c depth W D terms ((w,b)::later)=true)
    (bad : verdict rows r c depth W D terms ((w,b)::later) ≠ some true)
    (shared clashes : Nat) (hs : shared < 2^D) (hb : population shared+b ≤ 2)
    (hc : clashes < 2^depth) :
    tree rows r c (depth+1) (W+w) (D+b) (nextTerms terms depth D w b shared clashes) later=true := by
  rw [tree] at parent
  cases e : verdict rows r c depth W D terms ((w,b)::later) with
  | some x => cases x <;> simp_all
  | none =>
    simp only [e] at parent
    have hit := List.all_eq_true.mp parent shared (List.mem_range.mpr hs)
    rw [if_neg (Nat.not_lt.mpr hb)] at hit
    exact List.all_eq_true.mp hit clashes (List.mem_range.mpr hc)

theorem close (g : KS.PrefixMass.Graph V A) (idx : V → Nat) (light heavy rs : List V) {C : Nat}
    (rows : List Nat) (hz : cost g rs=0)
    (nd : ((heavy++light.reverse)++rs).Nodup)
    (cuts : ProperCuts g light heavy rs C)
    (entry : 2^(C+cost g ((heavy++light.reverse)++rs)) ≤ tightMass g ((heavy++light.reverse)++rs))
    (viol : 2^(heavy.length+light.length+rs.length) <
      population (tightMass g ((heavy++light.reverse)++rs))*2^C)
    (cap : 50*rawProduct g heavy ≤ 51*2^rawWeight g heavy)
    (numerators : Numerators g idx light rs rows) (children : Children g idx light rs)
    (checked : tree rows rs.length C 0 0 0 [⟨0,0,0⟩] (placements g rs light)=true) : False := by
  have descend (todo pre : List V) (split : light=pre.reverse++todo) (old : List A)
      (seen : Seen g (pre++rs) old)
      (node : tree rows rs.length C pre.length (rawWeight g pre) old.length (prefixTerms g idx pre old)
        (placements g (pre++rs) todo)=true) : False := by
    have no := KS.LayoutVerdict.actual_prefix g light heavy rs nd cuts entry viol cap pre todo split
      rows (prefixTerms g idx pre old) (rawWeight g pre) old.length
      (prefix_precision g pre rs old seen hz) (numerators pre todo split old seen)
    induction todo generalizing pre old with
    | nil =>
      rw [placements,tree] at node
      cases e : verdict rows rs.length C pre.length (rawWeight g pre) old.length (prefixTerms g idx pre old) [] with
      | none => simp [e] at node
      | some b => cases b <;> simp_all [placements]
    | cons v tail ih =>
      obtain ⟨shared,clashes,hs,hb,hc,next⟩ := children pre v tail split old seen
      let av := pre++rs
      have child := checked_child rows node no shared clashes hs hb hc
      have nextSeen := seen_step g av old v seen
      have nextSplit : light=(v::pre).reverse++tail := by simpa [List.append_assoc] using split
      have nextNode : tree rows rs.length C (v::pre).length (rawWeight g (v::pre))
          (old++newly g av v).length (prefixTerms g idx (v::pre) (old++newly g av v)) (placements g ((v::pre)++rs) tail)=true := by
        simp only [List.length_cons,List.length_append,fresh_length,rawWeight,List.map_cons,List.sum_cons]
        rw [Nat.add_comm (g.raw v),next]
        exact child
      apply ih (v::pre) nextSplit (old++newly g av v) nextSeen nextNode
      exact KS.LayoutVerdict.actual_prefix g light heavy rs nd cuts entry viol cap (v::pre) tail nextSplit
        rows _ _ _ (prefix_precision g _ _ _ nextSeen hz) (numerators _ _ nextSplit _ nextSeen)
  apply descend light [] (by simp) [] (by simpa using seed_seen g rs hz)
  simpa [prefixTerms,rawWeight] using checked

end
end KS.LayoutDescent

end

/-! ## LayoutStep -/
section

namespace KS.LayoutStep
open KS.PrefixMass KS.LayoutDescent KS.LayoutTerms KS.LayoutLabels
noncomputable section
open Classical

private theorem masks_congr (s : List V) {a b : V → Nat} (eq : ∀ v ∈ s, a v=b v) :
    unionMask a s=unionMask b s := by
  induction s <;> grind [unionMask]

private theorem prefix_stable (g : KS.PrefixMass.Graph V A) (idx : V → Nat) (pre rs : List V) (old : List A) (v : V) :
    prefixTerms g idx pre (old++newly g (pre++rs) v) = prefixTerms g idx pre old := by
  unfold prefixTerms terms
  apply List.map_congr_left
  intro s hs
  have sub := sublist_of_choice (List.mem_filter.mp hs).1
  simp only [termOf]
  rw [masks_congr s (fun x hx => old_mask g (pre++rs) old v (List.mem_append_left _ (sub.mem hx)))]

theorem children [DecidableEq V] (g : KS.PrefixMass.Graph V A) (light rs : List V) (nd : light.Nodup)
    (two : ∀ v ∈ light, number (g.touches v) g.anchors ≤ 2) :
    Children g (fun v => light.idxOf v) light rs := by
  intro pre v tail split old ok
  let av := pre++rs
  let shared := code (g.touches v) old
  let clashes := code (g.rules.conflict v) pre.reverse
  have distinct := split ▸ nd
  have nv : v ∉ pre.reverse :=
    fun mem => (List.nodup_append.mp distinct).2.2 _ mem _ (List.mem_cons_self) rfl
  have idx : light.idxOf v = pre.length := by simp [split,List.idxOf_append_of_notMem nv]
  have edges (x) (hx : x ∈ pre) : clashes.testBit (light.idxOf x) = true ↔ g.rules.conflict v x := by
    have h : x ∈ pre.reverse := by simpa using hx
    rw [split,List.idxOf_append_of_mem h]
    simp [clashes,code_at _ h]
  have near := new_mask g av old v
  have enter := terms_cons g (fun x => light.idxOf x) (fun x => code (g.touches x) (old++newly g av v))
    pre v pre.length old.length (fresh g v av) shared clashes idx near edges
  refine ⟨shared,clashes,code_lt _ _,?_,by simpa [clashes] using code_lt (g.rules.conflict v) pre.reverse,?_⟩
  · exact (shared_plus_fresh g av old v ok) ▸ two v (by simp [split])
  · change prefixTerms g _ (v::pre) (old++newly g av v) = _
    simpa only [nextTerms, prefix_stable g (fun x => light.idxOf x) pre rs old v, av] using enter

end
end KS.LayoutStep

end

/-! ## LayoutRows -/
section

namespace KS.LayoutRows
open KS.PrefixMass KS.LayoutMass KS.LayoutTerms KS.LayoutLabels
noncomputable section
open Classical

def row (g : KS.PrefixMass.Graph V A) (light z : List V) : Nat :=
  code (fun x => ∃ y ∈ z, g.rules.conflict x y) light

def rows (g : KS.PrefixMass.Graph V A) (light rs : List V) : List Nat :=
  (families g rs).map (row g light)

theorem row_compatible [DecidableEq V] (g : KS.PrefixMass.Graph V A) (light z s : List V)
    (ins : ∀ x ∈ s, x ∈ light) :
    row g light z &&& unionMask (fun x => 2^(light.idxOf x)) s = 0 ↔ Compatible g s z := by
  rw [Nat.and_comm,used_clear_iff]
  constructor
  · intro clear x hx y hy edge
    have h := clear x hx
    rw [row,code_at _ (ins _ hx)] at h
    have none : ¬(∃ y ∈ z, g.rules.conflict x y) := by simpa using h
    exact none ⟨y,hy,edge⟩
  · intro ok x hx
    rw [row,code_at _ (ins _ hx)]
    simpa using (show ¬(∃ y ∈ z, g.rules.conflict x y) from fun ⟨y,hy,edge⟩ => ok x hx y hy edge)

private theorem empty_choice (xs : List V) : [] ∈ choices xs := by
  induction xs with
  | nil => simp [choices]
  | cons x xs ih => simp [choices,ih]

theorem row_nil (g : KS.PrefixMass.Graph V A) (light : List V) : row g light [] = 0 :=
  code_none _ _ (by simp)

theorem rows_length (g : KS.PrefixMass.Graph V A) (light rs : List V) :
    (rows g light rs).length = GraphRank.residualCount g rs := by
  simp only [rows,List.length_map]
  apply Eq.symm
  exact GraphRank.residualCount_filter g rs _ (fun _ => decide_eq_true_iff)

theorem zero_mem (g : KS.PrefixMass.Graph V A) (light rs : List V) : 0 ∈ rows g light rs := by
  exact List.mem_map.mpr ⟨[],List.mem_filter.mpr ⟨empty_choice _,by simp [Independent]⟩,
    row_nil g light⟩

theorem sorted_rows (g : KS.PrefixMass.Graph V A) (light rs : List V) :
    ∃ rest : List Nat, (0::rest).Perm (rows g light rs) ∧ rest.Pairwise (· ≤ ·) ∧
      (∀ k∈rest, k < 2^light.length) ∧ rest.length+1 = GraphRank.residualCount g rs := by
  let other := (rows g light rs).erase 0
  let le := fun (x y : Nat) => decide (x≤ y)
  let sorted := other.mergeSort le
  have p : sorted.Perm other := List.mergeSort_perm _ _
  have q : (0::sorted).Perm (rows g light rs) :=
    (p.cons 0).trans (List.perm_cons_erase (zero_mem g light rs)).symm
  refine ⟨sorted,q,?_,?_,q.length_eq.trans (rows_length g light rs)⟩
  · have h := List.pairwise_mergeSort (le:=le)
      (fun a b c h k => by simpa [le] using Nat.le_trans (by simpa [le] using h) (by simpa [le] using k))
      (fun a b => by simp [le]; omega) other
    simpa [le,sorted] using h
  · intro k hk
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp (q.mem_iff.mp (List.mem_cons_of_mem 0 hk))
    exact code_lt _ _

theorem singleton_allowed (g : KS.PrefixMass.Graph V A) (light rs : List V) (i : Nat)
    (hi : i< light.length) (actual : List Nat) (p : actual.Perm (rows g light rs)) :
    Layouts.allowed actual (1 <<< i) = compatibleCount g rs [light[i]] := by
  unfold Layouts.allowed compatibleCount
  rw [(p.filter _).length_eq]
  unfold rows
  rw [List.filter_map,List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro z _
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,beq_iff_eq,decide_eq_true_eq]
  have set : unionMask (fun _ : V => 2^i) [light[i]] = 1 <<< i := by simp [unionMask,Nat.one_shiftLeft]
  rw [Nat.and_comm,←set,used_clear_iff]
  simp [row,code_bit,hi,Compatible]

theorem terms_value_eq_mass [DecidableEq V] (g : KS.PrefixMass.Graph V A) (light pos rs : List V)
    (old : List A) (seen : Seen g (pos++rs) old) (ins : ∀ x ∈ pos, x ∈ light)
    (actual : List Nat) (rp : actual.Perm (rows g light rs))
    (zero : cost g rs=0)
    (free : ∀ x ∈ pos++rs, ∀ y ∈ pos++rs, ¬g.rules.requires x y) (e : Nat) :
    Layouts.value actual e (terms g light.idxOf (fun v => code (g.touches v) old) pos) =
      mass g e (pos++rs) := by
  apply value_eq_mass g pos rs e zero free _ _ (termOf g light.idxOf (fun v => code (g.touches v) old))
    (row g light) (.refl _) rp (fun _ _ => rfl)
  · intro s hs
    exact selection_population g (pos++rs) old seen s
      (fun v hv => List.mem_append_left _ ((sublist_of_choice (List.mem_filter.mp hs).1).mem hv))
  · intro s hs z _
    exact row_compatible g light z s (fun x hx => ins x ((sublist_of_choice (List.mem_filter.mp hs).1).mem hx))

theorem terms_value_eq_tightMass [DecidableEq V] (g : KS.PrefixMass.Graph V A) (light pos rs : List V)
    (old : List A) (seen : Seen g (pos++rs) old) (ins : ∀ x ∈ pos, x ∈ light)
    (actual : List Nat) (rp : actual.Perm (rows g light rs))
    (zero : cost g rs=0)
    (free : ∀ x ∈ pos++rs, ∀ y ∈ pos++rs, ¬g.rules.requires x y) :
    Layouts.value actual (cost g (pos++rs)) (terms g light.idxOf (fun v => code (g.touches v) old) pos) =
      tightMass g (pos++rs) :=
  terms_value_eq_mass g light pos rs old seen ins actual rp zero free _

end
end KS.LayoutRows

end

/-! ## LayoutExtremal -/
section

namespace KS.LayoutExtremal
open KS.PrefixMass KS.LayoutTerms KS.LayoutMass
noncomputable section
open Classical

private def count (vs : List V) (p : List V → Prop) : Nat :=
  ((choices vs).filter (fun s => decide (p s))).length

private theorem cons_count (x : V) (vs : List V) (p : List V → Prop) :
    count (x::vs) p = count vs p + count vs (fun s => p (x::s)) := by
  simp [count,choices,List.filter_map,Function.comp_def]

private theorem count_ext (xs : List V) {p q : List V → Prop}
    (eq : ∀ s∈choices xs, p s ↔ q s) : count xs p=count xs q := by
  apply congrArg List.length
  exact List.filter_congr (fun s hs => by simp [eq s hs])

private theorem count_perm (p : List V → Prop) {u v : List V} (pm : u.Perm v)
    (inv : ∀ {s t : List V}, s.Perm t → (p s ↔ p t)) : count u p=count v p := by
  induction pm generalizing p <;> grind [cons_count]

private theorem choices_length (vs : List V) : (choices vs).length = 2^vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [choices,ih,Nat.pow_succ]; omega

private theorem count_cap (vs : List V) (p : List V → Prop) : count vs p ≤ 2^vs.length := by
  rw [←choices_length]; exact List.length_filter_le ..

private theorem count_zero (vs : List V) (p : List V → Prop) (bad : ∀ s, ¬p s) :
    count vs p=0 := by simp [count,bad]

private theorem independent_perm (g : KS.PrefixMass.Graph V A) {s t : List V} (pm : s.Perm t) :
    Independent g s ↔ Independent g t := by
  constructor
  · exact fun h x hx y hy => h x (pm.mem_iff.mpr hx) y (pm.mem_iff.mpr hy)
  · exact fun h x hx y hy => h x (pm.mem_iff.mp hx) y (pm.mem_iff.mp hy)

private theorem compat_perm (g : KS.PrefixMass.Graph V A) (v : V) {s t : List V} (pm : s.Perm t) :
    Compatible g [v] s ↔ Compatible g [v] t := by
  constructor
  · exact fun h x hx y hy => h x hx y (pm.mem_iff.mpr hy)
  · exact fun h x hx y hy => h x hx y (pm.mem_iff.mp hy)

private theorem count_compatible (g : KS.PrefixMass.Graph V A) (rs : List V) (v : V) :
    compatibleCount g rs [v] = count rs (fun s => Independent g s ∧ Compatible g [v] s) := by
  unfold compatibleCount families count
  rw [List.filter_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro s _
  apply Bool.eq_iff_iff.mpr
  simp [and_comm]

private theorem pair_cap (a b : V) (tail : List V) (p : List V → Prop)
    (bad : ∀ s, ¬p (a::b::s)) :
    count (a::b::tail) p ≤ 3*2^tail.length := by
  simp only [cons_count]
  have zero := count_zero tail (fun s => p (a::b::s)) bad
  have h0 := count_cap tail p
  have h1 := count_cap tail (fun s => p (a::s))
  have h2 := count_cap tail (fun s => p (b::s))
  omega

private theorem disjoint_edge (g : KS.PrefixMass.Graph V A) (x : V) (ys : List V)
    (less : count (x::ys) (Independent g) < 2^ys.length) :
    ∃ a ∈ ys, ∃ b ∈ ys, g.rules.conflict a b := by
  apply Classical.byContradiction
  intro no
  have every : ∀ s∈choices ys, Independent g s := by
    intro s hs a ha b hb near
    have sub := sublist_of_choice hs
    exact no ⟨a,sub.mem ha,b,sub.mem hb,near⟩
  have eq := count_ext ys (q:=fun _ => True) (fun s hs => iff_true_intro (every s hs))
  have all : count ys (fun _ => True) = 2^ys.length := by
    unfold count
    rw [List.filter_eq_self.mpr (by simp)]
    exact choices_length ys
  rw [all] at eq
  rw [cons_count] at less
  change count ys (Independent g) = 2^ys.length at eq
  omega

theorem extremal_loss (g : KS.PrefixMass.Graph V A) (rs : List V) (v : V)
    (size : (rs.length=5 ∧ (families g rs).length=15) ∨
      (rs.length=6 ∧ (families g rs).length=27)) :
    (families g rs).length-compatibleCount g rs [v]=0 ∨
      3 ≤ (families g rs).length-compatibleCount g rs [v] := by
  by_cases blocked : ∃ x∈rs, g.rules.conflict v x
  · obtain ⟨x,hx,vx⟩ := blocked
    obtain ⟨xs,ys,split⟩ := List.append_of_mem hx
    let without := xs++ys
    have pm : rs.Perm (x::without) := by rw [split]; exact List.perm_middle
    have len := pm.length_eq
    simp only [List.length_cons] at len
    have full : count (x::without) (Independent g) = (families g rs).length :=
      (count_perm (Independent g) pm (independent_perm g)).symm
    have small : count (x::without) (Independent g) < 2^without.length := by
      grind only
    obtain ⟨a,ha,b,hb,ab⟩ := disjoint_edge g x without small
    have ne : b≠a := fun h => g.rules.irreflexive a (h ▸ ab)
    obtain ⟨ps,qs,splitA⟩ := List.append_of_mem ha
    let rest := ps++qs
    have ma : without.Perm (a::rest) := by rw [splitA]; exact List.perm_middle
    have hb' := (List.mem_cons.mp (ma.mem_iff.mp hb)).resolve_left ne
    obtain ⟨ls,ts,splitB⟩ := List.append_of_mem hb'
    let tail := ls++ts
    have mb : rest.Perm (b::tail) := by rw [splitB]; exact List.perm_middle
    have order := pm.trans ((ma.trans (mb.cons a)).cons x)
    let ok := fun s => Independent g s ∧ Compatible g [v] s
    have eq := (count_compatible g rs v).trans (count_perm ok order
      (fun h => and_congr (independent_perm g h) (compat_perm g v h)))
    rw [cons_count] at eq
    have zero := count_zero (a::b::tail) (fun s => ok (x::s))
      (fun s h => h.2 v (by simp) x (by simp) vx)
    have bound := pair_cap a b tail ok (fun s h => h.1 a (by simp) b (by simp) ab)
    have ll := order.length_eq
    simp only [List.length_cons] at ll
    right
    rcases size with ⟨n,m⟩ | ⟨n,m⟩
    · have : tail.length = 2 := by omega
      rw [this] at bound; omega
    · have : tail.length = 3 := by omega
      rw [this] at bound; omega
  · left
    have all : ∀ s∈families g rs, Compatible g [v] s := by
      intro s hs a ha b hb near
      have eq : a=v := by simpa using ha
      exact blocked ⟨b,(sublist_of_choice (List.mem_filter.mp hs).1).mem hb,eq ▸ near⟩
    have same : (families g rs).filter (fun s => decide (Compatible g [v] s)) = families g rs :=
      List.filter_eq_self.mpr (fun s hs => decide_eq_true (all s hs))
    simp [compatibleCount,same]

theorem eligible (g : KS.PrefixMass.Graph V A) (rs light : List V) (t : KS.Marked.Trace) (rows : List Nat)
    (rlen : t.residual=rs.length) (llen : t.light.length=light.length)
    (size : rows.length=(families g rs).length)
    (single : ∀ i (hi : i < light.length),
      KS.Layouts.allowed rows (1 <<< i) = compatibleCount g rs [light[i]]) :
    KS.Layouts.extremalOK t rows=true := by
  unfold KS.Layouts.extremalOK
  by_cases ex : KS.Layouts.extremal t.residual rows.length=true
  · apply Bool.or_eq_true_iff.mpr
    right
    apply List.all_eq_true.mpr
    intro i hi
    have fit : i < light.length := llen ▸ List.mem_range.mp hi
    have val := extremal_loss g rs light[i] (by simpa [KS.Layouts.extremal,rlen,size] using ex)
    simpa [size,single i fit] using val
  · simp [Bool.eq_false_iff.mpr ex]

theorem actual_rows_eligible (g : KS.PrefixMass.Graph V A) (light rs : List V) (t : KS.Marked.Trace)
    (actual : List Nat) (perm : actual.Perm (KS.LayoutRows.rows g light rs))
    (rlen : t.residual=rs.length) (llen : t.light.length=light.length) :
    KS.Layouts.extremalOK t actual=true := by
  apply eligible g rs light t actual rlen llen
  · simpa only [KS.LayoutRows.rows,List.length_map] using perm.length_eq
  · exact fun i h => KS.LayoutRows.singleton_allowed g light rs i h actual perm

end
end KS.LayoutExtremal

end

/-! ## LayoutExclusion -/
section

namespace KS.LayoutExclusion
open KS.PrefixMass KS.AnchorAdmission KS.LayoutLabels KS.GradeCounts
open KS.Propagation (population)
noncomputable section
open Classical

private theorem trace_bin {t : KS.Marked.Trace} (h : t ∈ KS.Marked.traces) :
    (t.residual,t.binade) ∈ KS.Scalar.bins := by
  have all : KS.Marked.traces.all (fun s => decide ((s.residual,s.binade) ∈ KS.Scalar.bins))=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp all _ h)

theorem exclude [DecidableEq V] (g : KS.PrefixMass.Graph V A) (light heavy rs : List V) (C : Nat)
    (listed : (⟨rs.length,C,placements g rs light⟩ : KS.Marked.Trace) ∈ KS.Marked.traces)
    (zero : cost g rs=0) (pack : KS.GraphRank.residualCount g rs ≤ KS.Scalar.packing rs.length)
    (free : ∀ x∈light++rs, ∀ y∈light++rs, ¬g.rules.requires x y)
    (nd : ((light++heavy)++rs).Nodup) (positive : ∀ v∈light++heavy, 1 ≤ g.raw v)
    (sorted : ((light++heavy).map g.raw).Pairwise (· ≤ ·)) (high : ∀ v∈heavy, 8 ≤ g.raw v)
    (two : ∀ v∈light++heavy, number (g.touches v) g.anchors ≤ 2)
    (proper : ∀ missing chosen : List V, (missing++chosen).Perm (light++heavy) → missing ≠ [] →
      tightMass g (chosen++rs)<2^(C+cost g (chosen++rs)))
    (entry : 2^(C+cost g ((light++heavy)++rs)) ≤ tightMass g ((light++heavy)++rs))
    (upper : tightMass g ((light++heavy)++rs) < 2^((C+1)+cost g ((light++heavy)++rs)))
    (viol : 2^((light++heavy).length+rs.length) < population (tightMass g ((light++heavy)++rs))*2^C) :
    False := by
  let t : KS.Marked.Trace := ⟨rs.length,C,placements g rs light⟩
  have width : t.light.length=light.length := KS.LayoutVerdict.placement_length _ _ _
  have bin : (rs.length,C) ∈ KS.Scalar.bins := trace_bin listed
  have has : light++heavy ≠ [] := by
    have hl := (KS.TraceAdmission.actual_trace_shape g light rs C listed).2.2.1
    intro h
    have hh := congrArg List.length h
    simp only [List.length_append,List.length_nil] at hh; omega
  have below := proper (light++heavy) [] (by simp) has
  simp only [List.nil_append,zero,Nat.add_zero] at below
  rw [←KS.GraphRank.residualCount_mass g rs zero (fun x hx y hy =>
    free x (List.mem_append_right _ hx) y (List.mem_append_right _ hy))] at below
  have bounded : KS.GraphRank.residualCount g rs ≤ KS.Scalar.massFloor rs.length C :=
    Nat.le_min.mpr ⟨pack,by simpa [KS.Scalar.pow2,Nat.one_shiftLeft] using Nat.le_pred_of_lt below⟩
  have cap := KS.LayoutVerdict.heavy_cap_of_graph g light heavy rs listed bin zero bounded positive sorted high two viol
  obtain ⟨other,rp,order,ms,size⟩ := KS.LayoutRows.sorted_rows g light rs
  let rows := 0::other
  have allowed := KS.LayoutExtremal.actual_rows_eligible g light rs t rows rp rfl width
  have wordSize : other.length < min (KS.Layouts.packing t.residual) (2^t.binade-1) := by
    have h : other.length < KS.Scalar.massFloor rs.length C := by omega
    simpa only [t,KS.Scalar.massFloor,KS.Scalar.pow2,Nat.one_shiftLeft,KS.Layouts.packing,KS.Scalar.packing,beq_iff_eq] using h
  have root := KS.Layouts.all_eligible_trees listed wordSize order (fun x hx => width ▸ ms x hx) allowed
  have reorder : (heavy++light.reverse).Perm (light++heavy) :=
    (List.Perm.append_left heavy (List.reverse_perm light)).trans List.perm_append_comm
  have allp := reorder.append_right rs
  have hnd := allp.nodup_iff.mpr nd
  have en := (show 2^(C+cost g ((heavy++light.reverse)++rs)) ≤ tightMass g ((heavy++light.reverse)++rs) from
    by simpa only [cost_perm g allp,tightMass_perm g allp] using entry)
  have u' := upper
  rw [show (C+1)+cost g ((light++heavy)++rs)=(C+cost g ((light++heavy)++rs))+1 by omega,Nat.pow_succ,Nat.mul_two] at u'
  have vi : 2^(heavy.length+light.length+rs.length) <
      population (tightMass g ((heavy++light.reverse)++rs))*2^C := by
    simpa only [tightMass_perm g allp,List.length_append,Nat.add_comm light.length heavy.length] using viol
  have cuts := KS.ProperCuts.of_minimal g light heavy rs C hnd
    (fun v hv => two v (reorder.mem_iff.mp hv)) (fun m s p => proper m s (p.trans reorder)) en
    (by simpa only [cost_perm g allp,tightMass_perm g allp] using u') vi
  apply KS.LayoutDescent.close g light.idxOf light heavy rs rows zero hnd cuts en vi cap _ _ root
  · intro pre todo split old seen
    have ins (v) (hv : v∈pre) : v∈light := by simp [split,hv]
    have cover (v) (hv : v∈pre++rs) : v∈light++rs := by
      rcases List.mem_append.mp hv with h | h
      · exact List.mem_append_left _ (ins _ h)
      · exact List.mem_append_right _ h
    rw [KS.LayoutDescent.prefix_precision g pre rs old seen zero]
    exact KS.LayoutRows.terms_value_eq_tightMass g light pre rs old seen ins rows rp zero
      (fun x hx y hy => free _ (cover _ hx) _ (cover _ hy))
  · exact KS.LayoutStep.children g light rs (List.nodup_append.mp (List.nodup_append.mp nd).1).1
      (fun v hv => two v (List.mem_append_left _ hv))

end
end KS.LayoutExclusion

end

/-! ## MarkedLayoutStep -/
section

namespace KS.MarkedLayoutStep
open KS.PrefixMass KS.LayoutTerms KS.LayoutLabels KS.LayoutMass
noncomputable section
open Classical

def markedFamilies (g : KS.PrefixMass.Graph V A) (vs : List V) : List (List V) :=
  (choices vs).filter (fun s => decide (relaxed g vs s))

def SilentResidual (g : KS.PrefixMass.Graph V A) (pos rs : List V) : Prop :=
  ∀ u ∈ rs, ∀ t ∈ pos++rs, ¬g.rules.requires u t ∧ ¬g.rules.requires t u

private theorem split_valid (g : KS.PrefixMass.Graph V A) (pos rs s z : List V)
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

theorem mass_decomposes (g : KS.PrefixMass.Graph V A) (pos rs : List V) (e : Nat)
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

end
end KS.MarkedLayoutStep

end

/-! ## LayoutMarginal -/
section

namespace KS.LayoutMarginal
open KS.PrefixMass KS.DeletionLinks KS.LayoutTerms KS.LayoutMass KS.Simplicial
noncomputable section
open Classical

def integrated (r : Rules V) (w : V → Nat) (as : List V) (touch : V → V → Prop) : KS.PrefixMass.Graph V V :=
  ⟨r,w,as,touch⟩

private theorem bounded (p : V → Prop) (as : List V) : number p as ≤ as.length := by
  induction as with
  | nil => simp [number]
  | cons a as ih => simp only [number,List.length_cons]; split <;> omega

private theorem avoiding (p : V → Prop) (as : List V) :
    ((choices as).filter (fun z => decide (∀ a∈z, ¬p a))).length =
    2^(as.length-number p as) := by
  induction as with
  | nil => simp [choices,number]
  | cons a as ih =>
    simp only [choices,List.filter_append,List.filter_map,List.length_append,List.length_map,
      List.length_cons,number]
    by_cases h : p a
    · have empty : (choices as).filter ((fun z => decide (∀ a∈z, ¬p a)) ∘ (a::·)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro z hz
        simp [h]
      rw [empty,ih,if_pos h]
      simp only [List.length_nil,Nat.add_zero]; congr 1; omega
    · have same : (choices as).filter ((fun z => decide (∀ a∈z, ¬p a)) ∘ (a::·)) =
          (choices as).filter (fun z => decide (∀ a∈z, ¬p a)) := by
        apply List.filter_congr; intro z _
        simp [h]
      rw [same,ih,if_neg h,Nat.zero_add,show as.length+1-number p as = as.length-number p as+1 by
        have := bounded p as; omega,Nat.pow_succ]
      omega

private theorem anchor_count (r : Rules V) (w : V → Nat) (as s : List V)
    (touch : V → V → Prop) (ind : Independent (ordinary r w) as)
    (inc : ∀ x ∈ s, ∀ a ∈ as, touch x a ↔ r.conflict x a) :
    compatibleCount (ordinary r w) as s =
      2^(as.length-number (hit (integrated r w as touch) s) as) := by
  have all_ : families (ordinary r w) as = choices as := by
    unfold families
    apply List.filter_eq_self.mpr
    intro z hz
    have sub := sublist_of_choice hz
    exact decide_eq_true (show Independent (ordinary r w) z from fun _ hx _ hy => ind _ (sub.mem hx) _ (sub.mem hy))
  unfold compatibleCount
  rw [all_,←avoiding]
  apply congrArg List.length
  apply List.filter_congr; intro z hz
  apply decide_eq_decide.mpr
  have sub := sublist_of_choice hz
  exact ⟨fun yes a ha ⟨x,hx,xa⟩ => yes x hx a ha ((inc _ hx _ (sub.mem ha)).mp xa),
    fun no x hx a ha xa => no a ha ⟨x,hx,(inc _ hx _ (sub.mem ha)).mpr xa⟩⟩

private theorem zero_ordinary (r : Rules V) (w : V → Nat) (as : List V) (zero : ∀ a∈as, w a=0) :
    cost (ordinary r w) as=0 := by
  simp only [ordinary,cost,number,Nat.add_zero]
  induction as with
  | nil => rfl
  | cons a as ih => simp [zero a (by simp),ih (fun x hx => zero _ (by simp [hx]))]

private theorem filter_sum (xs : List X) (p : X → Prop) [DecidablePred p] (f : X → Nat) :
    ((xs.filter (fun x => decide (p x))).map f).sum = (xs.map (fun x => if p x then f x else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : p x <;> simp [h,ih]

private theorem integrated_sum (r : Rules V) (w : V → Nat) (as av : List V) (touch : V → V → Prop)
    (e : Nat) :
    mass (integrated r w as touch) e av = ((KS.MarkedLayoutStep.markedFamilies (ordinary r w) av).map
      (fun s => 2^(e-cost (integrated r w as touch) s))).sum := by
  rw [KS.MarkedLayoutStep.markedFamilies,filter_sum]; unfold mass
  rfl

private theorem scale_sum (xs : List X) (f : X → Nat) (k : Nat) :
    (xs.map (fun x => k*f x)).sum = k*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.mul_add]

theorem marginal_marked (r : Rules V) (w : V → Nat) (as av : List V) (touch : V → V → Prop)
    (e : Nat) (fits : cost (integrated r w as touch) av ≤ e)
    (zero : ∀ a∈as, w a=0) (ind : Independent (ordinary r w) as)
    (inc : ∀ x ∈ av, ∀ a ∈ as, touch x a ↔ r.conflict x a)
    (silent : KS.MarkedLayoutStep.SilentResidual (ordinary r w) av as) :
    mass (ordinary r w) e (av++as) = 2^as.length * mass (integrated r w as touch) e av := by
  rw [KS.MarkedLayoutStep.mass_decomposes (ordinary r w) av as e (zero_ordinary r w as zero) silent,
      integrated_sum r w as av touch e,
      ←scale_sum]
  apply congrArg List.sum; apply List.map_congr_left; intro s hs
  have sub := sublist_of_choice (List.mem_filter.mp hs).1
  rw [anchor_count r w as s touch ind (fun x hx => inc x (sub.mem hx)),←Nat.pow_add,←Nat.pow_add]
  congr 1
  have enough := Nat.le_trans (cost_mono (integrated r w as touch) sub) fits
  have b := bounded (hit (integrated r w as touch) s) as
  simp only [integrated,ordinary,cost,number,Nat.add_zero] at enough b ⊢
  omega

theorem marginal_tight_marked (r : Rules V) (w : V → Nat) (as av : List V) (touch : V → V → Prop)
    (zero : ∀ a∈as, w a=0) (ind : Independent (ordinary r w) as)
    (inc : ∀ x ∈ av, ∀ a ∈ as, touch x a ↔ r.conflict x a)
    (silent : KS.MarkedLayoutStep.SilentResidual (ordinary r w) av as) :
    tightMass (ordinary r w) (av++as) =
      2^(as.length-number (hit (integrated r w as touch) av) as) * tightMass (integrated r w as touch) av := by
  let natural := ordinary r w
  let g := integrated r w as touch
  let h := number (hit g av) as
  have raw : cost natural (av++as) = (av.map w).sum := by
    have z := zero_ordinary r w as zero
    simpa [natural,ordinary,cost,number] using (show (av.map w).sum + (as.map w).sum =
      (av.map w).sum from by simpa [ordinary,cost,number] using congrArg ((av.map w).sum + ·) z)
  have lattice : cost natural (av++as)+h=cost g av := by rw [raw]; rfl
  have exact_ := marginal_marked r w as av touch (cost g av) (Nat.le_refl _) zero ind inc silent
  have scale := mass_scale natural (av++as) (B:=cost natural (av++as)) h (Nat.le_refl _)
  rw [lattice] at scale
  change mass natural (cost g av) (av++as) = 2^as.length*tightMass g av at exact_
  rw [scale] at exact_; change tightMass natural (av++as)*2^h = _ at exact_
  have hbound : h ≤ as.length := bounded _ _
  have eq : 2^as.length = 2^(as.length-h)*2^h := by rw [←Nat.pow_add]; congr 1; omega
  rw [eq] at exact_
  apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos h)
  calc
    _ = (2^(as.length-h)*2^h)*tightMass g av := exact_
    _ = _ := by dsimp only [h,g]; ring

theorem marginal_population_marked (r : Rules V) (w : V → Nat) (as av : List V) (touch : V → V → Prop)
    (zero : ∀ a∈as, w a=0) (ind : Independent (ordinary r w) as)
    (inc : ∀ x ∈ av, ∀ a ∈ as, touch x a ↔ r.conflict x a)
    (silent : KS.MarkedLayoutStep.SilentResidual (ordinary r w) av as) :
    Propagation.population (tightMass (ordinary r w) (av++as)) =
      Propagation.population (tightMass (integrated r w as touch) av) := by
  rw [marginal_tight_marked r w as av touch zero ind inc silent,Propagation.population_scale]

private theorem common_threshold (r : Rules V) (w : V → Nat) (as av : List V) (touch : V → V → Prop)
    (zero : ∀ a∈as, w a=0) (c : Nat) :
    2^(cost (ordinary r w) (av++as)+as.length+c) =
      2^(as.length-number (hit (integrated r w as touch) av) as) * 2^(cost (integrated r w as touch) av+c) := by
  have z := zero_ordinary r w as zero
  have b := bounded (hit (integrated r w as touch) av) as
  rw [←Nat.pow_add]; congr 1
  simp only [ordinary,integrated,cost,number,List.map_append,List.sum_append,Nat.add_zero] at b z ⊢
  omega

theorem binade_enters_iff_marked (r : Rules V) (w : V → Nat) (as av : List V) (touch : V → V → Prop)
    (zero : ∀ a∈as, w a=0) (ind : Independent (ordinary r w) as)
    (inc : ∀ x ∈ av, ∀ a ∈ as, touch x a ↔ r.conflict x a)
    (silent : KS.MarkedLayoutStep.SilentResidual (ordinary r w) av as) (c : Nat) :
    2^(cost (ordinary r w) (av++as)+as.length+c) ≤ tightMass (ordinary r w) (av++as) ↔
    2^(cost (integrated r w as touch) av+c) ≤ tightMass (integrated r w as touch) av := by
  rw [common_threshold r w as av touch zero c,marginal_tight_marked r w as av touch zero ind inc silent]
  exact Nat.mul_le_mul_left_iff (Nat.two_pow_pos _)

private theorem unit_mass (g : KS.PrefixMass.Graph V A) (av : List V) :
    2^(cost g av) ≤ tightMass g av := by
  have mem : [] ∈ choices av := by
    induction av with
    | nil => simp [choices]
    | cons x xs ih => exact List.mem_append_left _ ih
  have h (as : List A) : number (hit g []) as = 0 := by
    induction as with
    | nil => rfl
    | cons a as ih => simp [number,hit,ih]
  have empty : term g (cost g av) av [] = 2^(cost g av) := by
    simp [term,relaxed,Propagation.units,cost,h]
  have one : 2^(cost g av) ∈ (choices av).map (term g (cost g av) av) := List.mem_map.mpr ⟨[],mem,empty⟩
  have bound (xs : List Nat) {n : Nat} (hn : n∈xs) : n≤ xs.sum := by
    induction xs with
    | nil => simp at hn
    | cons x xs ih =>
      rcases List.mem_cons.mp hn with rfl | h
      · simp
      · have := ih h; simp; omega
  exact bound _ one

theorem violation_descends_marked (r : Rules V) (w : V → Nat) (as av : List V) (touch : V → V → Prop)
    (zero : ∀ a∈as, w a=0) (ind : Independent (ordinary r w) as)
    (inc : ∀ x ∈ av, ∀ a ∈ as, touch x a ↔ r.conflict x a)
    (silent : KS.MarkedLayoutStep.SilentResidual (ordinary r w) av as)
    (d : Nat) (lo : 2^(cost (ordinary r w) (av++as)+d) ≤ tightMass (ordinary r w) (av++as))
    (hi : tightMass (ordinary r w) (av++as) < 2^(cost (ordinary r w) (av++as)+d+1))
    (viol : 2^(av.length+as.length) < Propagation.population (tightMass (ordinary r w) (av++as))*2^d) :
    ∃ c, d=as.length+c ∧ 2^(cost (integrated r w as touch) av+c) ≤ tightMass (integrated r w as touch) av ∧
      tightMass (integrated r w as touch) av < 2^(cost (integrated r w as touch) av+c+1) ∧
      2^av.length < Propagation.population (tightMass (integrated r w as touch) av)*2^c := by
  let g := integrated r w as touch
  have compare := binade_enters_iff_marked r w as av touch zero ind inc silent
  have base := (compare 0).mpr (by simpa using unit_mass g av)
  have room : as.length ≤ d := by
    apply Classical.byContradiction; intro lack
    have e : cost (ordinary r w) (av++as)+d+1 ≤ cost (ordinary r w) (av++as)+as.length+0 := by omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) e
    omega
  let c := d-as.length
  have eq : d=as.length+c := by dsimp [c]; omega
  refine ⟨c,eq,(compare c).mp (by simpa only [eq,Nat.add_assoc] using lo),?_,?_⟩
  · apply Nat.lt_of_not_ge
    intro crosses
    have := (compare (c+1)).mpr (by simpa only [Nat.add_assoc] using crosses)
    rw [eq] at hi
    simp only [Nat.add_assoc] at hi this; omega
  · rw [Nat.pow_add,eq,Nat.pow_add,marginal_population_marked r w as av touch zero ind inc silent] at viol
    apply Nat.lt_of_mul_lt_mul_right (a:=2^as.length)
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using viol

private theorem silent_of_free (r : Rules V) (w : V → Nat) (av as : List V)
    (h : ∀ x∈av++as, ∀ y∈av++as, ¬r.requires x y) :
    KS.MarkedLayoutStep.SilentResidual (ordinary r w) av as := by
  intro x hx y hy
  exact ⟨h x (List.mem_append_right _ hx) y hy, h y hy x (List.mem_append_right _ hx)⟩

theorem binade_enters_iff (r : Rules V) (w : V → Nat) (as av : List V) (touch : V → V → Prop)
    (zero : ∀ a∈as, w a=0) (ind : Independent (ordinary r w) as)
    (inc : ∀ x ∈ av, ∀ a ∈ as, touch x a ↔ r.conflict x a)
    (free : ∀ x∈av++as, ∀ y∈av++as, ¬r.requires x y) (c : Nat) :
    2^(cost (ordinary r w) (av++as)+as.length+c) ≤ tightMass (ordinary r w) (av++as) ↔
    2^(cost (integrated r w as touch) av+c) ≤ tightMass (integrated r w as touch) av :=
  binade_enters_iff_marked r w as av touch zero ind inc (silent_of_free r w av as free) c

theorem violation_descends (r : Rules V) (w : V → Nat) (as av : List V) (touch : V → V → Prop)
    (zero : ∀ a∈as, w a=0) (ind : Independent (ordinary r w) as)
    (inc : ∀ x ∈ av, ∀ a ∈ as, touch x a ↔ r.conflict x a)
    (free : ∀ x∈av++as, ∀ y∈av++as, ¬r.requires x y)
    (d : Nat) (lo : 2^(cost (ordinary r w) (av++as)+d) ≤ tightMass (ordinary r w) (av++as))
    (hi : tightMass (ordinary r w) (av++as) < 2^(cost (ordinary r w) (av++as)+d+1))
    (viol : 2^(av.length+as.length) < Propagation.population (tightMass (ordinary r w) (av++as))*2^d) :
    ∃ c, d=as.length+c ∧ 2^(cost (integrated r w as touch) av+c) ≤ tightMass (integrated r w as touch) av ∧
      tightMass (integrated r w as touch) av < 2^(cost (integrated r w as touch) av+c+1) ∧
      2^av.length < Propagation.population (tightMass (integrated r w as touch) av)*2^c :=
  violation_descends_marked r w as av touch zero ind inc (silent_of_free r w av as free) d lo hi viol

end
end KS.LayoutMarginal

end

/-! ## MarkedMinimal -/
section

namespace KS.MarkedMinimal
open KS.DeletionLinks KS.PrefixMass KS.Simplicial KS.OrdinaryMinimal KS.Propagation
noncomputable section
open Classical

def withoutChildren (r : Rules V) (v : V) (xs : List V) : List V :=
  xs.filter (fun c => decide (¬r.requires c v))

structure RootAt (r : Rules V) (v : V) (xs : List V) : Prop where
  clear : ∀ x ∈ xs, ¬r.conflict v x
  optional : ∀ x ∈ xs, ¬r.requires v x
  childrenAreLeaves : ∀ c ∈ xs, r.requires c v → ∀ x ∈ xs, ¬r.requires x c

theorem RootAt.restrict {r : Rules V} {v : V} {xs ys : List V} (h : RootAt r v xs)
    (sub : ∀ x∈ys, x∈xs) : RootAt r v ys :=
  ⟨fun x hx => h.clear x (sub x hx),fun x hx => h.optional x (sub x hx),
    fun c hc p x hx => h.childrenAreLeaves c (sub c hc) p x (sub x hx)⟩

private theorem filtered_choices (p : V → Bool) (xs : List V) :
    choices (xs.filter p) = (choices xs).filter (fun s => s.all p) := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    by_cases h : p v = true <;>
      simp [h,choices,List.filter_map,Function.comp_def,ih]

private theorem sum_filter (p : V → Bool) (xs : List V) (f : V → Nat) :
    ((xs.filter p).map f).sum = (xs.map (fun x => if p x then f x else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h,ih]

private theorem mul_sum (xs : List V) (f : V → Nat) (t : Nat) :
    t * (xs.map f).sum = (xs.map (fun x => t * f x)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Nat.mul_add,ih]

theorem root_split (r : Rules V) (w : V → Nat) (v : V) (xs : List V) {B : Nat}
    (fresh : v ∉ xs) (root : RootAt r v (v::xs))
    (fit : cost (ordinary r w) (v::xs) ≤ B) :
    2^(w v) * mass (ordinary r w) B (v::xs) =
      2^(w v) * mass (ordinary r w) B (withoutChildren r v xs) +
        mass (ordinary r w) B xs := by
  let g := ordinary r w
  let p := fun x => decide (¬r.requires x v)
  have excluded (s) (hs : s∈choices xs) :
      term g B (v::xs) s =
        (if s.all p then term g B (withoutChildren r v xs) s else 0) := by
    have inc := (sublist_of_choice hs).subset
    have ex : v ∉ s := fun h => fresh (inc h)
    have spec : s.all p = true ↔ ∀ i∈s, ¬r.requires i v := by simp [p,List.all_eq_true]
    by_cases ok : s.all p = true
    · have iff : relaxed g (v::xs) s ↔ relaxed g (withoutChildren r v xs) s := by
        refine ⟨fun z => ⟨z.1,fun i hi j hj => z.2 i hi j
          (List.mem_cons_of_mem _ (List.mem_filter.mp hj).1)⟩,?_⟩
        intro z
        refine ⟨z.1,?_⟩
        intro i hi j hj h
        rcases List.mem_cons.mp hj with rfl|hj
        · exact False.elim (spec.mp ok i hi h)
        · by_cases req : r.requires j v
          · exact False.elim (root.childrenAreLeaves j (by simp [hj]) req i (by simp [inc hi]) h)
          · exact z.2 i hi j (List.mem_filter.mpr ⟨hj,by simpa using req⟩) h
      simp only [term,iff,ok,if_true]
    · have bad : ¬relaxed g (v::xs) s := by
        intro z
        apply ok
        exact spec.mpr (fun i hi h => ex (z.2 i hi v (by simp) h))
      simp [term,bad,ok]
  have keep (s) (hs : s∈choices xs) :
      2^(w v) * term g B (v::xs) (v::s) = term g B xs s := by
    have inc := (sublist_of_choice hs).subset
    have iff : relaxed g (v::xs) (v::s) ↔ relaxed g xs s := by
      constructor
      · intro z
        refine ⟨fun i hi j hj => z.1 i (by simp [hi]) j (by simp [hj]),?_⟩
        intro i hi j hj req
        exact (List.mem_cons.mp (z.2 i (by simp [hi]) j (by simp [hj]) req)).resolve_left
          (fun e => fresh (e ▸ hj))
      · intro z
        constructor
        · intro i hi j hj
          rcases List.mem_cons.mp hi with rfl|inI <;> rcases List.mem_cons.mp hj with rfl|inJ
          · exact r.irreflexive _
          · exact root.clear j (by simp [inc inJ])
          · exact fun h => root.clear i (by simp [inc inI]) (r.symmetric i _ h)
          · exact z.1 i inI j inJ
        · intro i hi j hj req
          rcases List.mem_cons.mp hi with rfl|hi
          · exact False.elim (root.optional j hj req)
          · rcases List.mem_cons.mp hj with rfl|hj
            · simp
            · exact List.mem_cons_of_mem _ (z.2 i hi j hj req)
    have room := Nat.le_trans (cost_mono g ((sublist_of_choice hs).cons_cons v)) fit
    simp only [term,iff]
    split
    · simp only [cost,g,ordinary,number,List.map_cons,List.sum_cons,Nat.add_zero,units] at room ⊢
      rw [← Nat.pow_add]; congr 1; omega
    · simp
  simp only [mass,choices,List.map_append,List.sum_append,Nat.mul_add,List.map_map]
  congr 1
  · apply congrArg (2^(w v)*·)
    rw [withoutChildren,filtered_choices,sum_filter]
    apply congrArg List.sum
    exact List.map_congr_left excluded
  · rw [mul_sum]
    apply congrArg List.sum
    exact List.map_congr_left keep

private theorem at_lower {f B m c : Nat} (good : Holds f B m) (lo : 2^(B+c) ≤ m) :
    population m * 2^c ≤ 2^f := by
  have nz : m≠0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) lo)
  have le := (Nat.le_log2 nz).mpr lo
  let k := m.log2 - B
  have eq : B+k=m.log2 := by dsimp [k]; omega
  have pos := good k (eq ▸ Nat.log2_self_le nz) ((Nat.log2_lt nz).mp (by omega))
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : c≤ k))) pos

theorem missing_roots (r : Rules V) (w : V → Nat) (rs core : List V) {B c : Nat}
    (nd : (rs++core).Nodup) (roots : ∀ v∈rs, RootAt r v (rs++core))
    (fit : cost (ordinary r w) (rs++core) ≤ B)
    (good : ∀ ys : List V, ys.Sublist core →
      Holds ys.length B (mass (ordinary r w) B ys))
    (lo : 2^(B+c) ≤ mass (ordinary r w) B core) :
    population (mass (ordinary r w) B (rs++core)) * 2^c ≤ 2^(rs.length+core.length) := by
  let g := ordinary r w
  induction rs generalizing core c with
  | nil => simpa using at_lower (good core (List.Sublist.refl core)) lo
  | cons v vs ih =>
    let er := core.filter (fun x => decide (r.requires x v))
    let keep := withoutChildren r v core
    have part : (er++keep).Perm core := by
      simpa only [er,keep,withoutChildren,decide_not] using
        List.filter_append_perm (fun x => decide (r.requires x v)) core
    have sizes := part.length_eq
    rw [List.length_append] at sizes
    have sc : keep.Sublist core := List.filter_sublist
    have sub : (vs++core).Sublist ((v::vs)++core) := List.sublist_cons_self ..
    have cf := Nat.le_trans (cost_mono g (List.sublist_append_right (v::vs) core)) fit
    have ndc := (List.sublist_append_right (v::vs) core).nodup nd
    have proj := projection g er keep (B := B) (part.nodup_iff.mpr ndc)
      (by rw [KS.GradeCounts.cost_perm g part]; exact cf)
    rw [mass_perm g part cf] at proj
    have kLo : 2^(B+(c-er.length)) ≤ mass g B keep := by
      by_cases e : er.length≤ c
      · apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos er.length)
        rw [←Nat.pow_add, show er.length+(B+(c-er.length))=B+c by omega]
        exact Nat.le_trans lo proj
      · simpa only [Nat.sub_eq_zero_of_le (by omega : c≤ er.length),Nat.add_zero] using
          empty_unit r w keep B
    have rest (u) (hu : u∈vs) := roots u (List.mem_cons_of_mem _ hu)
    have selected := ih core (sub.nodup nd) (fun u hu => (rest u hu).restrict sub.subset)
      (Nat.le_trans (cost_mono g sub) fit) good lo
    have small : (vs++keep).Sublist ((v::vs)++core) := (sc.append_left vs).trans sub
    have excluded := ih keep (small.nodup nd) (fun u hu => (rest u hu).restrict small.subset)
      (Nat.le_trans (cost_mono g small) fit) (fun ys h => good ys (h.trans sc)) kLo
    let gain := min c er.length
    have sum : c-er.length+gain=c := by dsimp [gain]; omega
    have budget : vs.length+keep.length+gain ≤ vs.length+core.length := by dsimp [gain]; omega
    have ex := Nat.mul_le_mul_right (2^gain) excluded
    rw [Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add,sum] at ex
    have ex' := Nat.le_trans ex (Nat.pow_le_pow_right (by decide) budget)
    have f : withoutChildren r v (vs++core) = vs++keep := by
      have keepRoots : vs.filter (fun x => decide (¬r.requires x v)) = vs := by
        apply List.filter_eq_self.mpr
        exact fun x hx => decide_eq_true <| (rest x hx).optional v (by simp)
      simp only [withoutChildren,List.filter_append,keepRoots,keep]
    have eq := root_split r w v (vs++core) (List.nodup_cons.mp nd).1 (roots v (by simp)) fit
    rw [f] at eq
    have pop := population_add_le (2^(w v) * mass g B (vs++keep)) (mass g B (vs++core))
    rw [←eq,population_scale,population_scale] at pop
    have all := Nat.mul_le_mul_right (2^c) pop
    rw [Nat.add_mul] at all
    rw [List.length_cons,show vs.length+1+core.length=(vs.length+core.length)+1 by omega,Nat.pow_succ]
    change population (mass g B (v::(vs++core))) * 2^c ≤ _
    change population (mass g B (vs++keep)) * 2^c ≤ _ at ex'
    change population (mass g B (vs++core)) * 2^c ≤ _ at selected
    apply Nat.le_trans all
    omega

def outside (r : Rules V) (f xs : List V) := xs.filter (fun j =>
  decide (∀ i∈f, ¬r.conflict i j))

private theorem selected_block (r : Rules V) (w : V → Nat) (f xs : List V) {B : Nat}
    (apart : ∀ x∈xs, x∉f)
    (indep : ∀ i∈f, ∀ j∈f, ¬r.conflict i j)
    (closed : ∀ i∈f, ∀ j∈xs, ¬r.requires i j)
    (parentClear : ∀ i∈xs, ∀ j∈xs, r.requires i j → ∀ a∈f, ¬r.conflict a j)
    (fit : cost (ordinary r w) (f++xs) ≤ B) :
    2^(f.map w).sum * ((choices xs).map (fun s =>
      term (ordinary r w) B (f++xs) (f++s))).sum = mass (ordinary r w) B (outside r f xs) := by
  let g := ordinary r w
  let keep := fun j => decide (∀ i∈f, ¬r.conflict i j)
  rw [mul_sum,mass,outside,filtered_choices,sum_filter]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  have inc := (sublist_of_choice hs).subset
  have ok_iff : s.all keep = true ↔ ∀ j∈s, ∀ i∈f, ¬r.conflict i j := by
    simp [keep,List.all_eq_true]
  change 2^(f.map w).sum * term g B (f++xs) (f++s) =
    if s.all keep then term g B (outside r f xs) s else 0
  by_cases ok : s.all keep = true
  · have eq : relaxed g (f++xs) (f++s) ↔ relaxed g (outside r f xs) s := by
      constructor
      · intro z
        refine ⟨fun i hi j hj => z.1 i (List.mem_append_right _ hi) j (List.mem_append_right _ hj),?_⟩
        intro i hi j hj h
        have mem := (List.mem_filter.mp hj).1
        exact (List.mem_append.mp (z.2 i (List.mem_append_right _ hi) j (List.mem_append_right _ mem) h)).resolve_left
          (apart j mem)
      · intro z
        constructor
        · intro i hi j hj
          rcases List.mem_append.mp hi with hf|hs <;> rcases List.mem_append.mp hj with hg|ht
          · exact indep _ hf _ hg
          · exact ok_iff.mp ok j ht i hf
          · exact fun h => ok_iff.mp ok i hs j hg (r.symmetric _ _ h)
          · exact z.1 i hs j ht
        · intro i hi j hj h
          rcases List.mem_append.mp hj with fixed|outside
          · exact List.mem_append_left _ fixed
          · rcases List.mem_append.mp hi with fi|si
            · exact False.elim (closed i fi j outside h)
            · apply List.mem_append_right
              exact z.2 i si j (List.mem_filter.mpr ⟨outside,
                decide_eq_true <| parentClear i (inc si) j outside h⟩) h
    have wide := Nat.le_trans (cost_mono g ((sublist_of_choice hs).append_left f)) fit
    simp only [term,ok,eq,if_true]
    split
    · simp only [cost,ordinary,number,g,List.map_append,List.sum_append,Nat.add_zero,units] at wide ⊢
      rw [←Nat.pow_add]; congr 1; omega
    · simp
  · have bad : ¬ relaxed g (f++xs) (f++s) := fun h => ok (ok_iff.mpr <|
        fun j hj i hi => h.1 i (List.mem_append_left _ hi) j (List.mem_append_right _ hj))
    simp [term,bad,ok]

private theorem absent_term (r : Rules V) (w : V → Nat) (v : V) (xs s : List V) {B : Nat}
    (sub : s ⊆ xs) (leaf : ∀ i∈xs, ¬r.requires i v) :
    term (ordinary r w) B (v::xs) s = term (ordinary r w) B xs s := by
  let g := ordinary r w
  have iff : relaxed g (v::xs) s ↔ relaxed g xs s := by
    refine ⟨fun z => ⟨z.1,fun i hi j hj => z.2 i hi j (List.mem_cons_of_mem _ hj)⟩,?_⟩
    refine fun z => ⟨z.1,?_⟩
    intro i hi j hj req
    rcases List.mem_cons.mp hj with rfl|hj
    · exact False.elim (leaf i (sub hi) req)
    · exact z.2 i hi j hj req
  change term g B (v::xs) s = term g B xs s
  simp only [term,iff]

private theorem absent_mass (r : Rules V) (w : V → Nat) (v : V) (xs : List V) (B : Nat)
    (leaf : ∀ i∈xs, ¬r.requires i v) :
    ((choices xs).map (term (ordinary r w) B (v::xs))).sum = mass (ordinary r w) B xs := by
  apply congrArg List.sum
  exact List.map_congr_left (fun s hs => absent_term r w v xs s (sublist_of_choice hs).subset leaf)

theorem ordinary_split (r : Rules V) (w : V → Nat) (v : V) (xs : List V) {B : Nat}
    (fresh : v∉xs) (unrequired : ∀ i∈xs, ¬r.requires i v)
    (optional : ∀ j∈xs, ¬r.requires v j)
    (clear : ∀ i∈xs, ∀ j∈xs, r.requires i j → ¬r.conflict v j)
    (fit : cost (ordinary r w) (v::xs) ≤ B) :
    2^(w v) * mass (ordinary r w) B (v::xs) = 2^(w v) * mass (ordinary r w) B xs +
      mass (ordinary r w) B (outside r [v] xs) := by
  have sel := selected_block r w [v] xs (by
    intro x hx h; obtain rfl := List.mem_singleton.mp h; exact fresh hx)
    (by simpa using r.irreflexive v) (by simpa using optional)
    (by simpa using clear) fit
  calc
    _ = 2^(w v) * (((choices xs).map (term (ordinary r w) B (v::xs))).sum +
      ((choices xs).map (fun s => term (ordinary r w) B (v::xs) (v::s))).sum) := by
      simp [mass,choices,List.map_map,Function.comp_def]
    _ = _ := by rw [Nat.mul_add,absent_mass r w v xs B unrequired]; simpa using
                  congrArg (2^(w v)*mass (ordinary r w) B xs + ·) sel

theorem child_split (r : Rules V) (w : V → Nat) (v root : V) (xs : List V) {B : Nat}
    (nd : (v::root::xs).Nodup) (req : r.requires v root)
    (unrequired : ∀ i∈root::xs, ¬r.requires i v)
    (other : ∀ j∈xs, ¬r.requires v j) (rootAt : RootAt r root (v::root::xs))
    (clear : ∀ i∈xs, ∀ j∈xs, r.requires i j → ¬r.conflict v j)
    (fit : cost (ordinary r w) (v::root::xs) ≤ B) :
    2^(w v+w root) * mass (ordinary r w) B (v::root::xs) =
      2^(w v+w root) * mass (ordinary r w) B (root::xs) +
      mass (ordinary r w) B (outside r [v,root] xs) := by
  let g := ordinary r w
  obtain ⟨vnew,nd'⟩ := List.nodup_cons.mp nd
  have rootNew := (List.nodup_cons.mp nd').1
  have vNew := fun hx : v∈xs => vnew (List.mem_cons_of_mem _ hx)
  have edge := rootAt.clear v (by simp)
  have sel := selected_block r w [v,root] xs (by
    intro x hx h; simp at h; rcases h with rfl|rfl <;> contradiction)
    (by simp [r.irreflexive,edge,show ¬r.conflict v root from fun h => edge (r.symmetric _ _ h)])
    (by
      intro i hi j hj; simp at hi; rcases hi with rfl|rfl
      · exact other j hj
      · exact rootAt.optional j (by simp [hj]))
    (by
      intro i hi j hj h a ha; simp at ha; rcases ha with rfl|rfl
      · exact clear i hi j hj h
      · exact rootAt.clear j (by simp [hj])) fit
  have mixed (s) (hs : s∈choices xs) : term g B (v::root::xs) (v::s)=0 := by
    apply if_neg
    intro z
    have must := z.2 v (by simp) root (by simp) req
    rcases List.mem_cons.mp must with h|h
    · exact vnew (by simp [←h])
    · exact rootNew ((sublist_of_choice hs).mem h)
  have zeros : ((choices xs).map (fun s => term g B (v::root::xs) (v::s))).sum = 0 := by
    apply List.sum_eq_zero_iff_forall_eq_nat.mpr
    intro a ha
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
    exact mixed s hs
  have step : mass g B (v::root::xs) = mass g B (root::xs) +
      ((choices xs).map (fun s => term g B (v::root::xs) (v::root::s))).sum := by
    change ((choices (v::root::xs)).map _).sum = _
    rw [choices,List.map_append,List.sum_append,absent_mass r w v _ B unrequired]
    simp only [choices,List.map_append,List.sum_append,List.map_map,Function.comp_def,zeros,Nat.zero_add]
    rfl
  change 2^(w v+w root) * mass g B (v::root::xs) = _
  rw [step,Nat.mul_add]
  exact congrArg (2^(w v+w root)*mass g B (root::xs)+·) (by simpa using sel)

private theorem cut_clip (r : Rules V) (w : V → Nat) (v : V) (xs cut : List V)
    {B c shift : Nat} (nd : (v::xs).Nodup)
    (fit : cost (ordinary r w) (v::xs) ≤ B) (sub : cut.Sublist xs)
    (eqn : 2^shift * mass (ordinary r w) B (v::xs) = 2^shift * mass (ordinary r w) B xs +
        mass (ordinary r w) B cut)
    (good : ∀ ys, ys.Sublist xs → Holds ys.length B (mass (ordinary r w) B ys))
    (bad : 2^(xs.length+1) < population (mass (ordinary r w) B (v::xs))*2^c) :
    mass (ordinary r w) B xs < 2^(B+c) := by
  let g := ordinary r w
  apply Nat.lt_of_not_ge
  intro reached
  obtain ⟨er, pm₀⟩ := sub.exists_perm_append
  have pm := (pm₀.trans List.perm_append_comm).symm
  have room := Nat.le_trans (cost_mono g (List.sublist_cons_self v xs)) fit
  have proj := projection g er cut (B := B) (pm.nodup_iff.mpr (List.nodup_cons.mp nd).2)
    (by rw [KS.GradeCounts.cost_perm g pm]; exact room)
  rw [mass_perm g pm room] at proj
  have sizes := pm.length_eq
  rw [List.length_append] at sizes
  have cutLo : 2^(B+(c-er.length)) ≤ mass g B cut := by
    by_cases h : er.length ≤ c
    · apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos er.length)
      rw [←Nat.pow_add,show er.length+(B+(c-er.length))=B+c by omega]
      exact Nat.le_trans reached proj
    · simpa only [Nat.sub_eq_zero_of_le (by omega : c≤ er.length),Nat.add_zero] using empty_unit r w cut B
  have link := at_lower (good cut sub) cutLo
  let d := min c er.length
  have level : c-er.length+d = c := by dsimp [d]; omega
  have len : cut.length+d ≤ xs.length := by dsimp [d]; omega
  have z := Nat.mul_le_mul_right (2^d) link
  rw [Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add,level] at z
  have h₁ := Nat.le_trans z (Nat.pow_le_pow_right (by decide) len)
  have h₂ := at_lower (good xs (List.Sublist.refl _)) reached
  have pop := population_add_le (2^shift*mass (ordinary r w) B xs) (mass (ordinary r w) B cut)
  rw [←eqn,population_scale,population_scale] at pop
  have both := Nat.mul_le_mul_right (2^c) pop
  rw [Nat.add_mul] at both
  rw [Nat.pow_succ] at bad
  omega

theorem ordinary_clip (r : Rules V) (w : V → Nat) (v : V) (xs : List V) {B c : Nat}
    (nd : (v::xs).Nodup) (leaf : ∀ i∈xs, ¬r.requires i v) (optional : ∀ j∈xs, ¬r.requires v j)
    (clear : ∀ i∈xs, ∀ j∈xs, r.requires i j → ¬r.conflict v j)
    (fit : cost (ordinary r w) (v::xs) ≤ B)
    (good : ∀ ys, ys.Sublist xs → Holds ys.length B (mass (ordinary r w) B ys))
    (bad : 2^(xs.length+1) < population (mass (ordinary r w) B (v::xs))*2^c) :
    mass (ordinary r w) B xs < 2^(B+c) :=
  cut_clip r w v xs (outside r [v] xs) nd fit List.filter_sublist
    (ordinary_split r w v xs (List.nodup_cons.mp nd).1 leaf optional clear fit) good bad

theorem child_clip (r : Rules V) (w : V → Nat) (v root : V) (xs : List V) {B c : Nat}
    (nd : (v::root::xs).Nodup) (req : r.requires v root)
    (leaf : ∀ i∈root::xs, ¬r.requires i v)
    (other : ∀ j∈xs, ¬r.requires v j) (rootAt : RootAt r root (v::root::xs))
    (clear : ∀ i∈xs, ∀ j∈xs, r.requires i j → ¬r.conflict v j)
    (fit : cost (ordinary r w) (v::root::xs) ≤ B)
    (good : ∀ ys, ys.Sublist (root::xs) → Holds ys.length B (mass (ordinary r w) B ys))
    (bad : 2^((root::xs).length+1) < population (mass (ordinary r w) B (v::root::xs))*2^c) :
    mass (ordinary r w) B (root::xs) < 2^(B+c) :=
  cut_clip r w v (root::xs) (outside r [v,root] xs) nd fit (List.filter_sublist.cons _)
    (child_split r w v root xs nd req leaf other rootAt clear fit) good bad

structure RootSystem (r : Rules V) (xs : List V) where
  isRoot : V → Prop
  rootAt : ∀ v∈xs, isRoot v → RootAt r v xs
  parent : ∀ i∈xs, ∀ j∈xs, r.requires i j → isRoot j
  uniqueParent : ∀ i∈xs, ∀ u∈xs, ∀ v∈xs, r.requires i u → r.requires i v → u=v

def RootSystem.restrict {r : Rules V} {xs ys : List V} (s : RootSystem r xs) (inc : ys⊆xs) :
    RootSystem r ys where
  isRoot := s.isRoot
  rootAt := fun v hv root => (s.rootAt v (inc hv) root).restrict (fun _ h => inc h)
  parent := fun i hi j hj req => s.parent i (inc hi) j (inc hj) req
  uniqueParent := fun i hi u hu v hv => s.uniqueParent i (inc hi) u (inc hu) v (inc hv)

private theorem monotone_nonroots (r : Rules V) (w : V → Nat) (more core : List V) (B : Nat)
    (leaf : ∀ j∈more, ∀ i∈more++core, ¬r.requires i j) :
    mass (ordinary r w) B core ≤ mass (ordinary r w) B (more++core) := by
  induction more with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    have earlier := ih (fun j hj i hi => leaf j (List.mem_cons_of_mem _ hj) i (List.mem_cons_of_mem _ hi))
    have z := absent_mass r w v (vs++core) B (fun i hi =>
      leaf v (by simp) i (List.mem_cons_of_mem _ hi))
    apply Nat.le_trans earlier
    change _ ≤ ((choices (v::(vs++core))).map _).sum
    simp only [List.cons_append,choices,List.map_append,List.sum_append,z]
    omega

theorem proper_subfamily (r : Rules V) (w : V → Nat) (vs : List V) {B c : Nat}
    (nd : vs.Nodup) (sys : RootSystem r vs) (fit : cost (ordinary r w) vs ≤ B)
    (smaller : ∀ ys : List V, ys.Nodup → ys⊆vs → ys.length< vs.length →
      Holds ys.length (cost (ordinary r w) ys) (tightMass (ordinary r w) ys))
    (bad : 2^vs.length < population (mass (ordinary r w) B vs)*2^c)
    (missing chosen : List V) (order : (missing++chosen).Perm vs) (ne : missing≠[]) :
    mass (ordinary r w) B chosen < 2^(B+c) := by
  let g := ordinary r w
  let rs := missing.filter (fun x => decide (sys.isRoot x))
  let rest := missing.filter (fun x => decide (¬sys.isRoot x))
  have part : (rs++rest).Perm missing := by
    simpa only [rs,rest,decide_not] using List.filter_append_perm (fun x => decide (sys.isRoot x)) missing
  have pm : (rs++(rest++chosen)).Perm vs := by
    simpa only [List.append_assoc] using (part.append_right chosen).trans order
  have frame := pm.nodup_iff.mpr nd
  have cap : cost g (rs++(rest++chosen)) ≤ B := by rw [KS.GradeCounts.cost_perm g pm]; exact fit
  have bigger (as : List V) (inc : as.Sublist (rs++(rest++chosen))) :
      as.Nodup ∧ as⊆vs ∧ cost g as ≤ B := ⟨inc.nodup frame,
        fun x hx => pm.mem_iff.mp (inc.mem hx), Nat.le_trans (cost_mono g inc) cap⟩
  have mono (xs : List V) (isNon : ∀ x∈xs, ¬sys.isRoot x) (incl : xs++chosen ⊆ vs) :=
    monotone_nonroots r w xs chosen B (fun j hj i hi req =>
      isNon j hj (sys.parent i (incl hi) j (incl (List.mem_append_left _ hj)) req))
  have noRoots : ∀ x∈rest, ¬sys.isRoot x := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have coreInc := List.sublist_append_right rs (rest++chosen)
  by_cases nonempty : rs≠[]
  · have len₀ : 0< rs.length := List.length_pos_iff.mpr nonempty
    have len := pm.length_eq
    rw [List.length_append] at len
    have bound := missing_roots r w rs (rest++chosen) (c:=c) frame
      (fun v hv => (sys.rootAt v (pm.mem_iff.mp (List.mem_append_left _ hv))
        (of_decide_eq_true (List.mem_filter.mp hv).2)).restrict (fun _ hx => pm.mem_iff.mp hx))
      cap (fun ys sub => by
        have incl := bigger ys (sub.trans coreInc)
        exact grid_good g ys incl.2.2 (smaller ys incl.1 incl.2.1 (by have := sub.length_le; omega)))
    apply Nat.lt_of_le_of_lt (mono rest noRoots (bigger _ coreInc).2.1)
    apply Nat.lt_of_not_ge
    intro h
    have got := bound h
    rw [mass_perm g pm fit,len] at got
    exact (Nat.not_lt_of_ge got) bad
  · have eq := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => nonempty (List.ne_nil_of_mem hx))
    have reduced : (rest++chosen).Perm vs := by simpa only [eq,List.nil_append] using pm
    have rne : rest ≠ [] := by
      intro h
      have z := part.length_eq
      simp only [eq,h,List.nil_append,List.length_nil] at z
      exact ne (List.length_eq_zero_iff.mp z.symm)
    cases rr : rest with
    | nil => exact False.elim (rne rr)
    | cons v tail =>
      let rem := tail++chosen
      have seq : (v::rem).Perm vs := by simpa only [rr,List.cons_append] using reduced
      have uniq := seq.nodup_iff.mpr nd
      have incl (i) (hi : i∈rem) : i∈vs := seq.mem_iff.mp (List.mem_cons_of_mem _ hi)
      have vmem : v∈vs := seq.mem_iff.mp (by simp)
      have leaf (i) (hi : i∈rem) : ¬r.requires i v := fun req =>
        noRoots v (rr ▸ List.Mem.head _) (sys.parent i (incl i hi) v vmem req)
      have links (i) (hi : i∈rem) (j) (hj : j∈rem) (req : r.requires i j) : ¬r.conflict v j :=
        fun h => (sys.rootAt j (incl j hj) (sys.parent i (incl i hi) j (incl j hj) req)).clear v vmem (r.symmetric _ _ h)
      have cap' : cost g (v::rem) ≤ B := by rw [KS.GradeCounts.cost_perm g seq]; exact fit
      have bad' : 2^(rem.length+1) < population (mass g B (v::rem))*2^c := by
        have n := seq.length_eq
        rw [mass_perm g seq fit,show rem.length+1=vs.length from n]
        exact bad
      have properOK (ys : List V) (h : ys.Sublist rem) : Holds ys.length B (mass g B ys) := by
        have total := seq.length_eq
        simp only [List.length_cons] at total
        exact grid_good g ys (Nat.le_trans (cost_mono g (h.cons v)) cap') (smaller ys
          (h.nodup (List.nodup_cons.mp uniq).2) (fun _ hx => incl _ (h.mem hx)) (by have := h.length_le; omega))
      apply Nat.lt_of_le_of_lt (mono tail (fun i hi => noRoots i (rr ▸ List.mem_cons_of_mem _ hi)) (fun _ h => incl _ h))
      by_cases child : ∃ j∈rem, r.requires v j
      · obtain ⟨parent,hp,req⟩ := child
        let xs := rem.erase parent
        have perm : (parent::xs).Perm rem := (List.perm_cons_erase hp).symm
        have arr := (perm.cons v).trans seq
        have fit' : cost g (v::parent::xs) ≤ B := by rw [KS.GradeCounts.cost_perm g arr]; exact fit
        have sub (i) (hi : i∈xs) := perm.mem_iff.mp (List.mem_cons_of_mem _ hi)
        have z := child_clip r w v parent xs (arr.nodup_iff.mpr nd) req
          (fun i h => leaf i (perm.mem_iff.mp h))
          (fun j hj q => (List.nodup_cons.mp (perm.nodup_iff.mpr (List.nodup_cons.mp uniq).2)).1
            ((sys.uniqueParent v vmem j (incl j (sub j hj)) parent (incl _ hp) q req) ▸ hj))
          ((sys.rootAt parent (incl _ hp) (sys.parent v vmem parent (incl _ hp) req)).restrict
            (fun _ hx => arr.mem_iff.mp hx))
          (fun i hi j hj => links i (sub i hi) j (sub j hj)) fit' (fun ys h => by
            have ndp := h.nodup (perm.nodup_iff.mpr (List.nodup_cons.mp uniq).2)
            have b := arr.length_eq
            simp only [List.length_cons] at b
            exact grid_good g ys (Nat.le_trans (cost_mono g (h.cons v)) fit') (smaller ys ndp
              (fun _ hx => incl _ (perm.mem_iff.mp (h.mem hx))) (by have := h.length_le; simp only [List.length_cons] at this; omega)))
          (by rw [mass_perm g arr fit,show (parent::xs).length+1=vs.length from arr.length_eq]; exact bad)
        rw [mass_perm g perm (Nat.le_trans (cost_mono g (List.sublist_cons_self ..)) cap')] at z
        exact z
      · exact ordinary_clip r w v rem uniq leaf
          (fun j hj h => child ⟨j,hj,h⟩) links cap' properOK bad'

theorem proper_tight (r : Rules V) (w : V → Nat) (vs : List V) {C : Nat}
    (nd : vs.Nodup) (sys : RootSystem r vs)
    (smaller : ∀ ys : List V, ys.Nodup → ys⊆vs → ys.length< vs.length →
      Holds ys.length (cost (ordinary r w) ys) (tightMass (ordinary r w) ys))
    (bad : 2^vs.length < population (tightMass (ordinary r w) vs)*2^C)
    (missing chosen : List V) (order : (missing++chosen).Perm vs) (ne : missing≠[]) :
    tightMass (ordinary r w) chosen < 2^(C+cost (ordinary r w) chosen) := by
  let g := ordinary r w
  let B := cost g vs
  have below := proper_subfamily r w vs nd sys (Nat.le_refl _) smaller bad missing chosen order ne
  change mass g B chosen < 2^(B+C) at below
  have equalCost := KS.GradeCounts.cost_perm g order
  have fit : cost g chosen ≤ B := (cost_mono g (List.sublist_append_right missing chosen)).trans equalCost.le
  let k := B - cost g chosen
  have eq : cost g chosen + k = B := by dsimp [k]; omega
  have eqMass := mass_scale g chosen (B:=cost g chosen) k (Nat.le_refl _)
  rw [eq] at eqMass
  rw [eqMass,show B+C = C+cost g chosen+k by omega,Nat.pow_add] at below
  exact (Nat.mul_lt_mul_right (Nat.two_pow_pos k)).mp below

end
end KS.MarkedMinimal

end

/-! ## MarkedClass -/
section

namespace KS.MarkedClass
open KS.DeletionLinks KS.MarkedMinimal

structure Geometry (r : Rules V) (w : V → Nat) (vs : List V) where
  roots : RootSystem r vs
  weights : ∀ x∈vs, ∀ p∈vs, r.requires x p → 1≤ w x ∧ 2≤ w p
  port : ∀ x∈vs, ∀ p∈vs, r.requires x p → ∃ mark, ∀ y∈vs, r.conflict x y → y=mark

def Geometry.restrict {r : Rules V} {w : V → Nat} {vs ys : List V}
    (g : Geometry r w vs) (inc : ys⊆vs) : Geometry r w ys where
  roots := g.roots.restrict inc
  weights := fun x hx p hp => g.weights x (inc hx) p (inc hp)
  port := by
    intro x hx p hp req
    obtain ⟨m,h⟩ := g.port x (inc hx) p (inc hp) req
    exact ⟨m,fun y hy => h y (inc hy)⟩

theorem Geometry.unique {r : Rules V} {w : V→Nat} {vs : List V} (g : Geometry r w vs)
    {x p q : V} (hx : x∈vs) (hp : p∈vs) (hq : q∈vs)
    (xp : r.requires x p) (xq : r.requires x q) : p=q :=
  g.roots.uniqueParent x hx p hp q hq xp xq

theorem Geometry.noChain {r : Rules V} {w : V→Nat} {vs : List V} (g : Geometry r w vs)
    {x p q : V} (hx : x∈vs) (hp : p∈vs) (hq : q∈vs)
    (xp : r.requires x p) (pq : r.requires p q) : False :=
  (g.roots.rootAt p hp (g.roots.parent x hx p hp xp)).optional q hq pq

theorem Geometry.root_clear {r : Rules V} {w : V→Nat} {vs : List V} (g : Geometry r w vs)
    {x p z : V} (hx : x∈vs) (hp : p∈vs) (hz : z∈vs)
    (xp : r.requires x p) : ¬r.conflict p z :=
  (g.roots.rootAt p hp (g.roots.parent x hx p hp xp)).clear z hz

end KS.MarkedClass

end

/-! ## NormalizedGraph -/
section

namespace KS.NormalizedGraph
open KS.Blocks KS.NormalizedPorts KS.NormalizedChain
noncomputable section
open Classical

inductive Part | root | left | right deriving DecidableEq, Repr

def Label : Chain → Type
  | .init _ => Nat
  | .step c _ _ => Sum (Label c) (Sum Part Nat)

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

end

/-! ## NormalizedSelection -/
section

namespace KS.NormalizedSelection
open KS.Blocks KS.NormalizedPorts KS.NormalizedChain KS.NormalizedGraph KS.PrefixMass
noncomputable section
open Classical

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

end

/-! ## NormalizedFamilies -/
section

namespace KS.NormalizedFamilies
open KS.Blocks KS.NormalizedPorts KS.NormalizedChain KS.NormalizedGraph KS.NormalizedSelection KS.PrefixMass
noncomputable section
open Classical

def tags : RootChoice → List Part
  | .absent => []
  | .alone => [.root]
  | .left => [.root,.left]
  | .right => [.root,.right]
  | .both => [.root,.left,.right]

theorem tags_spec (r : RootChoice) : (tags r).Sublist partList ∧ partOK (tags r) ∧
    (tags r).contains .left=leftChosen r ∧ (tags r).contains .right=rightChosen r := by
  cases r <;> unfold partOK <;> decide

theorem tags_inj : Function.Injective tags := by intro r s; cases r <;> cases s <;> decide

private theorem untag (t : List Part) (sub : t.Sublist partList) (ok : partOK t) :
    ∃ r, tags r=t := by
  have sel := NormalizedPieceGraph.choice_iff.mpr sub
  simp [partList,KS.PrefixMass.choices] at sel
  rcases sel with q|q|q|q|q|q|q|q <;> subst t
  all_goals first
    | exact ⟨.absent,rfl⟩ | exact ⟨.alone,rfl⟩ | exact ⟨.left,rfl⟩
    | exact ⟨.right,rfl⟩ | exact ⟨.both,rfl⟩ | exact False.elim ((by unfold partOK; decide : ¬partOK _) ok)

def encode : (c : Chain) → Selection → List (Label c)
  | .init _,.init s => s
  | .step c _ _,.step t r s => concat (encode c t) (tags r) s
  | _,_ => []

private theorem concat_inj {c : Chain} {a a' : List (Label c)} {t t' : List Part} {s s' : List Nat}
    (eq : concat a t s=concat a' t' s') : a=a' ∧ t=t' ∧ s=s' := by
  let abs (x : Sum (Label c) (Sum Part Nat)) := match x with | .inl v => some v | _ => none
  let tag (x : Sum (Label c) (Sum Part Nat)) := match x with | .inr (.inl z) => some z | _ => none
  let gate (x : Sum (Label c) (Sum Part Nat)) := match x with | .inr (.inr i) => some i | _ => none
  refine ⟨?_,?_,?_⟩
  · simpa [concat,abs,List.filterMap_map,Function.comp_def] using congrArg (List.filterMap abs) eq
  · simpa [concat,tag,List.filterMap_map,Function.comp_def] using congrArg (List.filterMap tag) eq
  · simpa [concat,gate,List.filterMap_map,Function.comp_def] using congrArg (List.filterMap gate) eq

private theorem concat_sub {c : Chain} {a a' : List (Label c)} {ps ps' : List Part} {s s' : List Nat}
    (o : a.Sublist a') (k : ps.Sublist ps') (v : s.Sublist s') :
    (concat a ps s).Sublist (concat a' ps' s') := ((o.map _).append (k.map _)).append (v.map _)

private theorem split_sub {c : Chain} {old : List (Label c)} {parts : List Part} {gates : List Nat}
    {x : List (Sum (Label c) (Sum Part Nat))} (sub : x.Sublist (concat old parts gates)) :
    ∃ a t s, x=concat a t s ∧ a.Sublist old ∧ t.Sublist parts ∧ s.Sublist gates := by
  obtain ⟨lhs,gs,rfl,ol,mg⟩ := List.sublist_append_iff.mp sub
  obtain ⟨as,ps,rfl,ma,mp⟩ := List.sublist_append_iff.mp ol
  obtain ⟨a,sa,rfl⟩ := List.sublist_map_iff.mp ma
  obtain ⟨t,st,rfl⟩ := List.sublist_map_iff.mp mp
  obtain ⟨s,ss,rfl⟩ := List.sublist_map_iff.mp mg
  exact ⟨a,t,s,rfl,sa,st,ss⟩

private theorem valid_init (p : Piece) (b : Bool) (s : List Nat) :
    Good (.init p) b s ↔ NormalizedPieceGraph.independent p s ∧
       ∀ i∈s, NormalizedPieceGraph.allow p false b i := by
  change ((NormalizedPieceGraph.independent p s ∧ _) ∧ _) ↔ _
  simp only [EndOK,NormalizedPieceGraph.allow,Bool.false_eq_true,false_implies,true_and,
    trailing,terminal]
  have one (i : Nat) : (b=true → ¬(p.reuseLast=true ∧ i+1=p.length)) ↔
      ((b && p.reuseLast)=true → i≠p.length-1) := by
    by_cases yes : p.reuseLast=true
    · obtain ⟨n,sz,_⟩ := p.reuseValid yes
      simp [yes,sz]
    · simp [yes]
  constructor
  · rintro ⟨⟨ind,_⟩,end_⟩
    exact ⟨ind,fun i hi => (one i).mp (end_ _ hi)⟩
  · rintro ⟨ind,end_⟩
    exact ⟨⟨ind,fun _ _ _ _ req => False.elim req⟩,fun i hi => (one i).mpr (end_ _ hi)⟩

private theorem local_masks (p : Piece) (l b : Bool) (s : List Nat) :
    s∈selections p l b ↔ s.Sublist (gates p p.length) ∧
      NormalizedPieceGraph.independent p s ∧ ∀ i∈s, NormalizedPieceGraph.allow p l b i := by
  rw [←(NormalizedPieceGraph.selections_perm p l b).mem_iff]
  simp only [NormalizedPieceGraph.masks,List.mem_filter,decide_eq_true_eq,NormalizedPieceGraph.choice_iff]

theorem encoded (c : Chain) (b : Bool) (rec : Selection) (h : valid c b rec) :
    (encode c rec).Sublist (verts c) ∧ Good c b (encode c rec) := by
  induction c generalizing b rec with
  | init p =>
    cases rec with
    | init s =>
      obtain ⟨sub,ok⟩ := (local_masks _ _ _ _).mp h
      exact ⟨sub,(valid_init _ _ _).mpr ok⟩
    | step => contradiction
  | step c f p ih =>
    cases rec with
    | init => contradiction
    | step t r s =>
      obtain ⟨old,okay⟩ := ih _ _ h.1
      obtain ⟨lg,ind,allow⟩ := (local_masks _ _ _ _).mp h.2
      obtain ⟨st,ok,l,right⟩ := tags_spec r
      refine ⟨concat_sub old st lg,(good_step _ _ _ _ _ _ _).mpr ⟨ok,?_,ind,?_⟩⟩
      · simpa only [l] using okay
      · simpa only [right] using allow

theorem decode (c : Chain) (b : Bool) (x : List (Label c)) (sub : x.Sublist (verts c))
    (good : Good c b x) : ∃ rec, valid c b rec ∧ encode c rec=x := by
  induction c generalizing b with
  | init p =>
    exact ⟨.init x,(local_masks _ _ _ _).mpr ⟨sub,(valid_init p b x).mp good⟩,rfl⟩
  | step c f p ih =>
    obtain ⟨old,ts,gs,eq,so,st,sg⟩ := split_sub sub
    subst x
    obtain ⟨o,prior,ind,allow⟩ := (good_step _ _ _ _ _ _ _).mp good
    obtain ⟨r,rfl⟩ := untag ts st o
    have ⟨_,_,left,right⟩ := tags_spec r
    rw [left] at prior; rw [right] at allow
    obtain ⟨t,ok,eq⟩ := ih _ _ so prior
    exact ⟨.step t r gs,⟨ok,(local_masks p (rightChosen r) b gs).mpr ⟨sg,ind,allow⟩⟩,
      congrArg (fun vs => concat (c:=c) vs (tags r) gs) eq⟩

private theorem enc_inj (c : Chain) (b b' : Bool) (x y : Selection) (ok : valid c b x)
    (ok' : valid c b' y) (eq : encode c x=encode c y) : x=y := by
  induction c generalizing x y b b' with
  | init p => cases x <;> cases y <;> first | contradiction | exact congrArg _ eq
  | step c f p ih =>
    cases x with
    | init => contradiction
    | step t r s =>
      cases y with
      | init => contradiction
      | step t' r' s' =>
        obtain ⟨old,tg,gs⟩ := concat_inj eq
        have ht := ih _ _ _ _ ok.1 ok'.1 old
        exact Selection.step.injEq .. |>.mpr ⟨ht,tags_inj tg,gs⟩

private theorem concat_nodup {c : Chain} {a : List (Label c)} {t : List Part} {s : List Nat}
    (old : a.Nodup) (parts : t.Nodup) (gs : s.Nodup) : (concat a t s).Nodup := by
  have sa : (a.map (Sum.inl : Label c → Sum (Label c) (Sum Part Nat))).Nodup :=
    old.map Sum.inl_injective
  have st : (t.map (fun v => (Sum.inr (Sum.inl v) : Sum (Label c) (Sum Part Nat)))).Nodup :=
    parts.map (fun _ _ e => Sum.inl.inj (Sum.inr.inj e))
  have sg : (s.map (fun v => (Sum.inr (Sum.inr v) : Sum (Label c) (Sum Part Nat)))).Nodup :=
    gs.map (fun _ _ e => Sum.inr.inj (Sum.inr.inj e))
  simp only [concat,List.nodup_append,sa,st,sg,true_and]
  constructor
  · intro x hx y hy
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    simp
  · intro x hx y hy
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    rcases List.mem_append.mp hx with h|h <;> obtain ⟨u,_,rfl⟩ := List.mem_map.mp h <;> simp

theorem verts_nodup (c : Chain) : (verts c).Nodup := by
  induction c with
  | init p => exact (NormalizedPieceGraph.desc p p.length).imp (fun h => Nat.ne_of_gt h)
  | step c f p ih =>
    exact concat_nodup ih (by decide : partList.Nodup)
      ((NormalizedPieceGraph.desc p p.length).imp (fun h => Nat.ne_of_gt h))

private theorem programs_nodup (c : Chain) (b : Bool) : (programs c b).Nodup := by
  induction c generalizing b with
  | init p => exact (families_nodup p false (p.outputIndex b)).map (fun _ _ eq => Selection.init.inj eq)
  | step c f p ih =>
    have rs : NormalizedChain.choices.Nodup := by decide
    apply List.nodup_flatMap.mpr
    refine ⟨?_,rs.imp (fun {r a} ne z hr ha => ?_)⟩
    · intro r _
      apply List.nodup_flatMap.mpr
      refine ⟨fun t _ => (families_nodup _ _ _).map (fun _ _ e => (Selection.step.inj e).2.2),?_⟩
      apply (ih _).imp
      rintro o o' neq x h h'
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      obtain ⟨_,_,e⟩ := List.mem_map.mp h'
      exact neq (Selection.step.inj e).1.symm
    · obtain ⟨t,_,hs⟩ := List.mem_flatMap.mp hr
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hs
      obtain ⟨s,_,hs'⟩ := List.mem_flatMap.mp ha
      obtain ⟨_,_,eq⟩ := List.mem_map.mp hs'
      exact ne (Selection.step.inj eq).2.1.symm

def graphSelections (c : Chain) (b : Bool) :=
  (KS.PrefixMass.choices (verts c)).filter (fun s => decide (Good c b s))

theorem selection_perm (c : Chain) (b : Bool) :
    (graphSelections c b).Perm ((programs c b).map (encode c)) := by
  have n₁ := (NormalizedPieceGraph.choice_nodup (verts_nodup c)).filter (fun s => decide (Good c b s))
  have n₂ := (programs_nodup c b).map_on (fun x hx y hy eq =>
    enc_inj c b b x y ((mem_programs _ _ _).mp hx) ((mem_programs _ _ _).mp hy) eq)
  apply (List.perm_ext_iff_of_nodup n₁ n₂).mpr
  intro s
  change s ∈ graphSelections c b ↔ _
  rw [graphSelections,List.mem_map,List.mem_filter,decide_eq_true_eq,NormalizedPieceGraph.choice_iff]
  constructor
  · rintro ⟨sub,h⟩
    obtain ⟨x,ok,eq⟩ := decode c b s sub h
    exact ⟨x,(mem_programs _ _ _).mpr ok,eq⟩
  · rintro ⟨x,h,rfl⟩; exact encoded c b x ((mem_programs _ _ _).mp h)

end
end KS.NormalizedFamilies

end

/-! ## NormalizedMass -/
section

namespace KS.NormalizedMass
open KS.Blocks KS.NormalizedPorts KS.NormalizedChain KS.NormalizedGraph KS.NormalizedSelection
open KS.NormalizedFamilies KS.PrefixMass
noncomputable section
open Classical

private def tagW (f : Fork) : Part→Nat
  | .root => f.q | .left => f.e | .right => f.d

private theorem tag_sum (f : Fork) (r : RootChoice) : ((tags r).map (tagW f)).sum = forkWeight f r := by
  cases r <;> simp [tags,tagW,forkWeight]
  omega

theorem selection_cost (c : Chain) (b : Bool) (x : Selection) (ok : valid c b x) :
    cost (graph c) (encode c x) = loss c x := by
  have raw (c : Chain) (y : List (Label c)) : cost (graph c) y = (y.map (w c)).sum := rfl
  induction c generalizing b x with
  | init p => cases x <;> first | contradiction | rfl
  | step c f p ih =>
    cases x with
    | init => contradiction
    | step t r s =>
      have prior := ih _ _ ok.1
      rw [raw] at prior ⊢
      let fn : Sum (Label c) (Sum Part Nat) → Nat := w (.step c f p)
      change ((concat (encode c t) (tags r) s).map fn).sum=_
      unfold concat
      rw [List.map_append,List.map_append,List.sum_append,List.sum_append,
        List.map_map,List.map_map,List.map_map]
      have et : (fn ∘ fun (u : Part) => Sum.inr (Sum.inl u))=tagW f := by
        funext u; cases u <;> rfl
      rw [et]
      change ((encode c t).map (w c)).sum + ((tags r).map (tagW f)).sum + (s.map (weight p)).sum = _
      rw [prior,tag_sum]; rfl

private theorem filter_sum (xs : List X) (p : X → Prop) (f : X → Nat) :
    (xs.map (fun x => if p x then f x else 0)).sum =
    ((xs.filter (fun x => decide (p x))).map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : p x <;> simp [h,ih]

private theorem sum_same {xs ys : List Nat} (h : xs.Perm ys) : xs.sum=ys.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

theorem graph_mass (c : Chain) (B : Nat) :
    mass (graph c) B (verts c) = ((programs c false).map (fun s => 2^(B-loss c s))).sum := by
  let g := graph c
  have iff (s : List (Label c)) : relaxed g (verts c) s ↔ Good c false s := by
    simp [Good,EndOK,g]
  have tm (s : List (Label c)) : term g B (verts c) s =
      (if Good c false s then 2^(B-cost g s) else 0) := by simp only [term,iff,KS.Propagation.units]
  change ((KS.PrefixMass.choices (verts c)).map (term g B (verts c))).sum=_
  rw [funext tm,filter_sum]
  calc
    _ = (((programs c false).map (encode c)).map (fun s => 2^(B-cost g s))).sum :=
      sum_same ((selection_perm c false).map _)
    _ = _ := by
      rw [List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro s hs
      simp [g,selection_cost c false s ((mem_programs _ _ _).mp hs)]

private theorem scaled_sum (xs : List X) (f : X → Nat) (k : Nat) :
    (xs.map (fun x => f x*k)).sum=(xs.map f).sum*k := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Nat.add_mul,ih]

theorem common_scale (c : Chain) :
    tightMass (graph c) (verts c) * 2^(doublingCount c) =
      endpoint c false * 2^(cost (graph c) (verts c)) := by
  let D := doublingCount c
  let W := cost (graph c) (verts c)
  change mass (graph c) W (verts c)*2^D = endpoint c false*2^W
  rw [←mass_scale (graph c) (verts c) D (Nat.le_refl W),graph_mass,endpoint_expansion,←scaled_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s mem
  have fits := loss_fits c false s ((mem_programs _ _ _).mp mem)
  change 2^(W+D-loss c s) = 2^(doublingCount c-loss c s)*2^W
  rw [←Nat.pow_add]; congr 1; dsimp only [D]; omega

end
end KS.NormalizedMass

end

/-! ## NormalizedGeometry -/
section

namespace KS.NormalizedGeometry
open KS.Blocks KS.NormalizedPorts KS.NormalizedChain KS.NormalizedGraph KS.PortGeometry KS.MarkedClass
noncomputable section
open Classical

def point (x : Int) : Interval := ⟨x,x,le_rfl⟩
def endPos (p : Piece) : Int := if p.reuseLast then (p.length : Int) else (p.length : Int)+2

private theorem far (p : Piece) : 0< endPos p := by
  cases h : p.reuseLast with
  | false => simp [endPos,h]; omega
  | true => obtain ⟨i,sz,_⟩ := p.reuseValid h; simp [endPos,h,sz]

private theorem gate_left (p : Piece) (i : Nat) :
    meet (interval p i) (point 0) ↔ p.minor i=none := by
  rw [←outside_private]; unfold meet
  have pos : 0≤(interval p i).lo := by unfold interval; exact Int.natCast_nonneg _
  have hi := (interval p i).ordered
  change _ ≤ 0 ∧ 0 ≤ _ ↔ _; omega

private theorem gate_right (p : Piece) (i : Nat) (hi : i< p.length) :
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

end

/-! ## NormalizedRoles -/
section

namespace KS.NormalizedGeometry
open KS.Blocks KS.NormalizedPorts KS.NormalizedChain KS.NormalizedGraph KS.MarkedClass
noncomputable section
open Classical

private inductive Role | ordinary | root | child deriving DecidableEq

private def role : (c : Chain) → Label c → Role
  | .init _,_ => .ordinary
  | .step c _ _,.inl a => role c a
  | .step _ _ _,.inr (.inl .root) => .root
  | .step _ _ _,.inr (.inl .left) => .child
  | .step _ _ _,.inr (.inl .right) => .child
  | .step _ _ _,.inr (.inr _) => .ordinary

private theorem tailOrd (c : Chain) (a : Label c) (h : trailing c a) : role c a=.ordinary := by
  cases c with
  | init => rfl
  | step c f p => rcases a with a|(u|i) <;> first | rfl | exact h.elim

private theorem tailUnique (c : Chain) {a b : Label c} (ha : trailing c a) (hb : trailing c b) : a=b := by
  cases c with
  | init p => obtain ⟨_,h₁⟩ := ha; obtain ⟨_,h₂⟩ := hb; exact Nat.add_right_cancel (h₁.trans h₂.symm)
  | step c f p =>
    rcases a with a|(u|i) <;> rcases b with b|(v|j)
    all_goals first
      | exact ha.elim
      | exact hb.elim
      | exact congrArg _ (congrArg _ (Nat.add_right_cancel (ha.2.trans hb.2.symm)))

private theorem reqRoles (c : Chain) (x z : Label c) (req : requires c x z) :
    role c x=.child ∧ role c z=.root ∧ 1≤ w c x ∧ 2≤ w c z := by
  induction c with
  | init => exact req.elim
  | step c f p ih =>
    rcases x with a|(u|i) <;> rcases z with b|(v|j)
    all_goals try cases u
    all_goals try cases v
    all_goals first
      | exact req.elim
      | exact ih _ _ req
      | exact ⟨rfl,rfl,f.e_pos,f.q_min⟩ | exact ⟨rfl,rfl,f.d_pos,f.q_min⟩

private theorem clear (c : Chain) (x y : Label c) (root : role c x=.root) : ¬conflict c x y := by
  induction c with
  | init => cases root
  | step c f p ih =>
    rcases x with a|(u|i) <;> rcases y with b|(v|j)
    all_goals try cases u
    all_goals try cases v
    all_goals first
      | contradiction
      | exact id
      | exact ih _ _ root
      | exact fun h => by have := (tailOrd c _ h).symm.trans root; contradiction

private theorem unique (c : Chain) (x y z : Label c) (xy : requires c x y) (xz : requires c x z) : y=z := by
  induction c with
  | init => exact xy.elim
  | step c f p ih =>
    rcases x with a|(u|i) <;> rcases y with b|(v|j) <;> rcases z with k|(t|n)
    all_goals try cases u
    all_goals try cases v
    all_goals try cases t
    all_goals first
      | exact xy.elim
      | exact xz.elim
      | rfl
      | exact congrArg Sum.inl (ih _ _ _ xy xz)

private theorem mem_old {c : Chain} {f : Fork} {p : Piece} {a : Label c}
    (h : Sum.inl a∈verts (.step c f p)) : a∈verts c := by
  change Sum.inl a∈concat (verts c) partList (gates p p.length) at h
  simpa [concat,List.mem_append,List.mem_map] using h

private theorem mem_gate {c : Chain} {f : Fork} {p : Piece} {i : Nat}
    (h : Sum.inr (Sum.inr i)∈verts (.step c f p)) : i∈gates p p.length := by
  change Sum.inr (Sum.inr i)∈concat (verts c) partList (gates p p.length) at h
  simpa [concat,List.mem_append,List.mem_map] using h

private theorem uniquePort (c : Chain) (x : Label c) (kid : role c x=.child)
    (y : Label c) (hy : y∈verts c) (xy : conflict c x y)
    (z : Label c) (hz : z∈verts c) (xz : conflict c x z) : y=z := by
  induction c with
  | init => cases kid
  | step c f p ih =>
    have leaf {a : Label c} (h : role c a=.child) : ¬trailing c a :=
      fun t => by have := (tailOrd c _ t).symm.trans h; contradiction
    have local_eq {i j : Nat} (mi : Sum.inr (Sum.inr i)∈verts (.step c f p))
        (mj : Sum.inr (Sum.inr j)∈verts (.step c f p)) (bi : p.minor i=none) (bj : p.minor j=none) : i=j :=
      (p.outside_first i ((gate_mem _ _ _).mp (mem_gate mi)).1 bi).trans
        (p.outside_first j ((gate_mem _ _ _).mp (mem_gate mj)).1 bj).symm
    rcases x with a|(u|i) <;> rcases y with b|(v|j) <;> rcases z with k|(t|n)
    all_goals try cases u
    all_goals try cases v
    all_goals try cases t
    all_goals first
      | exact xy.elim
      | exact xz.elim
      | contradiction
      | rfl
      | exact congrArg Sum.inl (ih _ kid _ (mem_old hy) xy _ (mem_old hz) xz)
      | exact False.elim (leaf kid xy) | exact False.elim (leaf kid xz)
      | exact congrArg Sum.inl (tailUnique c xy xz)
      | exact congrArg _ (congrArg _ (local_eq hy hz xy xz))

def geometry (c : Chain) : Geometry (rules c) (w c) (verts c) := by
  refine ⟨⟨fun x => role c x=.root,?_,?_,?_⟩,?_,?_⟩
  · intro x _ root
    refine ⟨fun y _ => clear c _ _ root,?_,?_⟩
    · intro y _ req
      have := (reqRoles c x y req).1.symm.trans root
      contradiction
    · intro y _ yx z _ zy
      have := (reqRoles c y x yx).1.symm.trans (reqRoles c z y zy).2.1
      contradiction
  · exact fun x _ y _ h => (reqRoles c x y h).2.1
  · exact fun x _ y _ z _ => unique c x y z
  · exact fun x _ y _ req => (reqRoles c x y req).2.2
  · intro x _ z _ req
    by_cases h : ∃ y∈verts c, conflict c x y
    · obtain ⟨y,hy,xy⟩ := h
      exact ⟨y,fun t ht xt => uniquePort c x (reqRoles c x z req).1 t ht xt y hy xy⟩
    · exact ⟨x,fun y hy xy => False.elim (h ⟨y,hy,xy⟩)⟩

end
end KS.NormalizedGeometry

end

/-! ## MarkedVerdicts -/
section

namespace KS.MarkedVerdicts
open KS.PrefixMass KS.AnchorAdmission KS.Marked
noncomputable section
open Classical

private theorem placement_cost (g : KS.PrefixMass.Graph V A) (av xs : List V) :
    cost g (xs.reverse++av) = cost g av + ((placements g av xs).map (fun x => x.1+x.2)).sum := by
  induction xs generalizing av with
  | nil => simp [placements]
  | cons v xs ih =>
    simpa [List.append_assoc, placements, cost_cons, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using ih (v::av)

theorem seed_excludes_tail (g : KS.PrefixMass.Graph V A) (light heavy rs : List V) (C : Nat)
    (hz : cost g rs=0) (hn : heavy ≠ []) (cuts : ProperCuts g light heavy rs C)
    (seeded : seed ⟨rs.length,C,placements g rs light⟩=true) : False := by
  have no := cuts.noSeed light.reverse [] (by simp) (.inl hn)
  rw [placement_cost, hz, Nat.zero_add, List.length_reverse] at no
  have s := of_decide_eq_true seeded
  change 6 ≤ C+_ ∧ (C+_)*2^C ≤ 2^((placements g rs light).length+1+rs.length) at s
  rw [KS.LayoutVerdict.placement_length] at s
  exact no (by simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using s)

def atPos (xs : List V) (d : V) (i : Nat) := xs[i]?.getD d

end
end KS.MarkedVerdicts

end

/-! ## MarkedUnary -/
section

namespace KS.MarkedUnary
open KS.PrefixMass KS.AnchorAdmission KS.Marked KS.LayoutMass
noncomputable section
open Classical

private def patterns : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (patterns n).map (false::·) ++ (patterns n).map (true::·)

private def pick {X : Type} : List Bool → List X → List X
  | b::bs, x::xs => if b then x::pick bs xs else pick bs xs
  | _,_ => []

private def flag (bs : List Bool) (i : Nat) := bs[i]?.getD false
private def combined (w : Nat × Nat) := w.1+w.2
private def exponent (w : List (Nat×Nat)) := (w.map combined).sum
private def capRow (t : Trace) (p : Role) (bs : List Bool) :=
  if flag bs p.first && !flag bs p.root then 0
  else 2^(exponent t.light-exponent (pick bs t.light))

private def cap (t : Trace) (p : Role) := ((patterns t.light.length).map (capRow t p)).sum

private theorem rows_checked : traces.all (fun t => (roles t).all (fun p =>
    !heavyChild t p || decide (KS.Layouts.packing t.residual * cap t p <
      2^(t.binade+exponent t.light)))) = true := by decide +kernel

private theorem pattern_width {bs : List Bool} {n : Nat} (h : bs∈patterns n) : bs.length=n := by
  induction n generalizing bs with
  | zero => simp [patterns] at h; subst bs; rfl
  | succ n ih =>
    simp only [patterns,List.mem_append,List.mem_map] at h
    rcases h with ⟨b,h,rfl⟩ | ⟨b,h,rfl⟩ <;> simp [ih h]

private theorem pick_choices (xs : List V) :
    (patterns xs.length).map (fun bs => pick bs xs) = choices xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,patterns,List.map_append,List.map_map,Function.comp_def,pick,
      Bool.false_eq_true,↓reduceIte,choices]
    rw [←ih,List.map_map] ; rfl

private theorem pick_sub (bs : List Bool) (xs : List V) : (pick bs xs).Sublist xs := by
  induction xs generalizing bs with
  | nil => cases bs <;> exact .slnil
  | cons x xs ih =>
    cases bs with
    | nil => exact List.nil_sublist _
    | cons b bs => cases b
                   · exact .cons _ (ih bs)
                   · exact .cons_cons _ (ih bs)

private theorem flag_iff (xs : List V) (d : V) (nd : xs.Nodup) (i : Nat) (hi : i< xs.length)
    (bs : List Bool) (wid : bs.length=xs.length) :
    flag bs i = true ↔ KS.MarkedVerdicts.atPos xs d i ∈ pick bs xs := by
  induction xs generalizing i bs with
  | nil => simp at hi
  | cons x xs ih =>
    have hn := List.nodup_cons.mp nd
    cases bs with
    | nil => simp at wid
    | cons b bs =>
      have wl : bs.length=xs.length := by simpa using wid
      cases i with
      | zero =>
        have nx : x∉pick bs xs := fun h => hn.1 ((pick_sub bs xs).mem h)
        cases b <;> simp [flag,KS.MarkedVerdicts.atPos,pick,nx]
      | succ i =>
        have ib : i< xs.length := by simpa using hi
        have neq : KS.MarkedVerdicts.atPos xs d i ≠ x := by
          intro eq
          have mem : KS.MarkedVerdicts.atPos xs d i ∈ xs := by
            simp [KS.MarkedVerdicts.atPos,List.getElem?_eq_getElem ib]
          exact hn.1 (eq ▸ mem)
        have step := ih hn.2 i ib bs wl
        have unequal : xs[i] ≠ x := fun e => hn.1 (e ▸ (List.getElem_mem ib))
        cases b <;> simpa [pick,flag,KS.MarkedVerdicts.atPos,List.getElem?_eq_getElem ib,unequal] using step

private theorem charged (g : KS.PrefixMass.Graph V A) (xs av s : List V) (sub : s.Sublist av)
    (bs : List Bool) (wid : bs.length=xs.length) :
    cost g s + exponent (pick bs (placements g av xs)) ≤ cost g ((pick bs xs).reverse++s) := by
  induction xs generalizing bs av s with
  | nil => cases bs <;> simp [placements,pick,exponent]
  | cons v xs ih =>
    cases bs with
    | nil => simp at wid
    | cons b bs =>
      have wl : bs.length=xs.length := by simpa using wid
      cases b with
      | false => simpa [placements,pick] using ih (v::av) s (.cons v sub) bs wl
      | true =>
        have lower := cost_increase g v sub
        have rest := ih (v::av) (v::s) (.cons_cons v sub) bs wl
        simp only [placements,pick,↓reduceIte,List.reverse_cons,List.append_assoc,
          List.cons_append,List.nil_append,exponent,List.map_cons,List.sum_cons,combined] at rest ⊢
        omega

private theorem compatible_cap (g : KS.PrefixMass.Graph V A) (rs s : List V) :
    compatibleCount g rs s ≤ KS.GraphRank.residualCount g rs := by
  unfold compatibleCount
  apply Nat.le_trans (List.length_filter_le _ _)
  rw [KS.GraphRank.residualCount_filter g rs (fun z => decide (KS.LayoutTerms.Independent g z)) (fun _ => decide_eq_true_iff)]
  exact Nat.le_refl _

private theorem sum_le {xs : List X} {f h : X→Nat} (le : ∀ x∈xs, f x≤ h x) :
    (xs.map f).sum ≤ (xs.map h).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (le x (by simp)) (ih (fun y hy => le y (by simp [hy])))

private theorem sum_scale {xs : List X} (k : Nat) (f : X→Nat) :
    (xs.map (fun x => k*f x)).sum = k*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.mul_add]

private theorem filter_sum {xs : List X} (p : X→Prop) (f : X→Nat) :
    ((xs.filter (fun x => decide (p x))).map f).sum = (xs.map (fun x => if p x then f x else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : p x <;> simp [h,ih]

private theorem precision_eq (g : KS.PrefixMass.Graph V A) (av xs : List V) :
    cost g (xs.reverse++av)=cost g av+exponent (placements g av xs) := by
  induction xs generalizing av with
  | nil => simp [exponent,placements]
  | cons x xs ih => simpa [placements,exponent,combined,cost_cons,List.append_assoc,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (x::av)

theorem endpoint_cap (g : KS.PrefixMass.Graph V A) (light rs : List V) (C : Nat) (p : Role) (d : V)
    (adm : Admissible ⟨rs.length,C,placements g rs light⟩ p)
    (nd : light.Nodup) (zero : cost g rs=0) (quiet : KS.MarkedLayoutStep.SilentResidual g light rs)
    (req : g.rules.requires (KS.MarkedVerdicts.atPos light d p.first) (KS.MarkedVerdicts.atPos light d p.root)) :
    tightMass g (light++rs) ≤ KS.GraphRank.residualCount g rs * cap ⟨rs.length,C,placements g rs light⟩ p := by
  let t : Trace := ⟨rs.length,C,placements g rs light⟩
  have perm := (List.reverse_perm light).append_right rs
  have B : cost g (light++rs)=exponent t.light := by
    rw [←KS.GradeCounts.cost_perm g perm,precision_eq,zero,Nat.zero_add]
  let contribution := fun (s : List V) => if relaxed g light s then
    compatibleCount g rs s *2^(exponent t.light-cost g s) else 0
  have physical : tightMass g (light++rs) = ((choices light).map contribution).sum := by
    rw [tightMass,B,KS.MarkedLayoutStep.mass_decomposes g light rs _ zero quiet,
      KS.MarkedLayoutStep.markedFamilies,filter_sum]
  change _ ≤ KS.GraphRank.residualCount g rs * ((patterns t.light.length).map (capRow t p)).sum
  have lEq : t.light.length=light.length := KS.LayoutVerdict.placement_length _ _ _
  rw [physical,←pick_choices,List.map_map,lEq,←sum_scale]
  apply sum_le
  intro bs mem
  have wid := pattern_width mem
  let s := pick bs light
  change contribution s ≤ _ * capRow t p bs
  by_cases valid : relaxed g light s
  · have cr := (flag_iff light d nd p.first (lEq ▸ adm.2.1) bs wid)
    have rr := (flag_iff light d nd p.root (lEq ▸ adm.1) bs wid)
    have ok : (flag bs p.first && !flag bs p.root)=false := by
      cases hc : flag bs p.first <;> cases hr : flag bs p.root <;> try rfl
      have ib : p.root < light.length := lEq ▸ adm.1
      have rootMem : KS.MarkedVerdicts.atPos light d p.root ∈ light := by
        simp [KS.MarkedVerdicts.atPos,List.getElem?_eq_getElem ib]
      exact absurd (rr.mpr (valid.2 _ (cr.mp hc) _ rootMem req)) (by simp [hr])
    have bound := charged g light rs [] (List.nil_sublist _) bs wid
    have rev := KS.GradeCounts.cost_perm g (List.reverse_perm s)
    have low : exponent (pick bs t.light) ≤ cost g s.reverse := by
      change cost g [] + exponent (pick bs t.light) ≤ cost g (s.reverse++[]) at bound
      simpa only [List.append_nil] using (Nat.le_trans (Nat.le_add_left _ _) bound)
    have e : exponent (pick bs t.light) ≤ cost g s := by rwa [rev] at low
    simp only [contribution,valid,↓reduceIte,capRow,ok,Bool.false_eq_true]
    exact Nat.mul_le_mul (compatible_cap g rs s) (Nat.pow_le_pow_right (by decide) (by omega))
  · simp [contribution,valid]

theorem seeded_role (g : KS.PrefixMass.Graph V A) (light heavy rs : List V) (C : Nat) (p : Role) (d : V)
    (listed : (⟨rs.length,C,placements g rs light⟩ : Trace) ∈ traces)
    (adm : Admissible ⟨rs.length,C,placements g rs light⟩ p)
    (cuts : ProperCuts g light heavy rs C) (zero : cost g rs=0)
    (pack : KS.GraphRank.residualCount g rs ≤ KS.Layouts.packing rs.length)
    (nd : light.Nodup) (quiet : KS.MarkedLayoutStep.SilentResidual g light rs)
    (entry : 2^(C+cost g ((light++heavy)++rs)) ≤ tightMass g ((light++heavy)++rs))
    (req : g.rules.requires (KS.MarkedVerdicts.atPos light d p.first) (KS.MarkedVerdicts.atPos light d p.root))
    (role : heavyChild ⟨rs.length,C,placements g rs light⟩ p=true) : False := by
  by_cases hn : heavy≠[]
  · exact KS.MarkedVerdicts.seed_excludes_tail g light heavy rs C zero hn cuts (Bool.and_eq_true_iff.mp role).1
  have he : heavy=[] := Classical.byContradiction hn
  simp only [he,List.append_nil] at entry
  let t : Trace := ⟨rs.length,C,placements g rs light⟩
  have cert := List.all_eq_true.mp (List.all_eq_true.mp rows_checked _ listed) p ((mem_roles_iff t p).mpr adm)
  change (!heavyChild t p || decide (_ < _))=true at cert
  change heavyChild t p=true at role
  simp only [role,Bool.not_true,Bool.false_or,decide_eq_true_eq] at cert
  have b := endpoint_cap g light rs C p d adm nd zero quiet req
  have pre := precision_eq g rs light
  rw [KS.GradeCounts.cost_perm g ((List.reverse_perm light).append_right rs),zero,Nat.zero_add] at pre
  apply Nat.not_lt_of_ge entry
  rw [pre]
  exact (b.trans (Nat.mul_le_mul_right _ pack)).trans_lt cert

end
end KS.MarkedUnary

end

/-! ## MarkedPrefixCases -/
section

namespace KS.MarkedPrefixCases
open KS.PrefixMass KS.LayoutTerms KS.LayoutMass KS.MarkedLayoutStep
noncomputable section
open Classical

private theorem zero_cost (g : KS.PrefixMass.Graph V A) : cost g [] = 0 := by
  have zero (xs : List A) : number (hit g []) xs = 0 := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [number,hit,ih] at *
  simpa [cost] using zero g.anchors

private theorem empty_valid (g : KS.PrefixMass.Graph V A) (av : List V) : relaxed g av [] := by
  simp [relaxed]

private theorem self_valid (g : KS.PrefixMass.Graph V A) (av : List V) (x : V)
    (self : ∀ y ∈ av, g.rules.requires x y → y=x) : relaxed g av [x] := by
  simpa [relaxed,g.rules.irreflexive] using self

private theorem light_units (e w : Nat) (he : 1 ≤ e) (hw : w ≤ 1) :
    2^(e-1) ≤ 2^(e-w) := Nat.pow_le_pow_right (by decide) (by omega)

theorem two_singletons (g : KS.PrefixMass.Graph V A) (x y : V) (e : Nat) (he : 1 ≤ e)
    (xy : ¬g.rules.requires x y) (yx : ¬g.rules.requires y x)
    (cx : cost g [x] ≤ 1) (cy : cost g [y] ≤ 1) :
    2 * 2^e ≤ mass g e [x,y] := by
  have goodx : relaxed g [x,y] [x] := self_valid g _ _ (by simp [xy])
  have goody : relaxed g [x,y] [y] := self_valid g _ _ (by simp [yx])
  have hpow : 2^(e-1) * 2 = 2^e := by rw [←Nat.pow_succ]; congr 1; omega
  have hx := light_units e _ he cx
  have hy := light_units e _ he cy
  simp only [mass,choices,List.map_nil,List.map_cons,List.nil_append,List.cons_append,
    List.sum_cons,List.sum_nil]
  simp only [term,empty_valid,goodx,goody,if_true,KS.Propagation.units,zero_cost,Nat.sub_zero]
  omega

private theorem marked_single (g : KS.PrefixMass.Graph V A) (v : V) : markedFamilies g [v] = [[],[v]] := by
  have good := self_valid g [v] v (by simp)
  simp [markedFamilies,choices,empty_valid,good]

private theorem three_rows (g : KS.PrefixMass.Graph V A) (x y : V) : 3 ≤ compatibleCount g [x,y] [] := by
  have ok : ∀ z : List V, Compatible g [] z := by simp [Compatible]
  simp [compatibleCount,families,choices,Independent,ok,g.rules.irreflexive]

private theorem two_rows (g : KS.PrefixMass.Graph V A) (v x y : V)
    (one : ¬g.rules.conflict v x ∨ ¬g.rules.conflict v y) :
    2 ≤ compatibleCount g [x,y] [v] := by
  by_cases a : g.rules.conflict v x <;> by_cases b : g.rules.conflict v y <;>
    simp_all [compatibleCount,families,choices,Independent,Compatible,g.rules.irreflexive]

theorem child_on_edge (g : KS.PrefixMass.Graph V A) (v x y : V) (e : Nat) (he : 1 ≤ e)
    (zero : cost g [x,y]=0) (silent : SilentResidual g [v] [x,y])
    (one : ¬g.rules.conflict v x ∨ ¬g.rules.conflict v y) (light : cost g [v] ≤ 1) :
    4 * 2^e ≤ mass g e [v,x,y] := by
  rw [show [v,x,y]=[v]++[x,y] from rfl,
    MarkedLayoutStep.mass_decomposes g [v] [x,y] e zero silent,marked_single]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,zero_cost,Nat.sub_zero]
  have base := Nat.mul_le_mul_right (2^e) (three_rows g x y)
  have extra := Nat.mul_le_mul (two_rows g v x y one) (light_units e _ he light)
  have hpow : 2^(e-1) * 2 = 2^e := by rw [←Nat.pow_succ]; congr 1; omega
  omega

private theorem singleton_of_no_hits (g : KS.PrefixMass.Graph V A) (xs : List V) (v : V) (hv : v ∈ xs)
    (clean : number (hit g xs) g.anchors = 0) : cost g [v] = g.raw v := by
  have le := number_mono (p:=hit g [v]) (q:=hit g xs) (fun a ha => by
    obtain ⟨x,hx,ha⟩ := ha
    have eq : x=v := by simpa using hx
    exact ⟨x,eq ▸ hv,ha⟩) g.anchors
  simp [cost,show number (hit g [v]) g.anchors = 0 by omega]

theorem two_singletons_excluded (g : KS.PrefixMass.Graph V A) (x y : V) (rest heavy : List V)
    (cuts : KS.AnchorAdmission.ProperCuts g (y::x::rest) heavy [] 1)
    (later : heavy≠[] ∨ rest≠[]) (xy : ¬g.rules.requires x y) (yx : ¬g.rules.requires y x)
    (trace : (KS.AnchorAdmission.placements g [] (y::x::rest)).take 2 = [(1,0),(1,0)]) : False := by
  obtain ⟨ry,fy,rx,fx⟩ : g.raw y=1 ∧ fresh g y []=0 ∧ g.raw x=1 ∧ fresh g x [y]=0 := by
    simpa [KS.AnchorAdmission.placements,and_assoc] using trace
  have whole : cost g [x,y] = 2 := by simp [cost_cons,zero_cost,rx,ry,fx,fy]
  have clean : number (hit g [x,y]) g.anchors=0 := by simpa [cost,rx,ry] using whole
  have cx := singleton_of_no_hits g [x,y] x (by simp) clean
  have cy := singleton_of_no_hits g [x,y] y (by simp) clean
  have low := two_singletons g x y 2 (by decide) xy yx (by omega) (by omega)
  have cut := cuts.below [x,y] rest (by simp) later
  simp [tightMass,whole] at cut; omega

theorem child_on_edge_excluded (g : KS.PrefixMass.Graph V A) (v x y mark : V) (rest heavy : List V)
    (cuts : KS.AnchorAdmission.ProperCuts g (v::rest) heavy [x,y] 2)
    (later : heavy≠[] ∨ rest≠[]) (distinct : x≠y)
    (privatePort : ∀ t∈[x,y], g.rules.conflict v t → t=mark)
    (zero : cost g [x,y]=0) (silent : SilentResidual g [v] [x,y])
    (trace : (KS.AnchorAdmission.placements g [x,y] (v::rest)).head?=some (1,0)) : False := by
  obtain ⟨raw,f⟩ : g.raw v=1 ∧ fresh g v [x,y]=0 := by simpa [KS.AnchorAdmission.placements] using trace
  have whole : cost g [v,x,y] = 1 := by rw [cost_cons,zero,raw,f]
  have light : cost g [v] ≤ 1 := by
    have h := cost_mono g (show [v].Sublist [v,x,y] from List.Sublist.cons_cons _ (by simp))
    omega
  have can : ¬g.rules.conflict v x ∨ ¬g.rules.conflict v y := by
    by_cases h : g.rules.conflict v x
    · exact Or.inr (fun j => distinct ((privatePort x (by simp) h).trans (privatePort y (by simp) j).symm))
    · exact Or.inl h
  have low := child_on_edge g v x y 1 (by decide) zero silent can light
  have cut := cuts.below [v] rest (by simp) later
  simp [tightMass,whole] at cut; omega

def OwnedRoot (g : KS.PrefixMass.Graph V A) (light : List V) (root : Nat) : Prop :=
  ∀ (i j : Nat) (hi : i< light.length) (hj : j< light.length),
    g.rules.requires light[i] light[j] → j=root

theorem twoSingletons_role (g : KS.PrefixMass.Graph V A) (light heavy rs : List V) (C : Nat)
    (p : KS.Marked.Role) (cuts : KS.AnchorAdmission.ProperCuts g light heavy rs C)
    (adm : KS.Marked.Admissible ⟨rs.length,C,KS.AnchorAdmission.placements g rs light⟩ p)
    (h : KS.Marked.twoSingletons ⟨rs.length,C,KS.AnchorAdmission.placements g rs light⟩ p = true)
    (owned : OwnedRoot g light p.root) : False := by
  obtain ⟨r,c,spec,after⟩ : rs=[] ∧ C=1 ∧
      (KS.AnchorAdmission.placements g rs light).take 2 = [(1,0),(1,0)] ∧ 2≤ p.root := by
    simpa [KS.Marked.twoSingletons,and_assoc] using h
  subst rs; subst C
  have room : p.root < light.length := by simpa only [KS.LayoutVerdict.placement_length] using adm.1
  cases light with
  | nil => simp at room
  | cons a tl =>
    cases tl with
    | nil => simp at room; omega
    | cons b rest =>
      have rem : rest ≠ [] := by intro eq; simp [eq] at room; omega
      have nokBA : ¬g.rules.requires b a := by
        intro rq
        have slot := owned 1 0 (by simp) (by simp) rq
        omega
      have nokAB : ¬g.rules.requires a b := by
        intro rq
        have slot := owned 0 1 (by simp) (by simp) rq
        omega
      exact two_singletons_excluded g b a rest heavy cuts (.inr rem) nokBA nokAB spec

theorem firstOnEdge_role (g : KS.PrefixMass.Graph V A) (light heavy rs : List V) (C : Nat)
    (p : KS.Marked.Role) (cuts : KS.AnchorAdmission.ProperCuts g light heavy rs C)
    (adm : KS.Marked.Admissible ⟨rs.length,C,KS.AnchorAdmission.placements g rs light⟩ p)
    (h : KS.Marked.firstOnEdge ⟨rs.length,C,KS.AnchorAdmission.placements g rs light⟩ p = true)
    (distinct : rs.Nodup) (zero : cost g rs=0) (quiet : SilentResidual g light rs)
    (port : ∀ v, light[p.first]? = some v →
      ∃ mark, ∀ t∈rs, g.rules.conflict v t → t=mark) : False := by
  obtain ⟨r,c,spec,root,child,_⟩ : rs.length=2 ∧ C=2 ∧
      (KS.AnchorAdmission.placements g rs light).head?=some (1,0) ∧
      p.root=1 ∧ p.first=0 ∧ p.second.isNone=true := by
    simpa only [KS.Marked.firstOnEdge,Bool.and_eq_true,beq_iff_eq,and_assoc] using h
  subst C
  have room : p.root < light.length := by simpa only [KS.LayoutVerdict.placement_length] using adm.1
  cases rs with
  | nil => simp at r
  | cons x tail =>
    cases tail with
    | nil => simp at r
    | cons y tl =>
      have z : tl=[] := by simpa using r
      subst tl
      have xy : x≠y := by simpa using distinct
      cases light with
      | nil => simp at room
      | cons v rest =>
        have rem : rest ≠ [] := by intro eq; simp [eq,root] at room
        obtain ⟨mark,unique'⟩ := port v (by simp [child])
        apply child_on_edge_excluded g v x y mark rest heavy cuts (.inr rem) xy unique' zero _ spec
        intro u hu w hw
        apply quiet u hu w
        rcases List.mem_append.mp hw with left|right
        · have eq : w=v := by simpa using left
          exact List.mem_append_left _ (List.mem_cons.mpr (Or.inl eq))
        · exact List.mem_append_right _ right

end
end KS.MarkedPrefixCases

end

/-! ## MarkedOwnership -/
section

namespace KS.MarkedOwnership
open KS.PrefixMass KS.AnchorAdmission KS.Marked KS.MarkedPrefixCases KS.MarkedLayoutStep
noncomputable section
open Classical

structure Forks (g : KS.PrefixMass.Graph V A) (pos rs : List V) : Prop where
  unique : ∀ x∈pos, ∀ r∈pos, ∀ s∈pos, g.rules.requires x r → g.rules.requires x s → r=s
  noChain : ∀ x∈pos, ∀ y∈pos, ∀ z∈pos, g.rules.requires x y → g.rules.requires y z → False
  shape : ∀ x ∈ pos, ∀ r ∈ pos, g.rules.requires x r →
    2 ≤ g.raw r ∧ number (g.touches r) g.anchors = 0 ∧ number (g.touches x) g.anchors ≤ 1
  port : ∀ x ∈ pos, ∀ r ∈ pos, g.rules.requires x r →
    ∃ mark, ∀ v∈rs, g.rules.conflict x v → v=mark

theorem Forks.absorb {g : KS.PrefixMass.Graph V A} {pos rs : List V} (f : Forks g pos rs)
    (move : V → A → Prop) (pos' rs' : List V)
    (pin : ∀ x∈pos', x∈pos) (rin : ∀ x∈rs', x∈rs) :
    Forks (KS.AbsorbedMass.absorb g move) pos' rs' := by
  refine ⟨fun x hx r hr s hs => f.unique x (pin _ hx) r (pin _ hr) s (pin _ hs),
    fun x hx y hy z hz => f.noChain x (pin _ hx) y (pin _ hy) z (pin _ hz),?_,?_⟩
  · intro x hx r hr rq
    obtain ⟨w,a,b⟩ := f.shape x (pin _ hx) r (pin _ hr) rq
    have fewer (v : V) := number_mono (p:=fun a => g.touches v a ∧ ¬move v a)
      (q:=g.touches v) (fun _ h => h.1) g.anchors
    have fr := fewer r
    have fx := fewer x
    simp only [KS.AbsorbedMass.absorb]
    omega
  · intro x hx r hr rq
    obtain ⟨m,h⟩ := f.port x (pin _ hx) r (pin _ hr) rq
    exact ⟨m,fun y hy => h y (rin _ hy)⟩

private abbrev tr (g : KS.PrefixMass.Graph V A) (light rs : List V) (C : Nat) : Trace :=
  ⟨rs.length,C,placements g rs light⟩

private theorem stats (g : KS.PrefixMass.Graph V A) (light av : List V) (C i : Nat) (hi : i< light.length) :
    (entry (tr g light av C) i).1 = g.raw light[i] ∧
    (entry (tr g light av C) i).2 ≤ number (g.touches light[i]) g.anchors := by
  induction light generalizing av i with
  | nil => simp at hi
  | cons v tail ih =>
    cases i with
    | zero =>
      exact ⟨rfl,number_mono (p:=fun a => g.touches v a ∧ ¬hit g av a)
        (q:=g.touches v) (fun _ h => h.1) _⟩
    | succ i => exact ih (v::av) i (by simpa using hi)

private theorem edgeRole (g : KS.PrefixMass.Graph V A) (light heavy rs : List V) (C : Nat)
    (f : Forks g (light++heavy) rs) {i j : Nat} (hi : i< light.length) (hj : j< light.length)
    (req : g.rules.requires light[i] light[j]) :
    Admissible (tr g light rs C) ⟨j,i,none⟩ := by
  have h := f.shape _ (List.mem_append_left _ (List.getElem_mem hi)) _
    (List.mem_append_left _ (List.getElem_mem hj)) req
  have child := stats g light rs C i hi
  have root := stats g light rs C j hj
  have ne : i≠j := by
    rintro rfl
    have mem := List.mem_append_left heavy (List.getElem_mem hi)
    exact f.noChain _ mem _ mem _ mem req req
  refine ⟨?_,?_,by simp,?_⟩
  · simpa only [tr,KS.LayoutVerdict.placement_length] using hj
  · simpa only [tr,KS.LayoutVerdict.placement_length] using hi
  · simp only [permitted, Bool.and_true,decide_eq_true_eq]
    omega

theorem root_owns_light (g : KS.PrefixMass.Graph V A) (light heavy rs : List V) (C : Nat)
    (f : Forks g (light++heavy) rs) (ht : tr g light rs C ∈ traces)
    (nd : light.Nodup) {i j : Nat} (hi : i< light.length) (hj : j< light.length)
    (req : g.rules.requires light[i] light[j]) : OwnedRoot g light j := by
  intro k l hk hl rq
  have overlap' := any_two_overlap ht (edgeRole g light heavy rs C f hi hj req)
    (edgeRole g light heavy rs C f hk hl rq)
  have mem (n) (in_ : n< light.length) : light[n]∈light++heavy := List.mem_append_left _ (List.getElem_mem in_)
  have notJK : j ≠ k := by rintro rfl; exact f.noChain _ (mem _ hi) _ (mem _ hj) _ (mem _ hl) req rq
  have notIL : i ≠ l := by rintro rfl; exact f.noChain _ (mem _ hk) _ (mem _ hi) _ (mem _ hj) rq req
  have ifIK : i=k → l=j := by
    rintro rfl
    have eq := f.unique _ (mem _ hi) _ (mem _ hl) _ (mem _ hj) rq req
    have mapped := congrArg (fun x => light.idxOf x) eq
    simpa only [nd.idxOf_getElem] using mapped
  simp only [overlap,Role.slots,List.any_cons,List.contains_cons,List.contains_nil,
    List.any_nil,Bool.or_false,beq_iff_eq,Bool.or_eq_true,Option.toList_none] at overlap'
  grind

theorem active_seed [DecidableEq V] (g : KS.PrefixMass.Graph V A) (light heavy rs : List V) (C : Nat)
    (f : Forks g (light++heavy) rs) (ht : tr g light rs C ∈ traces)
    (quiet : SilentResidual g light rs) (nd : ((light++heavy)++rs).Nodup)
    (zero : cost g rs=0) (cuts : ProperCuts g light heavy rs C)
    {i j : Nat} (hi : i< light.length) (hj : j< light.length)
    (req : g.rules.requires light[i] light[j]) :
    Admissible (tr g light rs C) ⟨j,i,none⟩ ∧ heavyChild (tr g light rs C) ⟨j,i,none⟩=true := by
  let p : Role := ⟨j,i,none⟩
  have adm := edgeRole g light heavy rs C f hi hj req
  refine ⟨adm,?_⟩
  rcases marked_classification ht adm with h|h|h|h
  · exact h
  · simp [oneRemaining] at h
  · exact False.elim (twoSingletons_role g light heavy rs C p cuts adm h
      (root_owns_light g light heavy rs C f ht (List.nodup_append.mp (List.nodup_append.mp nd).1).1 hi hj req))
  · apply False.elim
    refine firstOnEdge_role g light heavy rs C p cuts adm h (List.nodup_append.mp nd).2.1 zero quiet ?_
    intro v hv
    have eq : light[i]=v := by simpa [p,List.getElem?_eq_getElem hi] using hv
    exact eq ▸ f.port _ (List.mem_append_left _ (List.getElem_mem hi)) _
      (List.mem_append_left _ (List.getElem_mem hj)) req

private theorem properCuts (g : KS.PrefixMass.Graph V A) (light heavy rs : List V) (C : Nat)
    (unique : ((light++heavy)++rs).Nodup)
    (two : ∀ v∈light++heavy, number (g.touches v) g.anchors ≤ 2)
    (proper : ∀ missing chosen : List V, (missing++chosen).Perm (light++heavy) → missing ≠ [] →
      tightMass g (chosen++rs)<2^(C+cost g (chosen++rs)))
    (entry : 2^(C+cost g ((light++heavy)++rs)) ≤ tightMass g ((light++heavy)++rs))
    (upper : tightMass g ((light++heavy)++rs) < 2^((C+1)+cost g ((light++heavy)++rs)))
    (viol : 2^((light++heavy).length+rs.length) <
      KS.Propagation.population (tightMass g ((light++heavy)++rs))*2^C) : ProperCuts g light heavy rs C := by
  open KS.GradeCounts in
    have reorder : (heavy++light.reverse).Perm (light++heavy) :=
      (List.Perm.append_left heavy (List.reverse_perm light)).trans List.perm_append_comm
    have allp := reorder.append_right rs
    apply KS.ProperCuts.of_minimal g light heavy rs C (allp.nodup_iff.mpr unique)
      (fun v hv => two v (reorder.mem_iff.mp hv)) (fun m s q => proper m s (q.trans reorder))
    · simpa only [cost_perm g allp,tightMass_perm g allp] using entry
    · rw [show (C+1)+cost g ((light++heavy)++rs)=(C+cost g ((light++heavy)++rs))+1 by omega,
        Nat.pow_succ,Nat.mul_two] at upper
      simpa only [cost_perm g allp,tightMass_perm g allp] using upper
    · simpa only [tightMass_perm g allp,List.length_append,Nat.add_comm light.length heavy.length] using viol

theorem extract_seed [DecidableEq V] (g : KS.PrefixMass.Graph V A) (light heavy rs : List V) (C : Nat)
    (forks : Forks g (light++heavy) rs) (quiet : SilentResidual g light rs)
    (listed : tr g light rs C ∈ traces)
    (zero : cost g rs=0) (pack : KS.GraphRank.residualCount g rs ≤ KS.Scalar.packing rs.length)
    (nd : ((light++heavy)++rs).Nodup) (positive : ∀ v∈light++heavy, 1 ≤ g.raw v)
    (sorted : ((light++heavy).map g.raw).Pairwise (· ≤ ·)) (high : ∀ v∈heavy, 8 ≤ g.raw v)
    (two : ∀ v∈light++heavy, number (g.touches v) g.anchors ≤ 2)
    (proper : ∀ missing chosen : List V, (missing++chosen).Perm (light++heavy) → missing ≠ [] →
      tightMass g (chosen++rs)<2^(C+cost g (chosen++rs)))
    (entry : 2^(C+cost g ((light++heavy)++rs)) ≤ tightMass g ((light++heavy)++rs))
    (upper : tightMass g ((light++heavy)++rs) < 2^((C+1)+cost g ((light++heavy)++rs)))
    (viol : 2^((light++heavy).length+rs.length) < KS.Propagation.population (tightMass g ((light++heavy)++rs))*2^C) :
    ∃ (i j : Nat) (hi : i< light.length) (hj : j< light.length), g.rules.requires light[i] light[j] ∧
      Admissible (tr g light rs C) ⟨j,i,none⟩ ∧ heavyChild (tr g light rs C) ⟨j,i,none⟩=true := by
  by_cases edges : ∃ x∈light, ∃ y∈light, g.rules.requires x y
  · obtain ⟨x,hx,y,hy,h⟩ := edges
    let i := light.idxOf x
    let j := light.idxOf y
    have hi : i< light.length := List.idxOf_lt_length_of_mem hx
    have hj : j< light.length := List.idxOf_lt_length_of_mem hy
    have req : g.rules.requires light[i] light[j] := by simpa [i,j] using h
    exact ⟨i,j,hi,hj,req,active_seed g light heavy rs C forks listed quiet nd zero
      (properCuts g light heavy rs C nd two proper entry upper viol) hi hj req⟩
  · apply False.elim
    apply KS.LayoutExclusion.exclude g light heavy rs C listed zero pack _ nd positive sorted high two proper entry upper viol
    intro x hx y hy rq
    rcases List.mem_append.mp hx with lx|rx
    · rcases List.mem_append.mp hy with ly|ry
      · exact edges ⟨x,lx,y,ly,rq⟩
      · exact (quiet _ ry _ hx).2 rq
    · exact (quiet _ rx _ hy).1 rq

theorem exclude [DecidableEq V] (g : KS.PrefixMass.Graph V A) (light heavy rs : List V) (C : Nat)
    (forks : Forks g (light++heavy) rs) (quiet : SilentResidual g light rs)
    (listed : (⟨rs.length,C,placements g rs light⟩ : Trace) ∈ traces)
    (zero : cost g rs=0) (pack : KS.GraphRank.residualCount g rs ≤ KS.Scalar.packing rs.length)
    (nd : ((light++heavy)++rs).Nodup) (positive : ∀ v∈light++heavy, 1 ≤ g.raw v)
    (sorted : ((light++heavy).map g.raw).Pairwise (· ≤ ·)) (high : ∀ v∈heavy, 8 ≤ g.raw v)
    (two : ∀ v∈light++heavy, number (g.touches v) g.anchors ≤ 2)
    (proper : ∀ missing chosen : List V, (missing++chosen).Perm (light++heavy) → missing ≠ [] →
      tightMass g (chosen++rs)<2^(C+cost g (chosen++rs)))
    (en : 2^(C+cost g ((light++heavy)++rs)) ≤ tightMass g ((light++heavy)++rs))
    (upper : tightMass g ((light++heavy)++rs) < 2^((C+1)+cost g ((light++heavy)++rs)))
    (viol : 2^((light++heavy).length+rs.length) < KS.Propagation.population (tightMass g ((light++heavy)++rs))*2^C) :
    False := by
  obtain ⟨i,j,hi,hj,req,adm,h⟩ := extract_seed g light heavy rs C forks quiet listed zero pack nd
    positive sorted high two proper en upper viol
  exact KS.MarkedUnary.seeded_role g light heavy rs C ⟨j,i,none⟩ light[i] listed adm
    (properCuts g light heavy rs C nd two proper en upper viol) zero
    (by simpa [KS.Scalar.packing,KS.Layouts.packing] using pack)
    (List.nodup_append.mp (List.nodup_append.mp nd).1).1 quiet en
    (by simpa [KS.MarkedVerdicts.atPos,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using req) h

end
end KS.MarkedOwnership

end

/-! ## MarkedCoverage -/
section

namespace KS.MarkedCoverage
open KS.PrefixMass KS.PortGeometry KS.AbsorbedMass KS.GraphRank KS.GradeCounts
open KS.Propagation (population)
noncomputable section
open Classical

theorem population_bound (g : KS.PrefixMass.Graph V A) (p : V → P × Interval) (z : A → P × Interval)
    (u rs : List V) (nd : (u++rs).Nodup) (has : u ≠ []) (hz : cost g rs=0)
    (ne : rs.length ≠ 1) (pack : residualCount g rs ≤ KS.ZeroPacking.H rs.length)
    (zero : ∀ v ∈ u, g.raw v=0 → 3 ≤ degree g v)
    (forks : KS.MarkedOwnership.Forks g u rs)
    (quiet : KS.MarkedLayoutStep.SilentResidual g u rs)
    (as : g.anchors.Pairwise (fun a b => ¬locatedMeet (z a) (z b)))
    (rep : ∀ v a, g.touches v a ↔ locatedMeet (p v) (z a))
    (conflict : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → locatedMeet (p i) (p j) → g.rules.conflict i j)
    (C : Nat)
    (proper : ∀ missing chosen : List V, (missing++chosen).Perm u → missing ≠ [] →
      tightMass g (chosen++rs) < 2^(C+cost g (chosen++rs)))
    (enters : 2^(C+cost g (u++rs)) ≤ tightMass g (u++rs))
    (upper : tightMass g (u++rs) < 2^((C+1)+cost g (u++rs))) :
    population (tightMass g (u++rs))*2^C ≤ 2^(u.length+rs.length) := by
  by_contra! viol
  let move := containedIn g p z u
  let g' := absorb g move
  obtain ⟨light,heavy,order,sorted,_,high,listed⟩ :=
    KS.Coverage.interval_graph_trace g p z u rs nd has hz ne pack zero
      (fun x hx y hy => (quiet x hx y (List.mem_append_right _ hy)).1)
      as rep conflict C proper enters upper viol
  have valid := valid_arena g p z u rs hz (fun v _ a _ => rep v a) conflict
  have complete := order.append_right rs
  have postCut (missing chosen : List V) (eq : (missing++chosen).Perm (light++heavy)) (hm : missing ≠ []) :
      tightMass g' (chosen++rs) < 2^(C+cost g' (chosen++rs)) := by
    have q : (missing++(chosen++rs)).Perm (u++rs) := by
      simpa only [List.append_assoc] using (eq.trans order).append_right rs
    have sub := List.sublist_append_right missing (chosen++rs)
    have within : ∀ v ∈ chosen++rs, v ∈ u++rs := fun v hv => q.mem_iff.mp (sub.mem hv)
    have ok : Valid g move (chosen++rs) :=
      ⟨fun v hv => valid.touched v (within v hv),fun v hv w hw => valid.exclusive v (within v hv) w (within w hw)⟩
    exact (proper_iff g move _ ok ((q.nodup_iff.mpr nd).sublist sub) C).mp (proper _ _ (eq.trans order) hm)
  have lite : ∀ v ∈ light++rs, v ∈ u++rs := by
    intro v hv; rcases List.mem_append.mp hv with hv|hv
    · exact List.mem_append_left _ (order.mem_iff.mp (List.mem_append_left _ hv))
    · exact List.mem_append_right _ hv
  have structure' := forks.absorb move (light++heavy) rs (fun _ h => order.mem_iff.mp h) (fun _ h => h)
  apply KS.MarkedOwnership.exclude g' light heavy rs C structure' (fun x hx y hy => quiet x hx y (lite y hy)) listed
  · exact residual_zero g p z u rs (fun v hr hu => (List.nodup_append.mp nd).2.2 _ hu _ hr rfl) hz
  · change residualCount g rs ≤ KS.Scalar.packing rs.length
    simpa [KS.Scalar.packing,KS.ZeroPacking.H] using pack
  · exact complete.nodup_iff.mpr nd
  · intro v hv
    have mem := order.mem_iff.mp hv
    exact positive_after g p z u mem as (fun a _ => rep v a) (zero v mem)
  · exact sorted
  · exact high
  · exact fun v hv => at_most_two g p z u (order.mem_iff.mp hv) as (fun a _ => rep v a)
  · exact postCut
  · rw [cost_perm g' complete,tightMass_perm g' complete]
    exact (crosses_iff g move _ valid nd C).mp enters
  · rw [cost_perm g' complete,tightMass_perm g' complete]
    exact (proper_iff g move _ valid nd (C+1)).mp upper
  · rw [order.length_eq,tightMass_perm g' complete,←population_eq g move _ valid nd]
    exact viol

end
end KS.MarkedCoverage

end

/-! ## MarkedPositive -/
section

namespace KS.MarkedPositive
open KS.PrefixMass KS.DeletionLinks KS.PortGeometry KS.Simplicial KS.LayoutMarginal KS.GradeCounts
noncomputable section
open Classical

private theorem number_congr (xs : List X) (p q : X→Prop)
    (h : ∀ x∈xs, p x ↔ q x) : number p xs = number q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [number,h x (by simp),ih (fun y hy => h y (by simp [hy]))]

theorem population_bound {V P : Type} [Fintype V] [DecidableEq V]
    (p : V → P × Interval) (r : Rules V) (w : V → Nat) (vs : List V) (nd : vs.Nodup)
    (geo : KS.MarkedClass.Geometry r w vs)
    (rep : ∀ x∈vs, ∀ y∈vs, x≠y → (r.conflict x y ↔ locatedMeet (p x) (p y)))
    (has : ∃ x∈vs, w x≠0) (C : Nat)
    (proper : ∀ missing chosen : List V, (missing++chosen).Perm vs → missing≠[] →
      tightMass (ordinary r w) chosen < 2^(C+cost (ordinary r w) chosen))
    (enters : 2^(C+cost (ordinary r w) vs) ≤ tightMass (ordinary r w) vs)
    (upper : tightMass (ordinary r w) vs < 2^((C+1)+cost (ordinary r w) vs)) :
    Propagation.population (tightMass (ordinary r w) vs)*2^C ≤ 2^vs.length := by
  apply Nat.le_of_not_gt
  intro viol
  obtain ⟨u,rs,az,parts⟩ := OrdinarySplit.exists_parts r w vs nd
  let t := fun x y => locatedMeet (p x) (p y)
  let g := integrated r w az t
  have whole := parts.cover
  have unique := whole.nodup_iff.mpr nd
  obtain ⟨nde,nda,disj⟩ := List.nodup_append.mp unique
  have member {x} (hx : x∈u++rs) : x∈vs := whole.mem_iff.mp (List.mem_append_left _ hx)
  have anchor {a} (ha : a∈az) : a∈vs := whole.mem_iff.mp (List.mem_append_right _ ha)
  have inc (x) (hx : x∈u++rs) (a) (ha : a∈az) : t x a ↔ r.conflict x a :=
    (rep x (member hx) a (anchor ha) (disj x hx a ha)).symm
  have silent (x) (hx : x∈vs) (z : w x=0) (y) (hy : y∈vs) :
      ¬r.requires x y ∧ ¬r.requires y x :=
    ⟨fun e => by have := (geo.weights x hx y hy e).1; omega,
     fun e => by have := (geo.weights y hy x hx e).2; omega⟩
  have quietA : KS.MarkedLayoutStep.SilentResidual (ordinary r w) (u++rs) az := fun a ha x hx =>
    silent a (anchor ha) (parts.anchor_zero a ha) x (whole.mem_iff.mp hx)
  have costs := cost_perm (ordinary r w) whole
  have masses := tightMass_perm (ordinary r w) whole
  have sizes := whole.length_eq
  simp only [List.length_append] at sizes
  obtain ⟨c,scale,lo,hi,bad⟩ := LayoutMarginal.violation_descends_marked r w az (u++rs) t
    parts.anchor_zero parts.independent inc quietA C
    (by simpa only [←costs,←masses,Nat.add_comm] using enters)
    (by simpa only [←costs,←masses,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using upper)
    (by simpa only [List.length_append,sizes,←masses] using viol)
  have ur (x) (hx : x∈u) : x∈u++rs := List.mem_append_left _ hx
  have rr (x) (hx : x∈rs) : x∈u++rs := List.mem_append_right _ hx
  have nonempty : u≠[] := by
    obtain ⟨x,hx,wx⟩ := has
    exact List.ne_nil_of_mem (parts.positive x hx wx)
  have zero : cost g rs=0 := by
    have no (as : List V) (sub : ∀ a∈as, a∈az) : number (hit g rs) as=0 := by
      induction as with
      | nil => rfl
      | cons a as ih =>
        have n : ¬hit g rs a := fun ⟨x,hx,edge⟩ =>
          parts.separate x hx a (sub a (by simp)) ((inc x (rr x hx) a (sub a (by simp))).mp edge)
        simp [number,n,ih (fun y hy => sub y (by simp [hy]))]
    change (rs.map w).sum + number (hit g rs) az = 0
    rw [no az (fun _ h => h),Nat.add_zero]
    apply List.sum_eq_zero_iff_forall_eq_nat.mpr
    intro n hn
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
    exact parts.residual_zero x hx
  have minimal (missing chosen : List V) (order : (missing++chosen).Perm u) (ne : missing≠[]) :
      tightMass g (chosen++rs) < 2^(c+cost g (chosen++rs)) := by
    have sub (x) (hx : x∈chosen++rs) : x∈u++rs := by
      rcases List.mem_append.mp hx with h|h
      · exact ur x (order.mem_iff.mp (List.mem_append_right _ h))
      · exact rr x h
    have z : (missing++((chosen++rs)++az)).Perm vs :=
      (by simpa only [List.append_assoc] using ((order.append_right rs).append_right az).trans whole)
    have raw := proper missing _ z ne
    have cutFree (x) (hx : x∈(chosen++rs)++az) : x∈vs := z.mem_iff.mp (List.mem_append_right _ hx)
    have eq := binade_enters_iff_marked r w az (chosen++rs) t parts.anchor_zero parts.independent
      (fun x hx => inc x (sub x hx)) (fun a ha x hx => silent a (anchor ha) (parts.anchor_zero a ha) x (cutFree x hx)) c
    apply Nat.lt_of_not_ge; intro enters'
    have crossed := eq.mpr (by simpa only [Nat.add_comm] using enters')
    rw [scale] at raw
    simp only [Nat.add_assoc,Nat.add_comm] at raw crossed
    omega
  have fork : KS.MarkedOwnership.Forks g u rs := by
    refine ⟨fun x hx p hp q hq => geo.unique (member (ur _ hx)) (member (ur _ hp)) (member (ur _ hq)),
      fun x hx p hp q hq => geo.noChain (member (ur _ hx)) (member (ur _ hp)) (member (ur _ hq)),?_,?_⟩
    · intro x hx root hr req
      have mx := member (ur _ hx)
      have mr := member (ur _ hr)
      obtain ⟨mark,only⟩ := geo.port x mx root mr req
      have no : number (t root) az=0 := by
        rw [KS.LayoutLabels.number_length]
        have nil : az.filter (fun a => decide (t root a)) = [] :=
          List.filter_eq_nil_iff.mpr (fun a ha h => geo.root_clear mx mr (anchor ha) req
            ((inc _ (ur _ hr) _ ha).mp (of_decide_eq_true h)))
        simp [nil]
      have sub : (az.filter (fun a => decide (t x a))).Sublist az := List.filter_sublist
      have eqs (a) (ha : a∈az.filter (fun a => decide (t x a))) : a=mark := by
        obtain ⟨mem,hit⟩ := List.mem_filter.mp ha
        exact only a (anchor mem) ((inc _ (ur _ hx) _ mem).mp (of_decide_eq_true hit))
      have one : number (t x) az ≤ 1 := by
        rw [KS.LayoutLabels.number_length]
        let ls := az.filter (fun a => decide (t x a))
        have incl : ls ⊆ [mark] := fun _ h => by simp [eqs _ h]
        exact List.Subperm.length_le ((nda.sublist sub).subperm incl)
      exact ⟨(geo.weights x mx root mr req).2,no,one⟩
    · intro x hx root hr req
      obtain ⟨m,h⟩ := geo.port x (member (ur _ hx)) root (member (ur _ hr)) req
      exact ⟨m,fun y hy => h y (member (rr _ hy))⟩
  have settled := MarkedCoverage.population_bound g p p u rs nde nonempty zero parts.ne_one
    parts.packing (fun v hv h => by
      have deg := parts.three v hv h
      change 3≤ number (t v) az
      rw [number_congr az _ _ (inc v (ur v hv))]
      exact deg)
    fork (fun x hx y hy => silent x (member (rr _ hx)) (parts.residual_zero x hx) y (member hy))
    (nda.imp_of_mem (fun ha hb ne h => parts.independent _ ha _ hb ((rep _ (anchor ha) _ (anchor hb) ne).mpr h)))
    (fun _ _ => Iff.rfl) (fun i h j k ne => (rep i (member (ur i h)) j (member (ur j k)) ne).mpr)
    c minimal (by simpa only [Nat.add_comm] using lo)
    (by simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hi)
  exact (Nat.not_lt_of_ge settled) (by simpa using bad)

end
end KS.MarkedPositive

end

/-! ## MarkedInterval -/
section

namespace KS.MarkedInterval
open KS.PrefixMass KS.Simplicial KS.DeletionLinks KS.PortGeometry KS.OrdinaryMinimal
open KS.MarkedClass
open KS.Propagation (population)
noncomputable section
open Classical

private theorem sum_at_most_one (w : V → Nat) (vs : List V) (ones : ∀ x∈vs, w x ≤ 1) :
    (vs.map w).sum ≤ vs.length := by
  induction vs with
  | nil => simp
  | cons x xs ih =>
    have h := ih (fun v hv => ones v (List.mem_cons_of_mem _ hv))
    have k := ones x (by simp)
    simp; omega

private theorem holds (p : V → P × Interval) [Fintype V] [DecidableEq V] (r : Rules V)
    (w : V → Nat) (vs : List V) (nd : vs.Nodup) (geo : Geometry r w vs)
    (rep : ∀ x ∈ vs, ∀ y ∈ vs, x ≠ y → (r.conflict x y ↔ locatedMeet (p x) (p y))) :
    Holds vs.length (cost (ordinary r w) vs) (tightMass (ordinary r w) vs) := by
  induction k : vs.length using Nat.strong_induction_on generalizing vs w with
  | h k ih =>
    rw [←k]
    by_cases empty : vs=[]
    · subst vs
      intro c lo _
      have mass1 : tightMass (ordinary r w) [] = 1 := by
        simp [tightMass,mass,choices,term,relaxed,ordinary,cost,number,KS.Propagation.units]
      rw [mass1] at lo ⊢
      have base : cost (ordinary r w) [] = 0 := rfl
      rw [base,Nat.zero_add] at lo
      have pop : population 1 = 1 := by rw [KS.Propagation.population_step 1]; simp
      simpa [pop] using lo
    have smaller (ys : List V) (w' : V → Nat) (nodup : ys.Nodup)
        (incl : ∀ x∈ys, x∈vs) (lt : ys.length< vs.length) (g' : Geometry r w' ys) :
        Holds ys.length (cost (ordinary r w') ys) (tightMass (ordinary r w') ys) := by
      exact ih ys.length (by omega) w' ys nodup g'
        (fun x hx y hy => rep x (incl x hx) y (incl y hy)) rfl
    by_cases pos : ∃ v ∈ vs, w v ≠ 0
    · intro c lo hi
      by_contra! bad
      have proper := KS.MarkedMinimal.proper_tight r w vs nd geo.roots
        (fun ys nd' inc lt => smaller ys w nd' (fun _ h => inc h) lt (geo.restrict inc)) bad
      have bound := KS.MarkedPositive.population_bound p r w vs nd geo rep pos c proper
        (by simpa only [Nat.add_comm c] using lo)
        (by simpa only [Nat.add_comm (c+1)] using hi)
      omega
    · have zeros : ∀ v∈vs, w v=0 := by simpa using pos
      have free : NoReq r vs := by
        intro x hx y hy req
        have := (geo.weights x hx y hy req).1
        rw [zeros x hx] at this
        omega
      let B := vs.length+1
      have fit : cost (ordinary r w) vs < B := by
        have h₁ := sum_at_most_one w vs (fun x hx => (zeros x hx).le.trans (by decide))
        simpa only [ordinary,cost,number,Nat.add_zero,B,Nat.lt_succ_iff] using h₁
      apply (grid_iff (ordinary r w) vs fit.le).mpr
      intro c lo hi
      by_contra! bad
      obtain ⟨z,_,tail,c',pm,_,lo',hi',bad'⟩ := all_zero_violation_descends p r w vs
        empty nd zeros free rep fit lo (by simpa only [←Nat.add_assoc,Nat.pow_succ] using hi) bad
      have incl (x) (hx : x ∈ tail) := pm.mem_iff.mpr (List.mem_cons_of_mem z hx)
      have sz := pm.length_eq
      simp only [List.length_cons] at sz
      let rest := geo.restrict (ys:=tail) (fun _ h => incl _ h)
      have raisedGeo : Geometry r (raised r z w) tail :=
        ⟨rest.roots, fun x hx y hy req => (free x (incl x hx) y (incl y hy) req).elim, rest.port⟩
      have h₁ := smaller tail (raised r z w) (List.nodup_cons.mp (pm.nodup_iff.mp nd)).2 incl (by omega) raisedGeo
      have f₁ : cost (ordinary r (raised r z w)) tail ≤ B := by
        have bound := sum_at_most_one (raised r z w) tail (by
          intro x hx; rw [raised,zeros x (incl x hx)]; split <;> decide)
        change (tail.map (raised r z w)).sum + 0 ≤ vs.length+1
        omega
      have result := grid_good _ _ f₁ h₁ c' lo' (by simpa [Nat.pow_add,Nat.mul_assoc] using hi')
      omega

theorem population_bound [Fintype V] [DecidableEq V] (p : V → P × Interval) (r : Rules V)
    (w : V → Nat) (vs : List V) (nd : vs.Nodup) (geo : Geometry r w vs)
    (rep : ∀ x∈vs, ∀ y∈vs, x≠y → (r.conflict x y ↔ locatedMeet (p x) (p y)))
    (C : Nat) (lower : 2^(C+cost (ordinary r w) vs) ≤ tightMass (ordinary r w) vs)
    (upper : tightMass (ordinary r w) vs < 2^((C+1)+cost (ordinary r w) vs)) :
    population (tightMass (ordinary r w) vs)*2^C ≤ 2^vs.length := by
  have all := holds p r w vs nd geo rep
  exact all C (by simpa only [Nat.add_comm C] using lower)
    (by simpa only [Nat.add_comm (C+1)] using upper)

end
end KS.MarkedInterval

end

/-! ## MarkedEndpoint -/
section

namespace KS.MarkedEndpoint
open KS.PrefixMass KS.Simplicial KS.DeletionLinks KS.MarkedClass KS.PortGeometry KS.Propagation
noncomputable section
open Classical

private def pull (r : Rules V) (f : U → V) : Rules U :=
  ⟨fun x y => r.conflict (f x) (f y),fun x y => r.symmetric (f x) (f y),
   fun x => r.irreflexive (f x),fun x y => r.requires (f x) (f y)⟩

private theorem choices_map (f : U → V) (s : List U) :
    choices (s.map f) = (choices s).map (List.map f) := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [choices,ih,List.map_map,Function.comp_def]

private theorem mapped_cost (r : Rules V) (w : V → Nat) (f : U → V) (s : List U) :
    cost (ordinary r w) (s.map f) = cost (ordinary (pull r f) (w ∘ f)) s := by
  simp [cost,ordinary,number,List.map_map]

private theorem mapped_mass (r : Rules V) (w : V → Nat) (f : U → V)
    (inj : Function.Injective f) (s : List U) (B : Nat) :
    mass (ordinary r w) B (s.map f) = mass (ordinary (pull r f) (w ∘ f)) B s := by
  unfold mass
  rw [choices_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  have v : relaxed (ordinary r w) (s.map f) (t.map f) ↔
      relaxed (ordinary (pull r f) (w ∘ f)) s t := by
    simp [relaxed,ordinary,pull,inj.eq_iff]
  simp only [Function.comp_apply,term,v,mapped_cost]

theorem list_bound (p : V → P × Interval) (r : Rules V) (w : V → Nat) (vs : List V)
    (nd : vs.Nodup) (geo : Geometry r w vs)
    (rep : ∀ x∈vs, ∀ y∈vs, x≠y → (r.conflict x y ↔ locatedMeet (p x) (p y)))
    (C : Nat) (lower : 2^(C+cost (ordinary r w) vs) ≤ tightMass (ordinary r w) vs)
    (upper : tightMass (ordinary r w) vs < 2^((C+1)+cost (ordinary r w) vs)) :
    population (tightMass (ordinary r w) vs)*2^C ≤ 2^vs.length := by
  let U := {x // x ∈ vs}
  let f : U → V := Subtype.val
  let r' := pull r f
  let g' := ordinary r' (w ∘ f)
  have eqv : vs.attach.map f=vs := List.attach_map_subtype_val vs
  have inj : Function.Injective f := Subtype.val_injective
  have gc : Geometry r' (w ∘ f) vs.attach := by
    refine ⟨⟨fun x => geo.roots.isRoot (f x),?_,?_,?_⟩,?_,?_⟩
    · intro x _ hr
      have z := geo.roots.rootAt (f x) x.property hr
      exact ⟨fun y _ => z.clear _ y.property,fun y _ => z.optional _ y.property,
        fun c _ req y _ => z.childrenAreLeaves _ c.property req _ y.property⟩
    · exact fun i _ j _ => geo.roots.parent _ i.property _ j.property
    · exact fun i _ a _ b _ h k => inj (geo.unique i.property a.property b.property h k)
    · exact fun i _ a _ => geo.weights _ i.property _ a.property
    · intro x _ a _ req
      obtain ⟨m, hm⟩ := geo.port _ x.property _ a.property req
      by_cases mem : m∈vs
      · exact ⟨⟨m,mem⟩,fun y _ h => inj (hm _ y.property h)⟩
      · exact ⟨x,fun y _ h => False.elim (mem ((hm _ y.property h) ▸ y.property))⟩
  have ct : cost (ordinary r w) vs=cost g' vs.attach :=
    (congrArg (cost (ordinary r w)) eqv.symm).trans (mapped_cost r w f vs.attach)
  have mt : tightMass (ordinary r w) vs=tightMass g' vs.attach := by
    unfold tightMass
    rw [ct]
    exact (congrArg (mass (ordinary r w) _) eqv.symm).trans (mapped_mass r w f inj vs.attach _)
  have res := KS.MarkedInterval.population_bound (p ∘ f) r' (w ∘ f) vs.attach
    nd.attach gc
    (fun x _ y _ ne => rep _ x.property _ y.property (fun h => ne (inj h))) C
    (ct ▸ mt ▸ lower) (ct ▸ mt ▸ upper)
  change population (tightMass g' vs.attach)*2^C ≤ 2^vs.attach.length at res
  rw [←mt,List.length_attach] at res
  exact res

theorem population_bound (p : V → P × Interval) (r : Rules V)
    (w : V → Nat) (vs : List V) (nd : vs.Nodup) (geo : Geometry r w vs)
    (rep : ∀ x∈vs, ∀ y∈vs, x≠y → (r.conflict x y ↔ locatedMeet (p x) (p y)))
    (N D L : Nat) (physical : tightMass (ordinary r w) vs*2^D=N*2^(cost (ordinary r w) vs))
    (budget : vs.length+D≤ L) : population N ≤ 2^(L-N.log2) := by
  let W := cost (ordinary r w) vs
  let num := tightMass (ordinary r w) vs
  change num*2^D=N*2^W at physical
  have emp : 2^W ≤ num := empty_unit r w vs W
  have av : 2^D ≤ N := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos W)
    rw [←physical,Nat.mul_comm (2^D)]
    exact Nat.mul_le_mul_right _ emp
  have pos : N≠0 := by have := Nat.two_pow_pos D; omega
  let C := N.log2-D
  have logBound : D ≤ N.log2 := (Nat.le_log2 pos).mpr av
  have cd : C+D=N.log2 := by dsimp [C]; omega
  have pop : population num=population N := by
    have pr := congrArg population physical
    simpa only [Nat.mul_comm num,Nat.mul_comm N,population_scale] using pr
  have lo : 2^(C+W) ≤ num := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos D)
    rw [physical,←Nat.pow_add,show C+W+D=N.log2+W by omega,Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le pos)
  have hi : num < 2^((C+1)+W) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=2^D)
    rw [physical,←Nat.pow_add,show C+1+W+D=N.log2+1+W by omega,Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right ((Nat.log2_lt pos).mp (Nat.lt_succ_self _)) (Nat.two_pow_pos _)
  have cert := list_bound p r w vs nd geo rep C lo hi
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos C)
  rw [←pop,←Nat.pow_add]
  exact Nat.le_trans cert (Nat.pow_le_pow_right (by decide) (by omega))

end
end KS.MarkedEndpoint

end

/-! ## NormalizedEndpoint -/
section

namespace KS.NormalizedChain
open KS.Blocks KS.NormalizedGraph KS.NormalizedFamilies KS.NormalizedGeometry
noncomputable section

theorem population_bound (c : Chain) :
    KS.Propagation.population (endpoint c false) ≤ 2^(size c - (endpoint c false).log2) :=
  KS.MarkedEndpoint.population_bound (place c) (rules c) (w c) (verts c)
    (verts_nodup c) (geometry c) (represents c)
    (endpoint c false) (doublingCount c) (size c) (KS.NormalizedMass.common_scale c)
    (by rw [verts_count,budget])

end
end KS.NormalizedChain

end

/-! ## Endpoint -/
section

namespace KS.Endpoint

def SiteChain (n r : ℕ) (c : ℕ → ℕ) : Prop :=
  c 0 = 1 ∧ c r = n ∧ ∀ i, 1 ≤ i → i ≤ r → ∃ j < i, ∃ k < i, c i = c j + c k

def Target : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ (r : ℕ) (c : ℕ → ℕ), SiteChain n r c →
    Nat.log 2 n + Nat.clog 2 (Nat.digits 2 n).sum ≤ r

theorem digit_sum_eq_population (n : ℕ) :
    (Nat.digits 2 n).sum = Propagation.population n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, Nat.digits_zero]
    · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) hn, List.sum_cons,
          ih (n / 2) (Nat.div_lt_self (by omega) (by decide))]
      rw [Propagation.population_step n, Nat.add_comm]

theorem entry_bounds {n r : ℕ} {c : ℕ → ℕ} (hc : SiteChain n r c)
    (i : ℕ) (hi : i ≤ r) : 1 ≤ c i ∧ c i ≤ 2 ^ i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h0 : i = 0
    · simp [h0, hc.1]
    · obtain ⟨j, hj, k, hk, hsum⟩ := hc.2.2 i (by omega) hi
      obtain ⟨hjp, hjv⟩ := ih j hj (by omega)
      obtain ⟨hkp, hkv⟩ := ih k hk (by omega)
      have h1 : 2 ^ j ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ k ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 2 ^ i = 2 ^ (i - 1) * 2 := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega]
        rw [pow_succ]
      omega

theorem logarithmic_iff {n r : ℕ} {c : ℕ → ℕ} (hc : SiteChain n r c) :
    Nat.log 2 n + Nat.clog 2 (Nat.digits 2 n).sum ≤ r ↔
      Propagation.population n ≤ 2 ^ (r - n.log2) := by
  obtain ⟨hp, hu⟩ := entry_bounds hc r (le_refl r)
  rw [hc.2.1] at hp hu
  have hl : Nat.log 2 n ≤ r := by
    have hs : n < 2 ^ (r + 1) := by
      rw [pow_succ]
      have hpos : 0 < 2 ^ r := Nat.pow_pos (by decide)
      omega
    have := Nat.log_lt_of_lt_pow (by omega : n ≠ 0) hs
    omega
  rw [digit_sum_eq_population, Nat.log2_eq_log_two, ← Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  omega

def retained (n r : ℕ) (c : ℕ → ℕ) : Finset ℕ :=
  ((Finset.range (r + 1)).image c).filter (· ≤ n)

private theorem mem_retained {n r x : ℕ} {c : ℕ → ℕ} :
    x ∈ retained n r c ↔ x ≤ n ∧ ∃ i ≤ r, c i = x := by
  simp [retained, Nat.lt_succ_iff, and_comm]

private theorem retained_parents {n r : ℕ} {c : ℕ → ℕ} (hc : SiteChain n r c)
    {x : ℕ} (hx : x ∈ retained n r c) (hx1 : x ≠ 1) :
    ∃ a ∈ retained n r c, ∃ b ∈ retained n r c, a < x ∧ b < x ∧ x = a + b := by
  obtain ⟨hxn,i,hi,rfl⟩ := mem_retained.mp hx
  have hi1 : i ≠ 0 := fun e => hx1 (e ▸ hc.1)
  obtain ⟨j,hj,k,hk,h⟩ := hc.2.2 i (by omega) hi
  have hjp := (entry_bounds hc j (by omega)).1
  have hkp := (entry_bounds hc k (by omega)).1
  exact ⟨c j, mem_retained.mpr ⟨by omega,j,by omega,rfl⟩,
    c k, mem_retained.mpr ⟨by omega,k,by omega,rfl⟩, by omega, by omega, h⟩

structure Sorted (n length : ℕ) where
  val : Fin (length + 1) → ℕ
  increasing : StrictMono val
  start : val 0 = 1
  finish : val (Fin.last length) = n
  parents : ∀ i, i ≠ 0 → ∃ j < i, ∃ k < i, val i = val j + val k

theorem normalize {n r : ℕ} {c : ℕ → ℕ} (hc : SiteChain n r c) :
    ∃ d ≤ r, Nonempty (Sorted n d) := by
  classical
  let s := retained n r c
  have posn : 1 ≤ n := hc.2.1 ▸ (entry_bounds hc r le_rfl).1
  have first : 1 ∈ s := mem_retained.mpr ⟨posn,0,Nat.zero_le _,hc.1⟩
  have last : n ∈ s := mem_retained.mpr ⟨le_rfl,r,le_rfl,hc.2.1⟩
  have hcard : 0 < s.card := Finset.card_pos.mpr ⟨1,first⟩
  have small : s.card ≤ r + 1 := by
    calc s.card ≤ ((Finset.range (r + 1)).image c).card := Finset.card_filter_le ..
         _ ≤ (Finset.range (r + 1)).card := Finset.card_image_le
         _ = r + 1 := Finset.card_range _
  let d := s.card - 1
  have he : s.card = d + 1 := by dsimp [d]; omega
  let e := s.orderIsoOfFin he
  let v := s.orderEmbOfFin he
  have inv (x : ℕ) (hx : x ∈ s) : v (e.symm ⟨x,hx⟩) = x := by
    change ((e (e.symm ⟨x,hx⟩) : s) : ℕ) = x
    simp
  have hstart : v 0 = 1 := by
    have upper := v.monotone (Fin.zero_le (e.symm ⟨1,first⟩))
    rw [inv] at upper
    obtain ⟨_,i,hi,hv⟩ := mem_retained.mp (s.orderEmbOfFin_mem he 0)
    have hpos := (entry_bounds hc i hi).1
    change c i = v 0 at hv
    omega
  have hend : v (Fin.last d) = n := by
    have lower := v.monotone (Fin.le_last (e.symm ⟨n,last⟩))
    rw [inv] at lower
    have upper := (mem_retained.mp (s.orderEmbOfFin_mem he (Fin.last d))).1
    exact le_antisymm upper lower
  refine ⟨d, by omega, ⟨⟨v,v.strictMono,hstart,hend,?_⟩⟩⟩
  intro i hi
  have hn1 : v i ≠ 1 := fun h => hi (v.injective (h.trans hstart.symm))
  obtain ⟨a,ha,b,hb,hal,hbl,h⟩ := retained_parents hc (s.orderEmbOfFin_mem he i) hn1
  refine ⟨e.symm ⟨a,ha⟩, v.lt_iff_lt.mp ?_, e.symm ⟨b,hb⟩, v.lt_iff_lt.mp ?_, ?_⟩
  · rwa [inv]
  · rwa [inv]
  · rwa [inv,inv]

end KS.Endpoint

end

/-! ## PhysicalPieces -/
section

namespace KS.PhysicalPieces
open KS.Blocks KS.Endpoint KS.NormalizedChain
noncomputable section
open Classical

def Slice (a : Nat → Nat) (start n older : Nat) : Prop := ∀ j< n, ∃ s≤ start+j,
  a (start+(j+1))=a (start+j)+a s ∧ (start≤ s ∨ (j=0 ∧ s=older))

def CanMark (a : Nat → Nat) (start n : Nat) (mark : Bool) : Prop :=
  mark=true → ∃ i, n=i+1 ∧ a (start+n)≠2*a (start+i)

def back (start n : Nat) (mark b : Bool) :=
  start + (if b && mark then n-1 else n)

private def minorIndex {a s n o} (sl : Slice a s n o) (i : Nat) :=
  if h : i< n then Classical.choose (sl i h) else s+i

private theorem chosen {a s n o} (sl : Slice a s n o) {i : Nat} (hi : i< n) :
    minorIndex sl i≤ s+i ∧ a (s+(i+1))=a (s+i)+a (minorIndex sl i) ∧
      (s≤ minorIndex sl i ∨ (i=0 ∧ minorIndex sl i=o)) := by
  simpa only [minorIndex, dif_pos hi] using Classical.choose_spec (sl i hi)

private def localParent {a s n o} (sl : Slice a s n o) (i : Nat) : Option (Fin (i+1)) :=
  if h : s≤ minorIndex sl i then some ⟨minorIndex sl i-s,by
    by_cases hi : i< n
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
    have gate := (chosen sl (show i< n by omega)).2.1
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
  have all (j : Nat) (bound : j≤ n) : pathValue (piece sl b valid) (a s) (a o) j=a (s+j) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero => simp [pathValue]
      | succ j =>
        have c := chosen sl (show j< n by omega)
        rw [pathValue,ih _ (Nat.lt_succ_self _) (by omega), c.2.1]
        change _ + (match localParent sl j with | none => a o | some t => _) = _
        by_cases good : s≤ minorIndex sl j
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

def ForkAt (a : Nat → Nat) (s o : Nat) (f : Fork) : Prop :=
  let P := 2^f.e*a s
  let z := P+a o
  let X := 2^f.d*(2^f.q*P+z)
  a (exitIndex s f-1)=X ∧ a (exitIndex s f)=a (exitIndex s f-1)+z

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

end

namespace KS.PortCertificate
open KS.PhysicalPieces KS.Blocks

theorem covered_bound : OMA.R_oeis_a003313_R2.H1 := by
  intro n L a o hc cv
  have cover : Cover a L o := cv (Cover a)
    (fun n b sl mark => Cover.first sl b mark)
    (fun s o e q d n b old he hq hd fork sl mark =>
      Cover.next old (Fork.mk e q d he hq hd) fork sl b mark)
  exact covered_chain hc cover

end KS.PortCertificate

theorem OMA.solution : OMA.R_oeis_a003313_R2.H1 := KS.PortCertificate.covered_bound
