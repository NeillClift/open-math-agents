import Blocks
import PortGeometry
import Mathlib.Data.List.Basic

/-! A chronological piece with two marked ends. All four port choices refer
to the same collection of intervals and the same doubling scale. The left
port can suppress a path from the previous older input, and the right port
can suppress the final minor edge. The two marks may belong to one interval. -/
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

theorem left_unique (p : Piece) {i : Nat} (hi : i<p.length)
    (h : (interval p i).lo=0) : i=0 :=
  p.outside_first i hi ((outside_private p i).mp h)

theorem right_unique (p : Piece) {i : Nat} (h : (interval p i).hi=(p.length : Int)) :
    i+1=p.length := by change ((i+1 : Nat) : Int) = (p.length : Int) at h; exact_mod_cast h

/-- Only these gates have an optional minor term in the interval sum. -/
def gates (p : Piece) : Nat → List Nat
  | 0 => []
  | i+1 => if isDouble p i then gates p i else i::gates p i

theorem gate_mem (p : Piece) (i n : Nat) : i∈gates p n ↔ i<n ∧ ¬isDouble p i := by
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

theorem doubles_mono (p : Piece) {i j : Nat} (h : i≤j) : doubles p i≤doubles p j := by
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

/-- Interval selections, with an exterior first input forbidden on demand. -/
def Valid (p : Piece) (left : Bool) (n : Nat) (s : List Nat) : Prop :=
  (∀ i∈s, i<n ∧ ¬isDouble p i ∧ (left=true → p.minor i≠none)) ∧
  s.Pairwise (fun i j => (interval p j).hi<(interval p i).lo)

private theorem valid_cons (p : Piece) (left : Bool) (n i : Nat) (s : List Nat) :
    Valid p left n (i::s) ↔ i<n ∧ ¬isDouble p i ∧ (left=true → p.minor i≠none) ∧
      Valid p left (inlet p i) s := by
  have inlet_le : inlet p i≤i := by cases eq : p.minor i with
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
        have earlier (h : Valid p left i (k::rest)) : k<i := (h.1 _ (by simp)).1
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
          refine ⟨old,(ih j.val j.isLt).map _ (fun _ _ n h => n (List.cons.inj h).2),?_⟩
          rintro s hv t ht rfl
          obtain ⟨v,_,rfl⟩ := List.mem_map.mp ht
          exact none _ hv

private theorem inlet_le (p : Piece) (i : Nat) : inlet p i≤i := by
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
    have le := doubles_mono p (show inlet p i≤i+1 by have := inlet_le p i; omega)
    have le' : doubles p (i+1) ≤ doubles p n := doubles_mono p lt
    change (doubles p (i+1)-doubles p (inlet p i))+(s.map (weight p)).sum≤doubles p n
    exact (Nat.add_le_add_left sub _).trans (by rw [Nat.sub_add_cancel le]; exact le')

def units (p : Piece) (n : Nat) (s : List Nat) := 2^(doubles p n - (s.map (weight p)).sum)
def numerator (p : Piece) (left : Bool) (n : Nat) :=
  ((families p left n).map (units p n)).sum

private theorem two_sums (xs : List X) (f : X → Nat) :
    (xs.map (fun x => f x+f x)).sum = (xs.map f).sum+(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

/-- The bit-counting interpretation on a piece is valid at its two input
settings independently. Its physical exponent counts chronological doublings;
selecting an interval cancels precisely the doublings it bypasses. -/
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
          have hle := doubles_mono p (show j.val≤i by have := j.isLt; omega)
          simp only [Function.comp_apply,units,List.map_cons,List.sum_cons,weight,same,inlet,hm,Option.elim_some]
          congr 1
          omega

def selections (p : Piece) (left right : Bool) := families p left (p.outputIndex right)

/-- Both boundary mark conditions belong to the same selection. In particular
when the single optional gate carries both marks, it is removed only once. -/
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
