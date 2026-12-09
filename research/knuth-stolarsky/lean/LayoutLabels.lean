import GraphRank
import LayoutTerms
import Mathlib.Data.List.Basic

/-! Binary masks indexed by actual vertex and anchor occurrences. -/
namespace KS.LayoutLabels
open KS.PrefixMass KS.Propagation
noncomputable section
open Classical

/-- The first label occupies the least significant bit. -/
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

theorem code_congr (xs : List A) {p q : A → Prop} (h : ∀ x ∈ xs, p x ↔ q x) :
    code p xs = code q xs := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [code_bit]
  congr 1
  exact propext (exists_congr fun hi => h _ (List.getElem_mem hi))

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
  by_cases hi : i<xs.length <;> simp [hi,fun hj => h _ (List.getElem_mem hj)]

theorem code_none (p : A → Prop) (xs : List A) (h : ∀ x ∈ xs, ¬p x) : code p xs=0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [code_bit]
  simp [fun hi => h _ (List.getElem_mem hi)]

theorem code_at [DecidableEq A] (p : A → Prop) {xs : List A} {x : A} (mem : x ∈ xs) :
    (code p xs).testBit (xs.idxOf x) = decide (p x) := by
  rw [code_bit]
  simp [List.idxOf_lt_length_of_mem mem]

/-- The labels are ordered by their first contact. The permutation preserves
multiplicities without imposing an order on anchors first met together. -/
def Seen (g : Graph V A) (av : List V) (old : List A) : Prop :=
  old.Perm (g.anchors.filter (fun a => decide (hit g av a)))

def newly (g : Graph V A) (av : List V) (v : V) :=
  g.anchors.filter (fun a => decide (g.touches v a ∧ ¬hit g av a))

private theorem partition (xs : List A) (p q : A → Bool) :
    ((xs.filter p) ++ xs.filter (fun a => q a && !p a)).Perm
      (xs.filter (fun a => p a || q a)) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;> simp [hp,hq,List.cons_append] at *
    all_goals first | exact ih | exact List.Perm.cons x ih |
      exact (List.perm_middle.trans (List.Perm.cons x ih))

theorem seen_step (g : Graph V A) (av : List V) (old : List A) (v : V)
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

theorem fresh_length (g : Graph V A) (av : List V) (v : V) :
    (newly g av v).length = fresh g v av := by simp [newly,fresh,number_length]

theorem seen_length (g : Graph V A) (av : List V) (old : List A) (ok : Seen g av old) :
    old.length = number (hit g av) g.anchors := ok.length_eq.trans (number_length _ _).symm

theorem new_mask (g : Graph V A) (av : List V) (old : List A) (v : V) :
    code (g.touches v) (old++newly g av v) =
      ((2^fresh g v av-1) <<< old.length) ||| code (g.touches v) old := by
  rw [code_append,code_all _ (newly g av v) (fun a ha => (of_decide_eq_true (p:=g.touches v a ∧ ¬hit g av a) (List.mem_filter.mp ha).2).1),
    fresh_length,Nat.or_comm]

theorem old_mask (g : Graph V A) (av : List V) (old : List A) (v : V) {x : V} (hx : x ∈ av) :
    code (g.touches x) (old++newly g av v) = code (g.touches x) old := by
  rw [code_append,code_none _ (newly g av v) (fun a ha hx' => (of_decide_eq_true (p:=g.touches v a ∧ ¬hit g av a) (List.mem_filter.mp ha).2).2 ⟨x,hx,hx'⟩)]
  simp

theorem seen_count (g : Graph V A) (av : List V) (old : List A) (ok : Seen g av old) (p : A → Prop) :
    number p old = number p (g.anchors.filter (fun a => decide (hit g av a))) := by
  simp only [number_length]
  exact (ok.filter _).length_eq

private theorem split_count (p q : A → Prop) (xs : List A) :
    number p (xs.filter (fun a => decide (q a))) + number (fun a => p a ∧ ¬q a) xs =
    number p xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases a : p x <;> by_cases b : q x <;> simp [number,a,b] at * <;> omega

theorem shared_plus_fresh (g : Graph V A) (av : List V) (old : List A) (v : V) (ok : Seen g av old) :
    population (code (g.touches v) old) + fresh g v av = number (g.touches v) g.anchors := by
  rw [population_code,seen_count g av old ok]
  exact split_count (g.touches v) (hit g av) g.anchors

theorem selection_population (g : Graph V A) (av : List V) (old : List A) (ok : Seen g av old)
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
