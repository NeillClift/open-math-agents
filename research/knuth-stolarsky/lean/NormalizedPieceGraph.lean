import NormalizedPorts
import LayoutTerms
import Mathlib.Data.List.Sort

/-! Complete selection list for one physical piece on the interval graph. -/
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

private theorem distinct (p : Piece) (i j : Nat) (gt : j<i) :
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

/-- A bijection by identity of labels. Both omissions operate on a single
set of choices, so coinciding marks have their ordinary set semantics. -/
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

theorem port_mass (p : Piece) (l r : Bool) :
    portMass p l r = ((masks p l r).map (NormalizedPorts.units p p.length)).sum := by
  have sum_same {xs ys : List Nat} (h : xs.Perm ys) : xs.sum=ys.sum := by
    induction h with
    | nil => rfl
    | cons x _ ih => simp [ih]
    | swap => simp [Nat.add_left_comm]
    | trans _ _ ih jh => exact ih.trans jh
  rw [port_expansion]
  exact sum_same ((selections_perm p l r).symm.map _)

end
end KS.NormalizedPieceGraph
