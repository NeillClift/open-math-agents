import Endpoint
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Crossing occurrences in a physical, parent-labelled addition chain

The two incoming occurrences at a gate have distinct names even for a
doubling. Unfold each path back from an endpoint and stop at its first
edge across a cut. This works at every cut before any fork normalization.
-/

namespace KS.Crossings

/-- The parents of gate `i+1` have indices in `0,…,i`. -/
abbrev Parents := (i : Nat) → Bool → Fin (i+1)

/-- A named edge entering gate `i+1`. -/
abbrev Edge := Nat × Bool

def source (p : Parents) (e : Edge) : Nat := p e.1 e.2

def crossing (p : Parents) (r : Nat) (e : Edge) : Prop :=
  source p e < r ∧ r ≤ e.1+1

/-- The two copies in a doubled parent represent different parent edges. A
label can recur later in the list when several paths reach its head. -/
def frontier (p : Parents) (r : Nat) : Nat → List Edge
  | 0 => []
  | i+1 => if i+1 < r then [] else
      (if (p i false).val < r then [(i,false)] else frontier p r (p i false).val) ++
      (if (p i true).val < r then [(i,true)] else frontier p r (p i true).val)
termination_by i => i
decreasing_by all_goals exact (p _ _).isLt

theorem frontier_crosses (p : Parents) (r i : Nat) {e : Edge}
    (h : e ∈ frontier p r i) : crossing p r e ∧ e.1+1 ≤ i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [frontier] at h
    | succ i =>
      rw [frontier] at h
      split at h
      · simp at h
      · rename_i ge
        have branch (b : Bool) (hb : e ∈ (if (p i b).val < r then [(i,b)] else frontier p r (p i b).val)) :
            crossing p r e ∧ e.1+1 ≤ i+1 := by
          split at hb
          · rename_i hc
            have he := List.mem_singleton.mp hb
            subst e
            exact ⟨⟨hc, by omega⟩, le_rfl⟩
          · obtain ⟨hc, hi⟩ := ih _ (p i b).isLt hb
            exact ⟨hc, hi.trans (Nat.le_of_lt (p i b).isLt)⟩
        rcases List.mem_append.mp h with hl | hr
        · exact branch false hl
        · exact branch true hr

/-- Re-evaluate exactly the parent reads at the frontier. -/
def mass (p : Parents) (v : Nat → Nat) (edges : List Edge) :=
  (edges.map (fun e => v (source p e))).sum

theorem frontier_value (p : Parents) (v : Nat → Nat) (L : Nat)
    (r : Nat) (sums : ∀ i, r ≤ i+1 → i < L → v (i+1) = v (p i false) + v (p i true))
    (positive : 0 < r) (i : Nat) (above : r ≤ i) (upto : i ≤ L) :
    mass p v (frontier p r i) = v i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [frontier, if_neg (by omega)]
      have branch (b : Bool) :
          mass p v (if (p i b).val < r then [(i,b)] else frontier p r (p i b).val) = v (p i b) := by
        split
        · simp [mass,source]
        · exact ih _ (p i b).isLt (by omega) (by have := (p i b).isLt; omega)
      rw [sums i above (by omega)]
      have hsplit (a b : List Edge) : mass p v (a++b) = mass p v a + mass p v b := by
        simp [mass,List.sum_append]
      rw [hsplit,branch,branch]

/-- Number of directed paths from the earlier vertex `j` to the later
vertex `i`, allowing the empty path at its own vertex. -/
def paths (p : Parents) (j : Nat) : Nat → Nat
  | 0 => if j = 0 then 1 else 0
  | i+1 => if j = i+1 then 1 else paths p j (p i false) + paths p j (p i true)
termination_by i => i
decreasing_by all_goals exact (p _ _).isLt

theorem paths_before (p : Parents) (j i : Nat) (before : i < j) : paths p j i = 0 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [paths, show j ≠ 0 by omega]
    | succ i =>
      rw [paths, if_neg (by omega)]
      have a := (p i false).isLt
      have b := (p i true).isLt
      rw [ih _ a (by omega), ih _ b (by omega)]

/-- Multiplicity of an individual crossing occurrence is the number of paths
from its head to the endpoint. Both slots of the cut gate thus have the same
coefficient `C`, including when their sources coincide. -/
theorem occurrence_count (p : Parents) (r : Nat) (e : Edge) (he : crossing p r e)
    (i : Nat) : (frontier p r i).count e = paths p (e.1+1) i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [frontier,paths]
    | succ i =>
      rw [frontier]
      split
      · rename_i hi
        rw [paths_before _ _ _ (by have := he.2; omega)]
        rfl
      · by_cases headEq : e.1 = i
        · rcases e with ⟨j,b⟩
          simp only at headEq; subst j
          have before (b' : Bool) : (frontier p r (p i b')).count (i,b) = 0 := by
            rw [ih _ (p i b').isLt, paths_before _ _ _ (p i b').isLt]
          have hslot : (p i b).val < r := he.1
          cases b <;> by_cases h0 : (p i false).val < r <;> by_cases h1 : (p i true).val < r <;>
            simp_all [List.count_append, paths] <;>
            split <;> first | omega | simpa [ih _ (p i false).isLt] using before.1 |
                                       simpa [ih _ (p i true).isLt] using before.2
        · have branch (b : Bool) :
              (if (p i b).val < r then [(i,b)] else frontier p r (p i b).val).count e =
              paths p (e.1+1) (p i b) := by
            split
            · rename_i low
              rw [paths_before _ _ _ (by have := he.2; omega)]
              have neq : (i,b) ≠ e := fun h => headEq (congrArg Prod.fst h.symm)
              simp [neq]
            · exact ih _ (p i b).isLt
          rw [List.count_append,branch,branch,paths,if_neg (by omega)]

/-- If a prefix is changed, agreement at all prefix operands actually
read by a path to the endpoint suffices for preservation. Neither the
untouched prefix entries nor intermediate suffix values are hypotheses. -/
theorem preserves_suffix (p : Parents) (v v' : Nat → Nat) (L r : Nat)
    (sums : ∀ i < L, v (i+1) = v (p i false) + v (p i true))
    (sums' : ∀ i, r ≤ i+1 → i < L → v' (i+1) = v' (p i false) + v' (p i true))
    (positive : 0 < r) (range : r ≤ L)
    (same : ∀ e ∈ frontier p r L, v (source p e) = v' (source p e)) :
    v L = v' L := by
  rw [← frontier_value p v L r (fun i _ => sums i) positive L range le_rfl,
      ← frontier_value p v' L r sums' positive L range le_rfl]
  exact congrArg List.sum (List.map_congr_left same)

private theorem count_compat (ds : DecidableEq Edge) (e : Edge) (l : List Edge) :
    @List.count Edge (@instBEqOfDecidableEq Edge ds) e l = l.count e := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases he : a = e
    · subst a; simp [ih]
    · simp [he, ih]

/-- The values below the cut can be arbitrary input labels. Only the gates
at and above the cut have to respect the parent equations. -/
theorem cut_equation_from (p : Parents) (v : Nat → Nat) (L r : Nat)
    (sums : ∀ i, r ≤ i+1 → i<L → v (i+1) = v (p i false)+v (p i true))
    (positive : 0 < r) (range : r ≤ L) :
    v L = ∑ e ∈ (frontier p r L).toFinset, paths p (e.1+1) L * v (source p e) := by
  rw [← frontier_value p v L r sums positive L range le_rfl]
  unfold mass
  rw [Finset.sum_list_map_count]
  apply Finset.sum_congr rfl
  intro e he
  have co := occurrence_count p r e (frontier_crosses p r L (List.mem_toFinset.mp he)).1 L
  rw [count_compat, co]
  simp [nsmul_eq_mul]

/-- The manuscript's exact sum over distinct physical parent occurrences. -/
theorem cut_equation (p : Parents) (v : Nat → Nat) (L r : Nat)
    (sums : ∀ i < L, v (i+1) = v (p i false) + v (p i true))
    (positive : 0 < r) (range : r ≤ L) :
    v L = ∑ e ∈ (frontier p r L).toFinset, paths p (e.1+1) L * v (source p e) :=
  cut_equation_from p v L r (fun i _ => sums i) positive range

/-- Extract one fixed pair of labels from each physical gate in the exact
chain predicate used on LeftToSolve. The labels work for every cut at once. -/
theorem site_cut_equations {n L : Nat} {v : Nat → Nat} (hc : Endpoint.SiteChain n L v) :
    ∃ p : Parents, (∀ i < L, v (i+1) = v (p i false) + v (p i true)) ∧
      ∀ r, 0 < r → r ≤ L →
        n = ∑ e ∈ (frontier p r L).toFinset, paths p (e.1+1) L * v (source p e) := by
  have pair (i : Nat) : ∃ j k : Fin (i+1), i < L → v (i+1) = v j + v k := by
    by_cases hi : i < L
    · obtain ⟨j, hj, k, hk, h⟩ := hc.2.2 (i+1) (by omega) (by omega)
      exact ⟨⟨j,hj⟩, ⟨k,hk⟩, fun _ => h⟩
    · exact ⟨0,0,fun h => False.elim (hi h)⟩
  choose left right hl using pair
  let p : Parents := fun i b => if b then right i else left i
  have rep (i : Nat) (hi : i < L) : v (i+1) = v (p i false) + v (p i true) := hl i hi
  refine ⟨p, rep, fun r pos hr => ?_⟩
  rw [← hc.2.1]
  exact cut_equation p v L r rep pos hr

/-- With only the two incoming crossings at gate `r+1`, every gate strictly
between an upper bound `k` for its parents and that gate can be deleted.
The resulting physical chain has exactly `r-k` fewer additions. This covers
arbitrary later parent patterns, including nonstar holes. -/
theorem remove_unread_bypass {n L : Nat} {v : Nat → Nat} (hc : Endpoint.SiteChain n L v)
    (p : Parents) (sums : ∀ i < L, v (i+1) = v (p i false) + v (p i true))
    (k r : Nat) (skip : k < r) (atGate : r < L)
    (inlet : ∀ b, (p r b).val ≤ k)
    (closed : ∀ i, r < i → i < L → ∀ b, r < (p i b).val) :
    ∃ u : Nat → Nat, Endpoint.SiteChain n (L-(r-k)) u ∧ L-(r-k) < L := by
  let old (i : Nat) := if i ≤ k then i else i+(r-k)
  use fun i => v (old i)
  have start : old 0 = 0 := by simp [old]
  have finish : old (L-(r-k)) = L := by
    simp only [old, if_neg (show ¬L-(r-k) ≤ k by omega)]
    omega
  refine ⟨⟨by simpa only [start] using hc.1, by simpa only [finish] using hc.2.1, ?_⟩, by omega⟩
  intro i hi hu
  have upper : old i ≤ L := by unfold old; split <;> omega
  have positive : 0 < old i := by unfold old; split <;> omega
  let t := old i - 1
  have ht : t+1 = old i := by dsimp [t]; omega
  have htl : t < L := by omega
  have lift (b : Bool) : ∃ j < i, old j = (p t b).val := by
    have less := (p t b).isLt
    by_cases earlier : i ≤ k
    · have oi : old i = i := if_pos earlier
      refine ⟨(p t b).val, by omega, ?_⟩
      exact if_pos (by omega)
    · have oi : old i = i+(r-k) := if_neg earlier
      by_cases eq : t = r
      · have a : (p t b).val ≤ k := eq ▸ inlet b
        exact ⟨(p t b).val, by omega, if_pos a⟩
      · have past := closed t (by omega) htl b
        refine ⟨(p t b).val-(r-k), by omega, ?_⟩
        simp only [old, if_neg (show ¬ (p t b).val-(r-k) ≤ k by omega)]
        omega
  obtain ⟨j,hj,ej⟩ := lift false
  obtain ⟨l,hl,el⟩ := lift true
  refine ⟨j,hj,l,hl,?_⟩
  change v (old i) = v (old j) + v (old l)
  rw [ej,el,← ht,sums t htl]

end KS.Crossings
