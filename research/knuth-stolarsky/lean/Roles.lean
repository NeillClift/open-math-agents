import Std

/-!
# The finite marked-role theorem

The input table records the surviving scalar traces. Each entry in a trace is
the pair (post-absorption weight, number of fresh anchors). This file proves
the marked-role classification conditional on membership in that table.
The analytic reduction to the table is a separate mathematical obligation.
-/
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

/-- Children are named by increasing light-position index. A missing second
index means that only one of the two children is light. -/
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

/-- This predicate uses the actual indices, irrespective of how they are enumerated. -/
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
    List.mem_range, and_assoc]
  constructor
  · rintro ⟨⟨_, h₁, _, h₂, _, h₃, rfl, rfl, rfl⟩, h⟩
    exact ⟨h₁,h₂,h₃,h⟩
  · rintro ⟨h₁,h₂,h₃,h⟩
    exact ⟨⟨r,h₁,c,h₂,_,h₃,rfl,rfl,rfl⟩,h⟩

def overlap (p q : Role) : Bool :=
  p.slots.any fun i => q.slots.contains i

/-- The propagation condition written with natural numbers only; clearing
the factor 2^C permits C > r. -/
def seed (t : Trace) : Bool :=
  let e := t.binade + (t.light.map fun x => x.1 + x.2).sum
  decide (6 ≤ e ∧ e * 2^t.binade ≤ 2^(t.light.length + 1 + t.residual))

/-- Twelve placements have a heavy second child and a light-prefix seed. -/
def heavyChild (t : Trace) (p : Role) : Bool := seed t && p.second.isNone

/-- At a full endpoint there is exactly one other positive, with weight 3
and two fresh anchors. If more positions exist, the seed is proper. -/
def oneRemaining (t : Trace) (p : Role) : Bool :=
  let rest := (List.range t.light.length).filter fun i => !p.slots.contains i
  seed t && p.second.isSome && t.residual == 0 && t.binade == 1 &&
    rest.map (entry t) == [(3,2)]

/-- The empty choice and the first two singletons already reach K=2. -/
def twoSingletons (t : Trace) (p : Role) : Bool :=
  t.residual == 0 && t.binade == 1 && t.light.take 2 == [(1,0),(1,0)] &&
    decide (2 ≤ p.root)

/-- The first position is a weight-one, no-fresh-anchor child of a later
root, with residual zero count two and K=4. -/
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

/-- No upper limit is assumed on the length of the proposed list of active
roots. In a real graph different roots own disjoint positive positions. -/
theorem at_most_one_active {t : Trace} (ht : t ∈ traces) (active : List Role)
    (ha : ∀ p ∈ active, Admissible t p)
    (hd : active.Pairwise (fun p q => overlap p q = false)) : active.length ≤ 1 := by
  cases active with
  | nil => decide
  | cons p tail =>
    cases tail with
    | nil => simp
    | cons q tail =>
      have hdis := (List.pairwise_cons.mp hd).1 q (by simp)
      have hboth := any_two_overlap ht (ha p (by simp)) (ha q (by simp))
      rw [hboth] at hdis
      contradiction

def countPlacements (test : Trace → Role → Bool) : Nat :=
  (traces.map fun t => ((roles t).filter (test t)).length).sum

theorem placement_counts :
    (traces.length, (traces.filter (fun t => !(roles t).isEmpty)).length,
      countPlacements (fun _ _ => true), countPlacements heavyChild,
      countPlacements oneRemaining, countPlacements twoSingletons, countPlacements firstOnEdge) =
    (27, 8, 20, 12, 4, 3, 1) := by decide

/-- Clearing denominators in 33/32 + (j/d)/2^q < 2. Here j/d is the mass
with precisely the root missing. Its strict bound comes from essentiality. -/
theorem full_endpoint_mass {q j d : Nat} (hq : 2 ≤ q) (hj : j < 2*d) :
    33 * (2^q*d) + 32*j < 64 * (2^q*d) := by
  have hpow : 2^2 ≤ 2^q := Nat.pow_le_pow_right (by decide) hq
  have hscale : 4*d ≤ 2^q*d := Nat.mul_le_mul_right _ hpow
  omega

/-- An edge has three independent sets and still has at least two after
deleting at most one vertex. Adding a half-activity child reaches 4. -/
theorem first_on_edge_mass {after : Nat} (ha : 2 ≤ after) :
    2*4 ≤ 2*3 + after := by omega

end KS.Marked
