import Std

/-!
# The path expansion of a star addition chain

Gate i produces a(i+1) = a(i) + a(p(i)), with p(i) ≤ i. A doubling
has p(i) = i. A nondoubling minor edge skips the gates p(i), ..., i.
A family lists its selected minor edges in decreasing order of gate index.
The numerator in the theorem is 2^D times the weighted independence sum,
where D is the total number of doublings. No rational roundoff is involved.
-/

namespace KS.StarPaths

abbrev Parents := (i : Nat) → Fin (i + 1)

/-- The chronological sequence of a particular construction only needs to obey
the parent equations through the index under consideration. -/
def Realizes (p : Parents) (a : Nat → Nat) (n : Nat) : Prop :=
  a 0 = 1 ∧ ∀ i, i < n → a (i + 1) = a i + a (p i).val

def doubles (p : Parents) : Nat → Nat
  | 0 => 0
  | i + 1 => doubles p i + (if (p i).val = i then 1 else 0)

theorem doubles_mono (p : Parents) {i j : Nat} (h : i ≤ j) :
    doubles p i ≤ doubles p j := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    by_cases he : i = j + 1
    · subst i
      exact Nat.le_refl _
    · have hij : i ≤ j := by omega
      exact Nat.le_trans (ih hij) (Nat.le_add_right _ _)

/-- The two intervals indexed by minor gates i and j, with j earlier than i,
are disjoint precisely when j < p(i). -/
def Compatible (p : Parents) (n : Nat) : List Nat → Prop
  | [] => True
  | i :: rest => i < n ∧ (p i).val < i ∧ Compatible p (p i).val rest

/-- A nonrecursive description as ordered pairwise disjoint minor intervals. -/
theorem compatible_iff (p : Parents) (n : Nat) (s : List Nat) :
    Compatible p n s ↔
      (∀ i ∈ s, i < n ∧ (p i).val < i) ∧
        s.Pairwise (fun later earlier => earlier < (p later).val) := by
  induction s generalizing n with
  | nil => simp [Compatible]
  | cons i rest ih =>
    rw [List.pairwise_cons]
    constructor
    · rintro ⟨hi, hp, ht⟩
      obtain ⟨hmem, hpair⟩ := (ih (p i).val).mp ht
      refine ⟨?_, ?_, hpair⟩
      · intro j hj
        rcases List.mem_cons.mp hj with he | hr
        · subst j
          exact ⟨hi, hp⟩
        · obtain ⟨hj', hm⟩ := hmem j hr
          exact ⟨by omega, hm⟩
      · exact fun j hj => (hmem j hj).1
    · rintro ⟨hm, hhead, hpair⟩
      have hi := hm i (by simp)
      refine ⟨hi.1, hi.2, (ih (p i).val).mpr ⟨?_, hpair⟩⟩
      exact fun j hj => ⟨hhead j hj, (hm j (by simp [hj])).2⟩

/-- Enumerate sorted compatible families by whether they use the last gate. -/
def families (p : Parents) (n : Nat) : List (List Nat) :=
  match n with
  | 0 => [[]]
  | i + 1 =>
    if (p i).val = i then families p i
    else families p i ++ (families p (p i).val).map (List.cons i)
termination_by n
decreasing_by all_goals first | exact (p _).isLt | omega

theorem mem_families (p : Parents) (n : Nat) (s : List Nat) :
    s ∈ families p n ↔ Compatible p n s := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    cases n with
    | zero =>
      cases s <;> simp [families, Compatible]
    | succ i =>
      have hip : (p i).val < i + 1 := (p i).isLt
      rw [families]
      split
      next he =>
        rw [ih i (by omega)]
        cases s with
        | nil => rfl
        | cons j rest =>
          simp only [Compatible]
          constructor
          · rintro ⟨hj, hm, hr⟩
            exact ⟨by omega, hm, hr⟩
          · rintro ⟨hj, hm, hr⟩
            have hne : j ≠ i := by
              intro h
              subst j
              omega
            exact ⟨by omega, hm, hr⟩
      next he =>
        rw [List.mem_append, ih i (by omega)]
        cases s with
        | nil => simp [Compatible]
        | cons j rest =>
          simp only [List.mem_map, List.cons.injEq, Compatible]
          constructor
          · rintro (⟨hj, hm, hr⟩ | ⟨t, ht, hij, htr⟩)
            · exact ⟨by omega, hm, hr⟩
            · subst j
              subst t
              exact ⟨by omega, by omega, (ih (p i).val hip rest).mp ht⟩
          · rintro ⟨hj, hm, hr⟩
            by_cases eq : j = i
            · subst j
              exact Or.inr ⟨rest, (ih (p i).val hip rest).mpr hr, rfl, rfl⟩
            · exact Or.inl ⟨by omega, hm, hr⟩

/-- Each skip family has just one representation in the enumeration. -/
theorem families_nodup (p : Parents) (n : Nat) : (families p n).Nodup := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [families]
    | succ i =>
      rw [families]
      split
      · exact ih i (by omega)
      · rw [List.nodup_append]
        refine ⟨ih i (by omega), ?_, ?_⟩
        · exact (ih (p i).val (p i).isLt).map (List.cons i)
            (fun _ _ distinct same => distinct (List.cons.inj same).2)
        · intro s hs u hmap hsu
          subst u
          obtain ⟨t, _, rfl⟩ := List.mem_map.mp hmap
          have hh := (mem_families p i (i :: t)).mp hs
          exact (Nat.lt_irrefl i) hh.1

/-- Number of doublings skipped by taking all the listed minor edges. -/
def loss (p : Parents) : List Nat → Nat
  | [] => 0
  | i :: s => (doubles p (i + 1) - doubles p (p i).val) + loss p s

theorem loss_le (p : Parents) {n : Nat} {s : List Nat} (h : Compatible p n s) :
    loss p s ≤ doubles p n := by
  induction s generalizing n with
  | nil => simp [loss]
  | cons i rest ih =>
    obtain ⟨hi, hp, hrest⟩ := h
    have ha := doubles_mono p (i := (p i).val) (j := i+1) (by omega)
    have hb := doubles_mono p (i := i+1) (j := n) (by omega)
    have hc := ih hrest
    simp only [loss]
    omega

def mass (p : Parents) (n : Nat) (s : List Nat) : Nat :=
  2 ^ (doubles p n - loss p s)

def sumOver {α : Type} (w : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => w x + sumOver w xs

private theorem sumOver_congr {α : Type} (v w : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, v x = w x) : sumOver v xs = sumOver w xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumOver]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

private theorem sumOver_twice {α : Type} (w : α → Nat) (s : List α) :
    sumOver (fun x => w x + w x) s = sumOver w s + sumOver w s := by
  induction s with
  | nil => rfl
  | cons x xs ih => simp only [sumOver, ih]; omega

private theorem sumOver_append {α : Type} (w : α → Nat) (s t : List α) :
    sumOver w (s ++ t) = sumOver w s + sumOver w t := by
  induction s with
  | nil => simp [sumOver]
  | cons x xs ih => simp [sumOver, ih, Nat.add_assoc]

private theorem sumOver_map {α β : Type} (w : β → Nat) (f : α → β) (s : List α) :
    sumOver w (s.map f) = sumOver (fun x => w (f x)) s := by
  induction s with
  | nil => rfl
  | cons x xs ih => simp [sumOver, ih]

/-- Integer numerator of the weighted independence polynomial at scale 2^D. -/
def numerator (p : Parents) (n : Nat) : Nat := sumOver (mass p n) (families p n)

theorem numerator_step (p : Parents) (i : Nat) :
    numerator p (i+1) = numerator p i + numerator p (p i).val := by
  unfold numerator
  rw [families]
  split
  next he =>
    rw [he]
    have hg : ∀ s ∈ families p i, mass p (i+1) s = mass p i s + mass p i s := by
      intro s hs
      have hl := loss_le p ((mem_families p i s).mp hs)
      have hD := show doubles p (i+1) = doubles p i + 1 by simp [doubles, he]
      have hexp : doubles p (i+1) - loss p s = (doubles p i - loss p s) + 1 := by omega
      simp [mass, hexp, Nat.pow_succ, Nat.mul_two]
    exact (sumOver_congr _ _ _ hg).trans (sumOver_twice _ _)
  next he =>
    have hD := show doubles p (i+1) = doubles p i by simp [doubles, he]
    rw [sumOver_append, sumOver_map]
    congr 1
    · exact sumOver_congr _ _ _ (fun s _ => by simp [mass, hD])
    · apply sumOver_congr
      intro t ht
      have hle := doubles_mono p (i := (p i).val) (j := i+1) (by have h := (p i).isLt; omega)
      have hl := loss_le p ((mem_families p (p i).val t).mp ht)
      have hexp : doubles p (i+1) - loss p (i :: t) = doubles p (p i).val - loss p t := by
        simp only [loss]
        omega
      simp only [mass, hexp]

/-- For every length and every choice of parents of a star chain, the physical
endpoint is the sum of the masses of all pairwise disjoint families. -/
theorem endpoint_eq_numerator (p : Parents) (a : Nat → Nat) (n : Nat)
    (h : Realizes p a n) : a n = numerator p n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simpa [numerator, families, mass, doubles, loss, sumOver] using h.1
    | succ i =>
      have restrict (j : Nat) (hj : j < i + 1) : Realizes p a j :=
        ⟨h.1, fun k hk => h.2 k (by omega)⟩
      rw [h.2 i (by omega), numerator_step, ih i (by omega) (restrict i (by omega)),
          ih (p i).val (p i).isLt (restrict _ (p i).isLt)]

/-- An existentially given minor parent at each of the finitely many steps
can always be labelled. Parent choices beyond the endpoint are immaterial. -/
theorem exists_labelled_expansion (a : Nat → Nat) (n : Nat) (start : a 0 = 1)
    (steps : ∀ i, i < n → ∃ j, j ≤ i ∧ a (i+1) = a i + a j) :
    ∃ p : Parents, Realizes p a n ∧ a n = numerator p n := by
  classical
  let p : Parents := fun i =>
    if h : i < n then ⟨(steps i h).choose, by have h' := (steps i h).choose_spec.1; omega⟩
    else ⟨i, by omega⟩
  have realizes : Realizes p a n := by
    refine ⟨start, ?_⟩
    intro i hi
    simpa [p, hi] using (steps i hi).choose_spec.2
  exact ⟨p, realizes, endpoint_eq_numerator p a n realizes⟩

end KS.StarPaths
