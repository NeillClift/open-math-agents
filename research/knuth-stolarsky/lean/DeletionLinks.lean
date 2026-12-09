import MarkedBranches

/-!
# Deletion and selected links with prerequisites

A selection is a predicate on labels. A finite weighted cut consists of retained
rows and a list of erased positions. The actual Boolean assignments of the erased
list are enumerated by binary masks; their weights need no independence assumptions
about the surrounding selection. The full-graph induction hypotheses are stated
separately from the kernel-checked projection and arithmetic.
-/

namespace KS.DeletionLinks

open KS.Propagation (population population_add_le population_scale)
open KS.MarkedBranches (total)

structure Rules (V : Type) where
  conflict : V → V → Prop
  symmetric : ∀ x y, conflict x y → conflict y x
  irreflexive : ∀ x, ¬ conflict x x
  requires : V → V → Prop

def Valid (g : Rules V) (s : V → Prop) : Prop :=
  (∀ i j, s i → s j → ¬ g.conflict i j) ∧
  (∀ i j, s i → g.requires i j → s j)

def insert (v : V) (s : V → Prop) : V → Prop := fun i => i = v ∨ s i

/-- Removing arbitrary neighbors of an ordinary vertex cannot break the
prerequisite of a retained selection if none of the removed neighbors is a root.
Inserting the ordinary vertex then gives a valid choice on its selected link. -/
theorem ordinary_projection (g : Rules V) (v : V) (old keep : V → Prop)
    (valid : Valid g old)
    (retained : ∀ i, keep i → old i)
    (erased : ∀ i, old i → ¬keep i → g.conflict v i)
    (clear : ∀ i, keep i → ¬ g.conflict v i)
    (optional : ∀ j, ¬ g.requires v j)
    (noRoot : ∀ i j, g.requires i j → ¬ g.conflict v j) :
    Valid g (insert v keep) := by
  constructor
  · intro i j hi hj
    rcases hi with rfl | hi <;> rcases hj with rfl | hj
    · exact g.irreflexive _
    · exact clear j hj
    · exact fun h => clear i hi (g.symmetric _ _ h)
    · exact valid.1 i j (retained i hi) (retained j hj)
  · intro i j hi need
    rcases hi with rfl | hi
    · exact False.elim (optional j need)
    · right
      have hj := valid.2 i j (retained i hi) need
      exact Classical.byContradiction (fun h => noRoot i j need (erased j hj h))

/-- A selected child requires only its own root. In the selected link both are
put back; an erased ordinary neighbor cannot have been somebody's required root. -/
theorem child_projection (g : Rules V) (c r : V) (old keep : V → Prop)
    (valid : Valid g old)
    (retained : ∀ i, keep i → old i)
    (erased : ∀ i, old i → ¬keep i → i = r ∨ g.conflict c i)
    (clear : ∀ i, keep i → ¬ g.conflict c i)
    (rootFree : ∀ j, ¬ g.conflict r j)
    (rootOptional : ∀ j, ¬ g.requires r j)
    (childNeeds : ∀ j, g.requires c j → j = r)
    (noRoot : ∀ i j, g.requires i j → ¬ g.conflict c j) :
    Valid g (insert c (insert r keep)) := by
  constructor
  · intro i j hi hj
    rcases hi with rfl | rfl | hi <;> rcases hj with rfl | rfl | hj
    · exact g.irreflexive _
    · exact fun h => rootFree i (g.symmetric _ _ h)
    · exact clear j hj
    · exact rootFree j
    · exact g.irreflexive _
    · exact rootFree j
    · exact fun h => clear i hi (g.symmetric _ _ h)
    · exact fun h => rootFree i (g.symmetric _ _ h)
    · exact valid.1 i j (retained i hi) (retained j hj)
  · intro i j hi need
    rcases hi with rfl | rfl | hi
    · exact Or.inr (Or.inl (childNeeds _ need))
    · exact False.elim (rootOptional _ need)
    · right
      by_cases h : keep j
      · exact Or.inr h
      · rcases erased j (valid.2 i j (retained i hi) need) h with hj | hc
        · exact Or.inl hj
        · exact False.elim (noRoot i j need hc)

def erased (e : List (V × Nat)) (v : V) : Prop := ∃ w, (v,w) ∈ e

def flagged (m : Nat) : List (V × Nat) → V → Prop
  | [], _ => False
  | (v,_) :: rest, i => (m % 2 = 1 ∧ i = v) ∨ flagged (m/2) rest i

theorem flagged_erased {i : V} (e : List (V × Nat)) (m : Nat) :
    flagged m e i → erased e i := by
  induction e generalizing m with
  | nil => simp [flagged]
  | cons z e ih =>
    obtain ⟨v,w⟩ := z
    rintro (⟨_,rfl⟩ | h)
    · exact ⟨w, by simp⟩
    · obtain ⟨u,hu⟩ := ih (m/2) h
      exact ⟨u, by simp [hu]⟩

def overlay (e : List (V × Nat)) (keep : V → Prop) (m : Nat) (i : V) : Prop :=
  keep i ∨ flagged m e i

def selectedWeight (m : Nat) : List (V × Nat) → Nat
  | [] => 0
  | (_,w) :: rest => (if m % 2 = 1 then w else 0) + selectedWeight (m/2) rest

def exponent (e : List (V × Nat)) : Nat := (e.map Prod.snd).sum

def sumN : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sumN n f + f n

private theorem sumN_bound (n B : Nat) (f : Nat → Nat) (h : ∀ i, i<n → f i ≤ B) :
    sumN n f ≤ n * B := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    rw [sumN, Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

noncomputable def indicator (p : Prop) : Nat := @ite Nat p (Classical.propDecidable p) 1 0

/-- Cleared numerator summing all assignments of the erased bits on one row. -/
noncomputable def deletionRow (e : List (V × Nat)) (keep : V → Prop)
    (accept : (V → Prop) → Prop) :=
  sumN (2^e.length) (fun m => indicator (accept (overlay e keep m)) *
    2 ^ (exponent e - selectedWeight m e))

theorem deletionRow_bound (e : List (V × Nat)) (keep : V → Prop) (accept : (V → Prop) → Prop)
    (L : Prop) (proj : ∀ m, accept (overlay e keep m) → L) :
    deletionRow e keep accept ≤ 2^e.length * (indicator L * 2^exponent e) := by
  apply sumN_bound
  intro m _
  by_cases h : accept (overlay e keep m)
  · have hl := proj m h
    simp only [indicator, if_pos h, if_pos hl, Nat.one_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  · simp [indicator, h]

/-- Correlated rows (for instance rows in which the same ordinary vertex blocks
children of several roots) are handled before summing. -/
theorem sum_rows_bound (xs : List α) (w d j : α → Nat) (k : Nat)
    (h : ∀ x, d x ≤ k*j x) : total xs w d ≤ k * total xs w j := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have single : w x * d x ≤ k*(w x*j x) := calc
      _ ≤ w x*(k*j x) := Nat.mul_le_mul_left _ (h x)
      _ = _ := by ac_rfl
    simp only [total, List.map_cons, List.sum_cons, Nat.mul_add] at *
    omega

theorem ordinary_link_bound (g : Rules V) (v : V) (xs : List α) (w : α → Nat)
    (keep : α → V → Prop) (e : List (V × Nat))
    (neighbors : ∀ i, erased e i → g.conflict v i)
    (clear : ∀ x i, keep x i → ¬ g.conflict v i)
    (optional : ∀ j, ¬ g.requires v j)
    (noRoot : ∀ i j, g.requires i j → ¬ g.conflict v j) :
    total xs w (fun x => deletionRow e (keep x) (Valid g)) ≤
    2^e.length * total xs w (fun x => indicator (Valid g (insert v (keep x))) * 2^exponent e) := by
  apply sum_rows_bound
  intro x
  apply deletionRow_bound
  intro m old
  apply ordinary_projection g v (overlay e (keep x) m) (keep x) old
    (fun i hi => Or.inl hi) _ (clear x) optional noRoot
  intro i hi notKeep
  exact neighbors i (flagged_erased e m (hi.resolve_left notKeep))

theorem child_link_bound (g : Rules V) (c r : V) (xs : List α) (w : α → Nat)
    (keep : α → V → Prop) (e : List (V × Nat))
    (neighbors : ∀ i, erased e i → i = r ∨ g.conflict c i)
    (clear : ∀ x i, keep x i → ¬ g.conflict c i)
    (rootFree : ∀ j, ¬ g.conflict r j)
    (rootOptional : ∀ j, ¬ g.requires r j)
    (childNeeds : ∀ j, g.requires c j → j = r)
    (noRoot : ∀ i j, g.requires i j → ¬ g.conflict c j) :
    total xs w (fun x => deletionRow e (keep x) (Valid g)) ≤
    2^e.length * total xs w (fun x => indicator (Valid g (insert c (insert r (keep x)))) * 2^exponent e) := by
  apply sum_rows_bound
  intro x
  apply deletionRow_bound
  intro m old
  apply child_projection g c r (overlay e (keep x) m) (keep x) old
    (fun i hi => Or.inl hi) _ (clear x) rootFree rootOptional childNeeds noRoot
  intro i hi notKeep
  exact neighbors i (flagged_erased e m (hi.resolve_left notKeep))

private theorem forced_link_level {scale J d k : Nat} (h0 : scale ≤ J)
    (h : scale*2^k ≤ 2^d * J) : scale*2^(k-d) ≤ J := by
  by_cases hd : d ≤ k
  · have he : d + (k-d) = k := by omega
    have shift : scale*2^k = 2^d * (scale*2^(k-d)) := calc
      _ = scale*(2^d * 2^(k-d)) := by rw [←Nat.pow_add, he]
      _ = _ := by ac_rfl
    rw [shift] at h
    exact Nat.le_of_mul_le_mul_left h (Nat.two_pow_pos _)
  · have he : k-d=0 := by omega
    simpa [he] using h0

/-- The deletion has s positions, and the unshifted selected link has s-d.
Ordinary deletion uses d = degree(v); child deletion uses d = 1+δ, erasing
its root and its possible ordinary neighbor. D and J have a common dyadic
scale. At a common endpoint scale their contributions are arbitrary binary
shifts. The smaller represented graphs supply the two induction hypotheses. -/
theorem deletion_link_clip (scale k s d D J a b : Nat)
    (positive : 0 < scale) (_size : d ≤ s)
    (deletionUpper : D ≤ scale*2^s) (linkLower : scale ≤ J)
    (projection : D ≤ 2^d * J)
    (smallerD : ∀ j, scale*2^j ≤ D → population D ≤ 2^(s-j))
    (smallerJ : ∀ j, scale*2^j ≤ J → population J ≤ 2^(s-d-j))
    (violates : 2^(s+1-k) < population (2^a*D + 2^b*J)) :
    D < scale*2^k := by
  apply Nat.lt_of_not_ge
  intro h
  have hk : k ≤ s := by
    have hp := Nat.le_of_mul_le_mul_left (Nat.le_trans h deletionUpper) positive
    apply Nat.le_of_not_gt
    exact fun hgt => (Nat.not_lt_of_ge hp) (Nat.pow_lt_pow_right (by decide : 1 < 2) hgt)
  have hd := smallerD k h
  have hj := smallerJ (k-d) (forced_link_level linkLower (Nat.le_trans h projection))
  have bounds : 2^(s-d-(k-d)) ≤ 2^(s-k) := Nat.pow_le_pow_right (by decide) (by omega)
  have together := population_add_le (2^a*D) (2^b*J)
  rw [population_scale, population_scale] at together
  have he : s+1-k = s-k+1 := by omega
  rw [he, Nat.pow_succ, Nat.mul_two] at violates
  omega

/-- Coverage still has to be established when applying these results: the
retained rows and erased labels must enumerate the graph's genuine deletion
and link choices at their claimed scales. In particular the selected link
must have an interval/marked representation of the specified smaller size. -/
theorem deletionRow_projection_budget (xs : List α) (w : α → Nat) (e : List (V × Nat))
    (keep : α → V → Prop) (accept : (V → Prop) → Prop) (link : α → Prop)
    (project : ∀ x m, accept (overlay e (keep x) m) → link x)
    (scale k s a b : Nat) (positive : 0 < scale) (size : e.length ≤ s)
    (D J : Nat)
    (deletionID : D = total xs w (fun x => deletionRow e (keep x) accept))
    (linkID : J = total xs w (fun x => indicator (link x) * 2^exponent e))
    (deletionUpper : D ≤ scale*2^s) (linkLower : scale ≤ J)
    (smallerD : ∀ j, scale*2^j ≤ D → population D ≤ 2^(s-j))
    (smallerJ : ∀ j, scale*2^j ≤ J → population J ≤ 2^(s-e.length-j))
    (violates : 2^(s+1-k) < population (2^a*D + 2^b*J)) :
    D < scale*2^k := by
  apply deletion_link_clip scale k s e.length D J a b positive size deletionUpper linkLower
    _ smallerD smallerJ violates
  rw [deletionID, linkID]
  apply sum_rows_bound
  exact fun x => deletionRow_bound e (keep x) accept (link x) (project x)

/-- Only an *available* root constrains an available child in a relaxed prefix. -/
def RelaxedValid (g : Rules V) (available choice : V → Prop) : Prop :=
  (∀ i, choice i → available i) ∧
  (∀ i j, choice i → choice j → ¬g.conflict i j) ∧
  (∀ i j, choice i → g.requires i j → available j → choice j)

theorem restrict_projects (g : Rules V) (A B S : V → Prop) (within : ∀ i, A i → B i)
    (valid : RelaxedValid g B S) :
    RelaxedValid g A (fun i => S i ∧ A i) := by
  refine ⟨fun _ h => h.2, fun i j hi hj => valid.2.1 i j hi.1 hj.1, ?_⟩
  intro i j hi hNeed hj
  exact ⟨valid.2.2 i j hi.1 hNeed (within j hj), hj⟩

/-- Enlarging a prefix while keeping the same availability for required roots
preserves each allowed choice. Enlarging across the introduction of a root
has *no* such monotonicity hypothesis. -/
theorem enlarge_same_roots (g : Rules V) (A B S : V → Prop) (within : ∀ i, A i → B i)
    (same : ∀ i j, g.requires i j → B j → A j) (valid : RelaxedValid g A S) :
    RelaxedValid g B S := by
  refine ⟨fun i hi => within i (valid.1 i hi), valid.2.1, ?_⟩
  intro i j hi hNeed hj
  exact valid.2.2 i j hi hNeed (same i j hNeed hj)

noncomputable def prefixMass (g : Rules V) (A : V → Prop) (xs : List α)
    (w : α → Nat) (choice : α → V → Prop) : Nat :=
  total xs w (fun x => indicator (RelaxedValid g A (choice x)))

theorem prefix_mono_same_roots (g : Rules V) (A B : V → Prop) (within : ∀ i, A i → B i)
    (same : ∀ i j, g.requires i j → B j → A j) (xs : List α)
    (w : α → Nat) (choice : α → V → Prop) :
    prefixMass g A xs w choice ≤ prefixMass g B xs w choice := by
  induction xs with
  | nil => simp [prefixMass, total]
  | cons x xs ih =>
    have h : indicator (RelaxedValid g A (choice x)) ≤ indicator (RelaxedValid g B (choice x)) := by
      by_cases v : RelaxedValid g A (choice x)
      · simp [indicator, v, enlarge_same_roots g A B (choice x) within same v]
      · simp [indicator, v]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ h) ih

/-- The two kinds of maximal restrictions suffice: make all nonroot positions
available if any roots are missing, or delete just one nonroot position when
all roots are present. The row universe/weights are fixed across restrictions. -/
theorem all_proper_prefixes_below (g : Rules V) (root : V → Prop)
    (parentIsRoot : ∀ i j, g.requires i j → root j)
    (xs : List α) (w : α → Nat) (choice : α → V → Prop) (K : Nat)
    (missingBound : ∀ A : V → Prop, (∃ j, root j ∧ ¬A j) →
      prefixMass g (fun i => ¬root i ∨ A i) xs w choice < K)
    (deletionBound : ∀ j, ¬root j →
      prefixMass g (fun i => i ≠ j) xs w choice < K)
    (A : V → Prop) (proper : ∃ j, ¬A j) :
    prefixMass g A xs w choice < K := by
  by_cases missing : ∃ j, root j ∧ ¬A j
  · apply Nat.lt_of_le_of_lt _ (missingBound A missing)
    apply prefix_mono_same_roots
    · exact fun _ h => Or.inr h
    · intro i j req hj
      exact hj.resolve_left (fun nonroot => nonroot (parentIsRoot i j req))
  · obtain ⟨j, hj⟩ := proper
    have available (u : V) (ru : root u) : A u :=
      Classical.byContradiction (fun absent => missing ⟨u, ru, absent⟩)
    have nonroot : ¬root j := fun rj => hj (available j rj)
    apply Nat.lt_of_le_of_lt _ (deletionBound j nonroot)
    apply prefix_mono_same_roots
    · intro i hi eq
      subst i
      exact hj hi
    · exact fun i u req _ => available u (parentIsRoot i u req)

end KS.DeletionLinks
