import PortGeometry

/-!
# Simultaneous absorption of zero anchors contained in a positive interval

For each independent choice of positive intervals the total raw weight plus
the number of touched anchors is unchanged. Two endpoints also bound the number
of remaining incidences with pairwise disjoint anchors. The weights are natural
numbers, and all sums below are exact.
-/

namespace KS.Absorption

open KS.PortGeometry (Interval meet)

def contains (p z : Interval) : Prop := p.lo ≤ z.lo ∧ z.hi ≤ p.hi
def stays (p z : Interval) : Prop := meet p z ∧ ¬contains p z
def inside (x : Int) (p : Interval) : Prop := p.lo ≤ x ∧ x ≤ p.hi

private theorem contained_meets {p z : Interval} (h : contains p z) : meet p z := by
  have hw := z.ordered
  unfold contains at h; unfold meet; omega

private theorem common {p q z : Interval} (h : contains p z) (hq : meet q z) : meet p q := by
  unfold contains at h; unfold meet at hq ⊢; omega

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
  induction s with
  | nil => rfl
  | cons i t ih => simp only [sumL]; rw [h i (by simp), ih (fun j hj => h j (by simp [hj]))]

private theorem sumL_add (s : List V) (f g : V → Nat) :
    sumL (fun x => f x + g x) s = sumL f s + sumL g s := by
  induction s with
  | nil => rfl
  | cons i t ih => simp only [sumL, ih]; omega

private theorem sumL_zero (s : List V) : sumL (fun _ => 0) s = 0 := by
  induction s <;> simp [sumL, *]

private theorem sumL_swap (s : List V) (z : List A) (f : V → A → Nat) :
    sumL (fun i => sumL (f i) z) s = sumL (fun a => sumL (fun i => f i a) s) z := by
  induction s with
  | nil => simpa only [sumL] using (sumL_zero z).symm
  | cons i t ih => simp only [sumL, sumL_add, ih]

private theorem exists_cons (f : V → Prop) (i : V) (t : List V) :
    (∃ j ∈ i::t, f j) ↔ f i ∨ ∃ j ∈ t, f j := by
  constructor
  · rintro ⟨j, hj, hf⟩
    rcases List.mem_cons.mp hj with he | ht
    · subst j; exact .inl hf
    · exact .inr ⟨j, ht, hf⟩
  · rintro (hi | ⟨j, hj, hf⟩)
    · exact ⟨i, by simp, hi⟩
    · exact ⟨j, by simp [hj], hf⟩

/-- Two disjoint selected positive intervals cannot both touch an anchor when
one of them contains it. Thus precisely one charge is transferred, even when
all contained incidences are absorbed at once. -/
theorem one_anchor (p : V → Interval) (z : Interval) (s : List V)
    (disjoint : s.Pairwise (fun i j => ¬ meet (p i) (p j))) :
    oneIf (∃ i ∈ s, meet (p i) z) =
    tally (fun i => contains (p i) z) s + oneIf (∃ i ∈ s, stays (p i) z) := by
  induction s with
  | nil => simp [tally, sumL, oneIf]
  | cons i t ih =>
    obtain ⟨away, pair⟩ := List.pairwise_cons.mp disjoint
    have tailEq := ih pair
    change oneIf (∃ j ∈ i::t, meet (p j) z) =
      (oneIf (contains (p i) z) + tally (fun j => contains (p j) z) t) +
        oneIf (∃ j ∈ i::t, stays (p j) z)
    by_cases covers : contains (p i) z
    · have hits := contained_meets covers
      have none : ∀ j ∈ t, ¬meet (p j) z :=
        fun j hj h => away j hj (common covers h)
      have nobody : ¬ ∃ j ∈ t, stays (p j) z :=
        fun ⟨j,hj,h⟩ => none j hj h.1
      have empty := tally_none t (fun j => contains (p j) z)
        (fun j hj h => none j hj (contained_meets h))
      have first : ¬stays (p i) z := fun h => h.2 covers
      simp only [exists_cons]
      simp [oneIf, covers, hits, first, nobody, empty]
    · by_cases hits : meet (p i) z
      · have first : stays (p i) z := ⟨hits,covers⟩
        have none := tally_none t (fun j => contains (p j) z)
          (fun j hj h => away j hj ((KS.PortGeometry.meet_comm _ _).mp (common h hits)))
        simp only [exists_cons]
        simp [oneIf, covers, hits, first, none]
      · have first : ¬stays (p i) z := fun h => hits h.1
        simp only [exists_cons]
        rw [or_iff_right hits, or_iff_right first]
        have zero : oneIf (contains (p i) z) = 0 := by simp [oneIf, covers]
        simpa only [zero, Nat.zero_add] using tailEq

noncomputable def oldExponent (p : V → Interval) (w : V → Nat) (Z : List Interval) (s : List V) : Nat :=
  sumL w s + tally (fun z => ∃ i ∈ s, meet (p i) z) Z

noncomputable def raised (p : V → Interval) (w : V → Nat) (Z : List Interval) (i : V) : Nat :=
  w i + tally (fun z => contains (p i) z) Z

noncomputable def newExponent (p : V → Interval) (w : V → Nat) (Z : List Interval) (s : List V) : Nat :=
  sumL (raised p w Z) s + tally (fun z => ∃ i ∈ s, stays (p i) z) Z

theorem preserves_exponent (p : V → Interval) (w : V → Nat) (Z : List Interval) (s : List V)
    (disjoint : s.Pairwise (fun i j => ¬meet (p i) (p j))) :
    oldExponent p w Z s = newExponent p w Z s := by
  have he := sumL_congr Z _ _ (fun z _ => one_anchor p z s disjoint)
  unfold oldExponent newExponent raised tally at *
  rw [he, sumL_add, sumL_add, sumL_swap s Z]
  simp only
  omega

/-- Any subfamily of admissible positive choices has the same scaled mass.
The residual multiplicity may depend on the entire chosen set. -/
theorem preserves_mass (p : V → Interval) (w : V → Nat) (Z : List Interval)
    (choices : List (List V)) (multiplicity : List V → Nat) (denom : Nat)
    (independent : ∀ s ∈ choices, s.Pairwise (fun i j => ¬meet (p i) (p j))) :
    sumL (fun s => multiplicity s * 2^(denom - oldExponent p w Z s)) choices =
    sumL (fun s => multiplicity s * 2^(denom - newExponent p w Z s)) choices := by
  apply sumL_congr
  intro s hs
  rw [preserves_exponent p w Z s (independent s hs)]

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
