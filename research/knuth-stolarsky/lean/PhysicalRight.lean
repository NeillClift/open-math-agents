import PhysicalCrossingBounds

/-! Two projected path counts at the last use of a bypass. A return adds
at most the largest pre-cut full coefficient to an already positive
projection. After a first doubling it costs at most half as much. -/
namespace KS.PhysicalRight
open KS.Crossings KS.PhysicalCrossingBounds

def returns (p : Parents) (s j : Nat) : Bool :=
  decide (s≤j ∧ ((p j false).val<s ∨ (p j true).val<s))

private theorem tally_le (f : Nat→Bool) : Monotone (tally f) :=
  monotone_nat_of_le_succ (fun _ => Nat.le_add_right _ _)

theorem self_paths (p : Parents) (s : Nat) : paths p s s = 1 := by
  cases s <;> simp [paths]

/-- A simultaneous bound for the ordinary and the doubled-marker comparison.
The old parents have full coefficient at most B. Every return retains a
positive parent carrying at least k marked paths. -/
theorem return_ratio (p : Parents) {r s L B k : Nat} (rs : r≤s) (sL : s≤L)
    (base : paths p r s≤B) (older : ∀ l<s, paths p r l≤B)
    (inlet : ∀ j, s≤j → j<L → s≤(p j false).val ∨ s≤(p j true).val)
    (denom : ∀ j, s≤j → j<L → returns p s j=true → k≤paths p s (j+1)) :
    k*paths p r L ≤ (k+tally (returns p s) L)*B*paths p s L := by
  let a := tally (returns p s)
  have mono : Monotone a := tally_le _
  have all (j : Nat) : s≤j → j≤L → k*paths p r j ≤ (k+a j)*B*paths p s j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro sj jl
      by_cases eq : j=s
      · subst j
        rw [self_paths,Nat.mul_one]
        exact Nat.mul_le_mul (Nat.le_add_right _ _) base
      cases j with
      | zero => omega
      | succ i =>
        let x := (p i false).val
        let y := (p i true).val
        have xi : x<i+1 := (p i false).isLt
        have yi : y<i+1 := (p i true).isLt
        have full : paths p r (i+1)=paths p r x + paths p r y := by rw [paths,if_neg (by omega)]
        have marker : paths p s (i+1)=paths p s x + paths p s y := by rw [paths,if_neg (by omega)]
        have old (l : Nat) (low : s≤l) (li : l<i+1) :
            k*paths p r l ≤ (k+a i)*B*paths p s l := by
          exact (ih l li low (by omega)).trans
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.add_le_add_left (mono (by omega : l≤i)) _)))
        have both := inlet i (by omega) (by omega)
        change s≤x ∨ s≤y at both
        by_cases ret : returns p s i=true
        · have bump : a (i+1)=a i+1 := by simp [a,tally,ret]
          have weight := denom i (by omega) (by omega) ret
          have hh : x<s ∨ y<s := ((of_decide_eq_true ret).2)
          have one (l t : Nat) (lt : l<s) (st : s≤t) (ti : t<i+1)
              (fu : paths p r (i+1)=paths p r l+paths p r t)
              (ma : paths p s (i+1)=paths p s l+paths p s t) :
              k*paths p r (i+1)≤(k+a (i+1))*B*paths p s (i+1) := by
            rw [paths_before _ _ _ lt,Nat.zero_add] at ma
            rw [ma] at weight
            have h₁ : k*paths p r l ≤ B*paths p s t := by
              rw [Nat.mul_comm B]; exact Nat.mul_le_mul weight (older l lt)
            have h₂ := old t st ti
            rw [fu,ma,bump,Nat.mul_add]
            calc
              _ ≤ B*paths p s t + (k+a i)*B*paths p s t := Nat.add_le_add h₁ h₂
              _ = _ := by ring
          rcases hh with hx|hy
          · exact one x y hx (by omega) yi full marker
          · exact one y x hy (by omega) xi (full.trans (Nat.add_comm _ _)) (marker.trans (Nat.add_comm _ _))
        · have low : s≤x ∧ s≤y := by
            simp only [returns,decide_eq_true_eq] at ret; change ¬(_ ∧ (x<s ∨ y<s)) at ret; omega
          have same : a (i+1)=a i := by simp [a,tally,ret]
          rw [full,marker,same,Nat.mul_add,Nat.mul_add]
          exact Nat.add_le_add (old x low.1 xi) (old y low.2 yi)
  exact all L sL le_rfl

theorem return_denominators (p : Parents) {s L : Nat}
    (inlet : ∀ j, s≤j → j<L → s≤(p j false).val ∨ s≤(p j true).val)
    (chron : ∀ j, s≤j → j<L → returns p s j=true →
      (p j false).val=j ∨ (p j true).val=j) :
    ∀ j, s≤j → j≤L → 1≤paths p s j ∧
       (returns p s s≠true → s<j → 2≤paths p s j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro sj jl
    by_cases eq : j=s
    · subst j; simp [self_paths]
    cases j with
    | zero => omega
    | succ i =>
      have si : s≤i := by omega
      have recur : paths p s (i+1)=paths p s (p i false)+paths p s (p i true) := by
        rw [paths,if_neg (by omega)]
      have get (b : Bool) (h : s≤(p i b).val) :=
        ih (p i b).val (p i b).isLt h (Nat.le_trans (p i b).isLt.le jl)
      have one : 1≤paths p s (i+1) := by
        rcases inlet i si (by omega) with a|b
        · have := (get false a).1; omega
        · have := (get true b).1; omega
      refine ⟨one,?_⟩
      intro start _
      by_cases leak : returns p s i=true
      · have advance : s<i := lt_of_le_of_ne si (fun e => start (e.symm ▸ leak))
        have prior := (ih i (by omega) si (by omega)).2 start advance
        rcases chron i si (by omega) leak with a|b
        · rw [a] at recur; omega
        · rw [b] at recur; omega
      · have l : s≤(p i false).val ∧ s≤(p i true).val := by
          simp only [returns,decide_eq_true_eq] at leak; omega
        have := (get false l.1).1; have := (get true l.2).1; omega

private theorem power_gap (a : Nat) (large : 2≤a) : 4*(1+a)≤3*2^a := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases first : a=1
    · subst a; decide
    · have := ih (by omega)
      rw [pow_succ]; omega

private theorem counted {f : Nat→Bool} {j L : Nat} (jL : j<L) (hit : f j=true) :
    tally f j+1≤tally f L := by
  have h := tally_le f (show j+1≤L by omega)
  simpa [tally,hit] using h

/-- When the second marker attains the necessary three-quarter binade
ratio, every post-marker read of an earlier gate occurs at the very next
addition. Later protected nonstar gates need only have an input at or
after the seed. The chronology condition applies just to actual returns. -/
theorem sole_immediate_return (p : Parents) {r s L B : Nat} (rs : r≤s) (sL : s≤L)
    (base : paths p r s≤B) (older : ∀ l<s, paths p r l≤B)
    (inlet : ∀ j, s≤j → j<L → s≤(p j false).val ∨ s≤(p j true).val)
    (chron : ∀ j, s≤j → j<L → returns p s j=true →
      (p j false).val=j ∨ (p j true).val=j)
    (heavy : (3*2^(tally (returns p s) L))*(B*paths p s L) < 4*paths p r L) :
    tally (returns p s) L≤1 ∧ ∀ j, s<j → j<L →
      s≤(p j false).val ∧ s≤(p j true).val := by
  let A := tally (returns p s) L
  let common := B*paths p s L
  have den := return_denominators p inlet chron
  have one := return_ratio (k:=1) p rs sL base older inlet
    (fun j sj jL _ => (den (j+1) (by omega) (by omega)).1)
  have o : paths p r L≤(1+A)*common := by simpa [A,common,Nat.mul_assoc] using one
  have small : 3*2^A < 4*(1+A) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=common)
    calc
      _ < _ := heavy
      _ ≤ _ := Nat.mul_le_mul_left 4 o
      _ = _ := by ring
  have bound : A≤1 := by by_contra! h; exact (Nat.not_lt_of_ge (power_gap A (by omega))) small
  refine ⟨bound,?_⟩
  intro j sj jL
  by_contra! old
  have hit : returns p s j=true := by simp [returns]; omega
  have jcount := counted jL hit
  have first : returns p s s≠true := by
    intro link
    have init := counted sj link
    dsimp only [A] at bound
    omega
  have ju : 0<A := by dsimp only [A]; omega
  have eq : A=1 := by omega
  have two := return_ratio (k:=2) p rs sL base older inlet
    (fun k sk kL _ => (den (k+1) (by omega) (by omega)).2 first (by omega))
  have tw : 2*paths p r L ≤ (2+A)*common := by simpa [A,common,Nat.mul_assoc] using two
  change (3*2^A)*common<4*paths p r L at heavy
  rw [eq] at heavy tw
  omega

end KS.PhysicalRight
