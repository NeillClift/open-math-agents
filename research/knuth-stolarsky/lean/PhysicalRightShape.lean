import PhysicalRight
import PhysicalFour

/-! Specialize the two-replay comparison to the actual ordered injections
of a minimal four-crossing witness. Only the strict binade test is left
as a numerical premise. -/
namespace KS.PhysicalRight
open KS.Crossings KS.PhysicalCrossingBounds KS.PhysicalObstruction KS.PhysicalMinimal

private theorem prefix_returns (p : Parents) {s j : Nat} (h : j≤s) :
    tally (returns p s) j=0 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [tally,ih (by omega),returns,show ¬s≤j by omega]

theorem missed_split (p : Parents) {r s L : Nat} (sL : s≤L)
    (closed : ∀ j, s≤j → j<L → ∀ b, r≤(p j b).val)
    (inlet : ∀ j, s≤j → j<L → s≤(p j false).val ∨ s≤(p j true).val)
    (chron : ∀ j, s≤j → j<L → returns p s j=true →
      (p j false).val=j ∨ (p j true).val=j) :
    tally (missed p r s) L=tally (missed p r s) s+tally (returns p s) L := by
  have den := return_denominators p inlet chron
  have split (j : Nat) (sj : s≤j) (jl : j≤L) :
      tally (missed p r s) j=tally (missed p r s) s+tally (returns p s) j := by
    induction j with
    | zero => simp_all [tally]
    | succ i ih =>
      by_cases same : i+1=s
      · rw [same,prefix_returns _ (Nat.le_refl s),Nat.add_zero]
      have si : s≤i := by omega
      have il : i<L := by omega
      have link (b : Bool) : 0<paths p s (p i b) ↔ s≤(p i b).val := by
        constructor
        · intro h; by_contra! small; rw [paths_before _ _ _ small] at h; omega
        · intro h; exact (den (p i b).val h (Nat.le_trans (p i b).isLt.le jl)).1
      have ins : inner p r i=true := decide_eq_true ⟨closed i si il false,closed i si il true⟩
      have e : missed p r s i=returns p s i := by
        simp only [missed,ins,Bool.true_and,active,returns,si,true_and,link]
        by_cases x : s≤(p i false).val <;> by_cases y : s≤(p i true).val <;>
          simp_all
      change tally (missed p r s) i + _ = _ + (tally (returns p s) i + _)
      rw [ih si (by omega),e]
      omega
  exact split L sL le_rfl

theorem pre_max (p : Parents) {r s : Nat}
    (chron : ∀ j, r≤j → j<s → (p j false).val=j ∨ (p j true).val=j) :
    ∀ l≤s, paths p r l≤paths p r s := by
  have all (j : Nat) (js : j≤s) : ∀l≤j, paths p r l≤paths p r j := by
    induction j with
    | zero =>
      intro l hl
      have eq : l=0 := by omega
      simp [eq]
    | succ i ih =>
      intro l le
      by_cases late : l=i+1
      · simp [late]
      apply (ih (by omega) l (by omega)).trans
      by_cases early : i<r
      · rw [paths_before p r i early]; omega
      · have si : r≤i := by omega
        have eq : paths p r (i+1)=paths p r (p i false)+paths p r (p i true) := by
          rw [paths,if_neg (by omega)]
        rw [eq]
        rcases chron i si (by omega) with a|b
        · rw [a]; omega
        · rw [b]; omega
  exact all s le_rfl

/-- From the full coefficient test for the second use, the injected output
is a cut vertex except for an optional single immediate return. The same
strict three-quarter inequality already holds at the second marker itself. -/
theorem second_marker (p : Parents) {r s L : Nat} (rs : r≤s) (sL : s≤L)
    (closed : ∀ j, s≤j → j<L → ∀ b, r≤(p j b).val)
    (pre : ∀ j, r≤j → j<s → (p j false).val=j ∨ (p j true).val=j)
    (inlet : ∀ j, s≤j → j<L → s≤(p j false).val ∨ s≤(p j true).val)
    (chron : ∀ j, s≤j → j<L → returns p s j=true →
      (p j false).val=j ∨ (p j true).val=j)
    (threshold : 3*2^(tally (missed p r s) L)*paths p s L < 4*paths p r L) :
    (∀ j, s<j → j<L → s≤(p j false).val ∧ s≤(p j true).val) ∧
    3*2^(tally (missed p r s) s) < 4*paths p r s := by
  let M := tally (missed p r s) s
  let A := tally (returns p s) L
  have ml : paths p r s≤2^M := by
    have g := compare_paths p (r:=r) (t:=s) (u:=r) rs le_rfl s s le_rfl
    simpa [self_paths,M] using g
  have old := pre_max p pre
  rw [missed_split p sL closed inlet chron,Nat.pow_add] at threshold
  have heavy : 3*2^A*(2^M*paths p s L)<4*paths p r L := by
    convert threshold using 1
    dsimp only [M,A]
    ring
  obtain ⟨bound,out⟩ := sole_immediate_return p rs sL ml
    (fun l ls => (old l ls.le).trans ml) inlet chron heavy
  refine ⟨out,?_⟩
  have den := return_denominators p inlet chron
  have one := return_ratio (k:=1) p rs sL (Nat.le_refl (paths p r s))
    (fun l ls => old l ls.le) inlet (fun j sj jL _ => (den (j+1) (by omega) (by omega)).1)
  have exactFactor : 1+A=2^A := by
    have lim : A≤1 := bound
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp lim with eq|eq <;> simp [eq]
  change 1*paths p r L≤(1+A)*paths p r s*paths p s L at one
  rw [Nat.one_mul,exactFactor] at one
  apply Nat.lt_of_mul_lt_mul_right (a:=2^A*paths p s L)
  calc
    _ = 3*2^A*(2^M*paths p s L) := by dsimp only [M]; ring
    _ < 4*paths p r L := heavy
    _ ≤ 4*(2^A*paths p r s*paths p s L) := Nat.mul_le_mul_left 4 one
    _ = _ := by ring

theorem minimal_shape {L h i} {q : Program L h} (minim : Minimal (i:=i) q) :
    ∃ t<L, ∃ u<L, i<t ∧ t<u ∧ (∃ b d : Bool, (q.p t b).val=i ∧ (q.p u d).val=i) ∧
      (3*2^(tally (missed q.p (i+1) (u+1)) L)*paths q.p (u+1) L < 4*paths q.p (i+1) L →
        (∀ j, u+1<j → j<L → u+1≤(q.p j false).val ∧ u+1≤(q.p j true).val) ∧
        3*2^(tally (missed q.p (i+1) (u+1)) (u+1)) < 4*paths q.p (i+1) (u+1)) := by
  obtain ⟨_,t,tL,u,uL,it,tu,b,d,readT,readU,front⟩ := KS.PhysicalFour.shape minim
  refine ⟨t,tL,u,uL,it,tu,⟨b,d,readT,readU⟩,?_⟩
  have closed (j : Nat) (sj : u+1≤j) (jl : j<L) (b' : Bool) : i+1≤(q.p j b').val := by
    by_contra! before
    have edge : crossing q.p (i+1) (j,b') := ⟨before,by dsimp; omega⟩
    have member : (j,b')∈cutSet q.p (i+1) L := by
      apply List.mem_toFinset.mpr
      exact List.count_pos_iff.mp (by rw [occurrence_count _ _ _ edge]; exact minim.1.live _ (by dsimp;omega) (by dsimp;omega))
    rw [front] at member
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at member
    omega
  apply second_marker q.p (by omega) (by omega) closed
  · exact fun j rj js => minim.1.laterStar j (by omega) (by omega)
  · intro j sj jl
    rcases minim.1.laterStar j (by omega) jl with a|b
    · exact Or.inl (by rw [a]; exact sj)
    · exact Or.inr (by rw [b]; exact sj)
  · exact fun j sj jl _ => minim.1.laterStar j (by omega) jl

end KS.PhysicalRight
