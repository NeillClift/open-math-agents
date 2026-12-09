import PhysicalRightPrefix
import PhysicalRightRoute

/-! On the actual four-crossing witness, the only possible ordinary
nondoubling strictly between the two injections is the gate immediately
after the first injection, using the first injection's predecessor. -/
namespace KS.PhysicalRight
open KS.Crossings KS.PhysicalCrossingBounds KS.PhysicalObstruction KS.PhysicalMinimal

theorem tally_lt_of_hit {f : Nat→Bool} {l k j : Nat} (lk : l≤k) (kj : k<j)
    (hit : f k=true) : tally f l<tally f j := by
  have mono : Monotone (tally f) := monotone_nat_of_le_succ (fun _ => Nat.le_add_right _ _)
  have x := mono lk
  have y := mono (show k+1≤j by omega)
  simp only [tally,hit,if_true] at y
  omega

/-- Parent labels of each addition that doubles its projected value:
the exceptional unequal labels are exactly the two sides of the earlier
injection. -/
theorem actual_doubles (p : Parents) {r t u : Nat}
    (shape : ∀ j, r≤j → j≤u → inner p r j≠true → j=t ∨ j=u)
    (exact_ : ∀ l, r≤l → l≤u+1 → paths p r l=2^(tally (inner p r) l)) :
    ∀ j, r≤j → j≤u → inner p r j=true → ∀ b : Bool,
      (p j b).val=j ∨ (j=t+1 ∧ (p j b).val=t) := by
  intro j rj ju ins b
  let M := tally (inner p r)
  let C := paths p r
  have mono : Monotone M := monotone_nat_of_le_succ (fun _ => Nat.le_add_right _ _)
  have ri (d : Bool) : r≤(p j d).val := by
    have both := of_decide_eq_true ins
    cases d <;> first | exact both.1 | exact both.2
  have eq (d : Bool) : C (p j d)=2^(M (p j d)) := exact_ _ (ri d) (by have := (p j d).isLt;omega)
  have le (d : Bool) : C (p j d)≤2^(M j) := by
    rw [eq]; exact Nat.pow_le_pow_right (by decide) (mono (Nat.le_of_lt_succ (p j d).isLt))
  have recu : C (j+1)=C (p j false)+C (p j true) := by
    change paths p r (j+1)=_; rw [paths,if_neg (by omega)]
  have gain := exact_ (j+1) (by omega) (by omega)
  change C (j+1)=2^(M (j+1)) at gain
  have step : M (j+1)=M j+1 := by simp [M,tally,ins]
  rw [step,pow_succ,recu] at gain
  have xf := le false
  have xt := le true
  have equal : C (p j b)=2^(M j) := by cases b <;> omega
  have same : M (p j b)=M j := by
    rw [eq] at equal
    exact (Nat.pow_right_injective (by decide : 1<2)) equal
  by_cases near : (p j b).val=j
  · exact Or.inl near
  have pj := (p j b).isLt
  have no (v : Nat) (pv : (p j b).val≤v) (vj : v<j) : inner p r v≠true := by
    intro hit; have h := tally_lt_of_hit pv vj hit
    change M (p j b)<M j at h; omega
  have k := shape (p j b) (ri b) (by omega) (no _ le_rfl (by omega))
  have pred := shape (j-1) (by have := ri b; omega) (by omega)
    (no _ (by omega) (by omega))
  omega

theorem outside_cases_of_route {L h i t u : Nat} {q : Program L h}
    (m : Route q i u) (cut : KS.PhysicalInlet.Cut q i t u)
    (j : Nat) (ij : i<j) (jl : j<L) (v : Bool) (low : (q.p j v).val<i+1) :
    j=t ∨ j=u := by
  obtain ⟨b,d,_,_,front⟩ := cut.wiring
  have edge : crossing q.p (i+1) (j,v) := ⟨low,by dsimp; omega⟩
  have member : (j,v)∈cutSet q.p (i+1) L := by
    apply List.mem_toFinset.mpr
    exact List.count_pos_iff.mp (by rw [occurrence_count _ _ _ edge]; exact m.access.live _ (by dsimp;omega) (by dsimp;omega))
  rw [front] at member
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at member
  omega

theorem outside_cases {L h i t u : Nat} {q : Program L h}
    (m : Minimal (i:=i) q) (cut : KS.PhysicalInlet.Cut q i t u)
    (j : Nat) (ij : i<j) (jl : j<L) (v : Bool) (low : (q.p j v).val<i+1) :
    j=t ∨ j=u :=
  outside_cases_of_route (Route.of_last m) cut j ij jl v low

theorem inner_of_other_of_route {L h i t u : Nat} {q : Program L h}
    (m : Route q i u) (cut : KS.PhysicalInlet.Cut q i t u)
    (j : Nat) (ij : i<j) (jl : j<L) (tne : j≠t) (une : j≠u) :
    inner q.p (i+1) j=true := by
  apply decide_eq_true
  have each (b : Bool) : i+1≤(q.p j b).val := by
    by_contra! low
    exact ((outside_cases_of_route m cut j ij jl b low).elim tne une)
  exact ⟨each false,each true⟩

theorem inner_of_other {L h i t u : Nat} {q : Program L h}
    (m : Minimal (i:=i) q) (cut : KS.PhysicalInlet.Cut q i t u)
    (j : Nat) (ij : i<j) (jl : j<L) (tne : j≠t) (une : j≠u) :
    inner q.p (i+1) j=true :=
  inner_of_other_of_route (Route.of_last m) cut j ij jl tne une

/-- These are the genuine two uses of the bypassed entry, labelled as
parent occurrences of gates t+1,u+1. All gates strictly after u+2 use
only u+1 and newer. On the approach to the second use all ordinary gates
double except the first gate after the first injection. -/
theorem minimal_gates_of_route {L h i t u : Nat} {q : Program L h}
    (m : Route q i u) (cut : KS.PhysicalInlet.Cut q i t u) :
    (∀ j, u+1<j → j<L → u+1≤(q.p j false).val ∧ u+1≤(q.p j true).val) ∧
    (∀ l, i+1≤l → l≤u+1 → paths q.p (i+1) l=2^(tally (inner q.p (i+1)) l)) ∧
    ∀ j, i<j → j<u → j≠t → ∀ b : Bool,
      (q.p j b).val=j ∨ (j=t+1 ∧ (q.p j b).val=t) := by
  have tlate := cut.tLate; have order := cut.ordered; have final_ := cut.finalUse
  have location := outside_cases_of_route m cut
  have closed (j : Nat) (after : u+1≤j) (jl : j<L) (v : Bool) : i+1≤(q.p j v).val := by
    by_contra! small
    have := location j (by omega) jl v small; omega
  have pre (j : Nat) (ij : i+1≤j) (ju : j<u+1) := m.pre (j:=j) (by omega) (by omega) (by omega)
  have localGain := second_marker q.p (by omega : i+1≤u+1) (by omega : u+1≤L) closed pre
    (by
      intro j uj jl
      rcases m.gates j (by omega) jl with (a|a)|a
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
      · exact Or.inl a.1)
    (by
      intro j uj jl hit
      have some := (of_decide_eq_true hit).2
      rcases some with l|r
      · exact m.old (by omega) jl (b:=false) (by omega)
      · exact m.old (by omega) jl (b:=true) (by omega)) (KS.PhysicalInlet.right_ratio_of_access m.access cut u (.inr rfl))
  have exact_ := exact_prefix q.p (by omega : i+1≤u+1) pre localGain.2
  refine ⟨localGain.1,exact_,?_⟩
  have loc (j : Nat) (ij : i+1≤j) (ju : j≤u) (bad : inner q.p (i+1) j≠true) : j=t ∨ j=u := by
    have no : ¬(i+1≤(q.p j false).val ∧ i+1≤(q.p j true).val) := fun h => bad (decide_eq_true h)
    by_cases fst : (q.p j false).val<i+1
    · exact location j (by omega) (by omega) false fst
    · exact location j (by omega) (by omega) true (by omega)
  intro j ij ju jt
  apply actual_doubles q.p loc exact_ j (by omega) (by omega)
  by_contra fail; have := loc j (by omega) (by omega) fail; omega

theorem minimal_gates {L h i t u : Nat} {q : Program L h}
    (m : Minimal (i:=i) q) (cut : KS.PhysicalInlet.Cut q i t u) :
    (∀ j, u+1<j → j<L → u+1≤(q.p j false).val ∧ u+1≤(q.p j true).val) ∧
    (∀ l, i+1≤l → l≤u+1 → paths q.p (i+1) l=2^(tally (inner q.p (i+1)) l)) ∧
    ∀ j, i<j → j<u → j≠t → ∀ b : Bool,
      (q.p j b).val=j ∨ (j=t+1 ∧ (q.p j b).val=t) :=
  minimal_gates_of_route (Route.of_last m) cut

end KS.PhysicalRight
