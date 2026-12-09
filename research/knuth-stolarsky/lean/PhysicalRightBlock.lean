import PhysicalRightExceptions

/-! Compose the entire right side into a physically justified normalized
fork. An optional interior jump adds one to the first doubling run and
removes one from the final run, with precisely the original exit indices. -/
namespace KS.PhysicalRight
open KS.Crossings KS.PhysicalObstruction KS.PhysicalMinimal

structure RightBlock {L h : Nat} (q : Program L h) (i t u : Nat) : Prop where
  firstUse : i<t
  separated : t+1<u
  finalUse : u<L
  powers : ∃ Q d : Nat, 2≤Q ∧ 1≤d ∧ i+Q+1+d=u ∧
    q.a u=2^d*(2^Q*q.a (i-1)+q.a i)
  exitValue : q.a (u+1)=q.a u+q.a i
  reads : ∀ g, u+1≤g → g<L → ∀ b, u+1≤(q.p g b).val ∨ (g=u+1 ∧ (q.p g b).val=u)

private theorem double_run (a : Nat→Nat) {l u : Nat} (lu : l≤u)
    (dbl : ∀ j, l≤j → j<u → a (j+1)=2*a j) : a u=2^(u-l)*a l := by
  have all (v : Nat) : l≤v → v≤u → a v=2^(v-l)*a l := by
    induction v with
    | zero =>
      intro le _
      have eq : l=0 := by omega
      simp [eq]
    | succ v ih =>
      intro lv vu
      by_cases same : v+1=l
      · simp [same]
      rw [dbl v (by omega) (by omega),ih (by omega) (by omega),show v+1-l=(v-l)+1 by omega,pow_succ]
      ring
  exact all u lu le_rfl

/-- This builder only needs local gate identities and the verified
boundary conditions; the unmodified suffix may contain other holes. -/
theorem block_of_route {L h i t u : Nat} (q : Program L h)
    (it : i<t) (sep : t+1<u) (uL : u<L)
    (z : q.a t=2^(t-i)*q.a (i-1)) (first : q.a (t+1)=q.a t+q.a i)
    (last : q.a (u+1)=q.a u+q.a i)
    (step : ∀ j, t<j → j<u → ∀ b, (q.p j b).val=j ∨ (j=t+1 ∧ (q.p j b).val=t))
    (major : (q.p (t+1) false).val=t+1 ∨ (q.p (t+1) true).val=t+1)
    (extraDist : (∃ b, (q.p (t+1) b).val=t) → t+2<u)
    (plainDist : (∀ b, (q.p (t+1) b).val≠t) → i+1<t)
    (post : ∀ j, u+1<j → j<L → u+1≤(q.p j false).val ∧ u+1≤(q.p j true).val)
    (single : u+1<L → ∀ b, (q.p (u+1) b).val<u+1 → (q.p (u+1) b).val=u) :
    RightBlock q i t u := by
  refine ⟨it,sep,uL,?_,last,?_⟩
  · have dbl (j : Nat) (_tj : t<j) (ju : j<u)
        (plain : ∀ b, (q.p j b).val=j) : q.a (j+1)=2*q.a j := by
      rw [q.gate j (by omega),plain false,plain true]; omega
    by_cases ex : ∃ b, (q.p (t+1) b).val=t
    · have far := extraDist ex
      obtain ⟨b,rd⟩ := ex
      have jump : q.a (t+2)=q.a (t+1)+q.a t := by
        have total := q.gate (t+1) (by omega)
        change q.a (t+2)=_ at total
        cases b <;> rcases major with l|r
        · omega
        · rw [rd,r] at total; omega
        · rw [rd,l] at total; omega
        · omega
      have rest := double_run q.a (l:=t+2) (u:=u) (by omega) (by
        intro j tj ju
        exact dbl j (by omega) ju fun b => (step j (by omega) ju b).resolve_right (by omega))
      refine ⟨t-i+1,u-(t+2),by omega,by omega,by omega,?_⟩
      rw [rest,jump,first,z,pow_succ]; ring
    · have distance := plainDist (fun b hb => ex ⟨b,hb⟩)
      have rest := double_run q.a (l:=t+1) (u:=u) (by omega) (by
        intro j tj ju
        apply dbl j (by omega) ju; intro b
        rcases step j (by omega) ju b with ok|⟨eq,older⟩
        · exact ok
        · subst j; exact False.elim (ex ⟨b,older⟩))
      exact ⟨t-i,u-(t+1),by omega,by omega,by omega,by rw [rest,first,z]⟩
  · intro j uj jl b
    by_cases same : j=u+1
    · subst j
      rcases le_or_gt (u+1) (q.p (u+1) b).val with ok|old
      · exact .inl ok
      · exact .inr ⟨rfl,single jl b old⟩
    · have both := post j (by omega) jl
      left; cases b <;> first | exact both.1 | exact both.2

theorem block_of_access {L h i t u : Nat} {q : Program L h} (m : Route q i u)
    (cut : KS.PhysicalInlet.Cut q i t u) : RightBlock q i t u := by
  have it := cut.tLate; have sep := separated_of_route m cut; have ul := cut.finalUse
  obtain ⟨k,v,ik,_,_,initial,_⟩ := KS.PhysicalInlet.shape_of_access m.access
  have eq : k=i-1 := by omega
  rw [eq] at initial
  have basic := minimal_gates_of_route m cut
  apply block_of_route q it sep ul (first_value_of_route m cut initial) (injection_eq_of_route m cut t (.inl rfl))
    (injection_eq_of_route m cut u (.inr rfl)) (fun j tj ju => basic.2.2 j (by omega) ju (by omega))
    (m.pre (j:=t+1) (by omega) (by omega) (by omega))
    (extra_requires_double_of_route m cut) (long_entrance_of_route m cut) basic.1
  intro next b old
  exact (return_parent_of_route m cut next b old).resolve_right (by omega)

theorem block {L h i t u : Nat} {q : Program L h} (m : Minimal (i:=i) q)
    (cut : KS.PhysicalInlet.Cut q i t u) : RightBlock q i t u :=
  block_of_access (.of_last m) cut

end KS.PhysicalRight
