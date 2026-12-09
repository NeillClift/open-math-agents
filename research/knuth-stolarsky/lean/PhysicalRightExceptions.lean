import PhysicalRightAdjacent

/-! Exclude the single interior jump with no following doubling, and
exclude the single entrance doubling when there is no interior jump. -/
namespace KS.PhysicalRight
open KS.Crossings KS.PhysicalBypass KS.PhysicalAttach KS.PhysicalObstruction KS.PhysicalMinimal

theorem extra_requires_double_of_route {L h i t u : Nat} {q : Program L h}
    (m : Route q i u) (cut : KS.PhysicalInlet.Cut q i t u)
    (extra : ∃ b, (q.p (t+1) b).val=t) : t+2<u := by
  have it := cut.tLate; have tu := separated_of_route m cut; have ul := cut.finalUse
  by_contra! near
  have same : u=t+2 := by omega
  obtain ⟨k,v,ik,vk,skip,initial,_⟩ := KS.PhysicalInlet.shape_of_access m.access
  obtain ⟨rank,old,tree,hole,len,hold⟩ := prefix_built q.a q.p L q.start q.increasing q.gate k (by omega)
  let P := q.a k
  let w := q.a v
  let n := t-i
  let Z := 2^n*P
  let T := Z+(P+w)
  have ht : q.a t=Z := first_value_of_route m cut initial
  have hT : q.a (t+1)=T := by rw [injection_eq_of_route m cut t (.inl rfl),ht,skip]
  have hW : q.a u=T+Z := by
    rw [same,sum_with_of_route u m (by omega : i<t+1) (by omega : t+1<L) (Nat.lt_succ_self t) (by omega) extra,hT,ht]
  have hV : q.a (u+1)=2*T := by
    rw [injection_eq_of_route m cut u (.inr rfl),hW,skip]; dsimp only [T,P,w]; omega
  obtain ⟨cheap,save⟩ := KS.PhysicalRepairs.single_jump tree (hold v vk.le) n
  by_cases ret : u+1<L ∧ ∃ b, (q.p (u+1) b).val=u
  · have hY : q.a (u+2)=2*T+(T+Z) := by
      rw [sum_with_of_route u m (by omega : i<u+1) ret.1 (Nat.lt_succ_self u) le_rfl ret.2,hV,hW]
    obtain ⟨more,done,sz,held⟩ := save
    change Built rank (2*T+(T+Z)) more at done
    change 2*T∈(2*T+(T+Z))::more at held
    rw [←hY] at done held
    rw [←hV] at held
    apply reject_splice_of_route m (by omega : u+2≤L) done (by dsimp only [n] at sz;omega)
      (rank_drop_of_route m hole (by omega) (by omega))
    intro x hx
    rcases bounds_at_of_route m cut x hx with eq|eq
    · simpa [eq] using held
    · simp [eq]
  · obtain ⟨more,done,sz⟩ := cheap
    change Built rank (2*T) more at done
    rw [←hV] at done
    apply reject_splice_of_route m (by omega : u+1≤L) done (by dsimp only [n] at sz;omega)
      (rank_drop_of_route m hole (by omega) (by omega))
    rintro x ⟨xu,g,ug,gL,b,read⟩
    by_cases last : x=u+1
    · simp [last]
    have imm : g=u+1 := by
      by_contra! no; have picks := (minimal_gates_of_route m cut).1 g (by omega) gL; cases b <;> omega
    subst g
    have parent := return_parent_of_route m cut gL b (by omega)
    exact False.elim (ret ⟨gL,b,by omega⟩)

theorem long_entrance_of_route {L h i t u : Nat} {q : Program L h}
    (m : Route q i u) (cut : KS.PhysicalInlet.Cut q i t u)
    (ordinary : ∀ b, (q.p (t+1) b).val≠t) : i+1<t := by
  have it := cut.tLate; have tu := separated_of_route m cut; have ul := cut.finalUse
  by_contra! near
  have same : t=i+1 := by omega
  obtain ⟨k,v,ik,vk,skip,initial,_⟩ := KS.PhysicalInlet.shape_of_access m.access
  obtain ⟨rank,old,tree,hole,len,hold⟩ := prefix_built q.a q.p L q.start q.increasing q.gate k (by omega)
  have hT : q.a (t+1)=2*q.a k+(q.a k+q.a v) := by
    rw [injection_eq_of_route m cut t (.inl rfl),same,initial,skip]
  obtain ⟨more,done,sz,held⟩ := KS.PhysicalRepairs.short_entrance tree (hold v vk.le)
  rw [←hT] at done held
  rw [←skip] at held
  apply reject_splice_of_route m (by omega : t+1≤L) done (by omega) (rank_drop_of_route m hole (by omega) (by omega))
  rintro x ⟨xl,g,gT,gL,b,read⟩
  by_cases last : x=t+1
  · simp [last]
  have xi : x=i := by
    by_cases early : g<u
    · have step := (minimal_gates_of_route m cut).2.2 g (by omega) early (by omega) b
      rcases step with self|⟨eq,prior⟩
      · omega
      · subst g; exact False.elim (ordinary b prior)
    by_cases atU : g=u
    · subst g
      have pair := cut.wiring
      obtain ⟨bb,dd,_,w,_⟩ := pair
      have chr := m.pre (j:=u) (by omega) ul le_rfl
      cases b <;> cases dd <;> omega
    by_cases ret : g=u+1
    · subst g
      have p := return_parent_of_route m cut gL b (by omega)
      omega
    have tail := (minimal_gates_of_route m cut).1 g (by omega) gL
    cases b <;> omega
  simpa [xi] using held

theorem extra_requires_double {L h i t u : Nat} {q : Program L h}
    (m : Minimal (i:=i) q) (cut : KS.PhysicalInlet.Cut q i t u)
    (extra : ∃ b, (q.p (t+1) b).val=t) : t+2<u :=
  extra_requires_double_of_route (Route.of_last m) cut extra

theorem long_entrance {L h i t u : Nat} {q : Program L h}
    (m : Minimal (i:=i) q) (cut : KS.PhysicalInlet.Cut q i t u)
    (ordinary : ∀ b, (q.p (t+1) b).val≠t) : i+1<t :=
  long_entrance_of_route (Route.of_last m) cut ordinary

end KS.PhysicalRight
