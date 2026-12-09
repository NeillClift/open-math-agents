import PhysicalRightSplice

/-! Consecutive uses of the skipped value cannot appear in a least
counterexample. The return can require either of two labelled older
inputs, so the constructed replacement depends on the actual suffix. -/
namespace KS.PhysicalRight
open KS.Crossings KS.PhysicalBypass KS.PhysicalAttach KS.PhysicalObstruction KS.PhysicalMinimal

theorem sum_with_of_route {L h i v j : Nat} {q : Program L h} (u : Nat) (m : Route q i u)
    (iv : i<v) (vl : v<L) (jv : j<v) (ju : j≤u) (read : ∃ b, (q.p v b).val=j) :
    q.a (v+1)=q.a v+q.a j := by
  obtain ⟨b,r⟩ := read
  have chr := m.old iv vl (b:=b) (by omega)
  have e := q.gate v vl
  cases b <;> rcases chr with f|f <;> simp_all [Nat.add_comm]

theorem sum_with {L h i v j : Nat} {q : Program L h} (m : Minimal (i:=i) q)
    (iv : i<v) (vl : v<L) (jv : j<v) (read : ∃ b, (q.p v b).val=j) :
    q.a (v+1)=q.a v+q.a j :=
  sum_with_of_route j (Route.of_last m) iv vl jv le_rfl read

theorem bounds_at_of_route {L h i t u : Nat} {q : Program L h}
    (m : Route q i u) (cut : KS.PhysicalInlet.Cut q i t u)
    (j : Nat) (read : Read q.p (u+2) L j) : j=u+1 ∨ j=u+2 := by
  obtain ⟨lim,g,ug,gL,b,eq⟩ := read
  obtain ⟨both,_⟩ := minimal_gates_of_route m cut
  have lo := both g (by omega) gL
  cases b <;> omega

theorem bounds_at {L h i t u : Nat} {q : Program L h}
    (m : Minimal (i:=i) q) (cut : KS.PhysicalInlet.Cut q i t u)
    (j : Nat) (read : Read q.p (u+2) L j) : j=u+1 ∨ j=u+2 :=
  bounds_at_of_route (Route.of_last m) cut j read

theorem separated_of_route {L h i t u : Nat} {q : Program L h}
    (m : Route q i u) (cut : KS.PhysicalInlet.Cut q i t u) : t+1<u := by
  have it := cut.tLate; have tu := cut.ordered; have ul := cut.finalUse
  by_contra! near
  have adjacent : u=t+1 := by omega
  obtain ⟨k,v,ik,vk,skip,initial,_⟩ := KS.PhysicalInlet.shape_of_access m.access
  obtain ⟨rank,old,tree,hole,len,hold⟩ := prefix_built q.a q.p L q.start q.increasing q.gate k (by omega)
  let P := q.a k
  let w := q.a v
  let n := t-i
  let Z := 2^n*P
  let z := P+w
  have npos : 0<n := by dsimp [n]; omega
  have ht : q.a t=Z := first_value_of_route m cut initial
  have hu : q.a u=Z+z := by
    calc
      _ = q.a t+q.a i := adjacent ▸ injection_eq_of_route m cut t (.inl rfl)
      _ = _ := by rw [ht,skip]
  have hv : q.a (u+1)=Z+2*z := by rw [injection_eq_of_route m cut u (.inr rfl),hu,skip]; dsimp [z,P,w]; omega
  have known : w∈P::old := hold _ vk.le
  by_cases returnsT : u+1<L ∧ ∃ b, (q.p (u+1) b).val=u
  · have hy : q.a (u+2)=(Z+2*z)+(Z+z) := by
      rw [sum_with_of_route u m (by omega : i<u+1) returnsT.1 (Nat.lt_succ_self u) le_rfl returnsT.2,hu,hv]
    obtain ⟨j,jn⟩ : ∃ j, n=j+1 := ⟨n-1,by omega⟩
    obtain ⟨more,done,sz,held⟩ := KS.PhysicalRepairs.adjacent_return tree known j
    change Built rank ((2^(j+1)*P+2*z)+(2^(j+1)*P+z)) more at done
    change 2^(j+1)*P+2*z∈((2^(j+1)*P+2*z)+(2^(j+1)*P+z))::more at held
    rw [←jn,←hy] at done
    rw [←jn,←hy,←hv] at held
    apply reject_splice_of_route m (by omega : u+2≤L) done (by dsimp only [n] at jn;omega)
      (rank_drop_of_route m hole (by omega) (by omega))
    intro x hx
    rcases bounds_at_of_route m cut _ hx with eq|eq
    · simpa only [eq] using held
    · simp [eq]
  · obtain ⟨more,done,sz,held⟩ := KS.PhysicalRepairs.adjacent tree known (q:=n) npos
    change Built rank (Z+2*z) more at done
    change Z∈(Z+2*z)::more at held
    rw [←hv] at done held
    rw [←ht] at held
    apply reject_splice_of_route m (by omega : u+1≤L) done (by dsimp only [n] at sz;omega)
      (rank_drop_of_route m hole (by omega) (by omega))
    rintro x ⟨xu,g,ug,gL,b,read⟩
    by_cases same : x=u+1
    · simp [same]
    have later := (minimal_gates_of_route m cut).1
    have immediate : g=u+1 := by
      by_contra! never
      have next := later g (by omega) gL
      cases b <;> omega
    subst g
    have rb := return_parent_of_route m cut gL b (by omega)
    have xt : x=t := by
      by_contra! nt
      have eu : (q.p (u+1) b).val=u := by omega
      exact returnsT ⟨gL,b,eu⟩
    simpa only [xt] using held

theorem separated {L h i t u : Nat} {q : Program L h}
    (m : Minimal (i:=i) q) (cut : KS.PhysicalInlet.Cut q i t u) : t+1<u :=
  separated_of_route (Route.of_last m) cut

end KS.PhysicalRight
