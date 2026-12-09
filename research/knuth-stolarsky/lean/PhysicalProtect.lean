import PhysicalFrontier

/-! Promote one actual fork onto an already certified suffix, including
the two marked ports of adjacent blocks. All indices refer to the original
physical tape. -/
namespace KS.PhysicalProtect
open KS.Blocks KS.PhysicalPieces KS.PhysicalPeeling KS.PhysicalFrontier KS.PhysicalObstruction
noncomputable section
open Classical

theorem piece_of_gates {L h} (q : Program L h) {v s older : Nat} (vs : v≤s) (sL : s≤L)
    (star : ∀ j, v≤j → j<s → Chron q.p j)
    (reads : ∀ j, v≤j → j<s → ∀ b, v≤(q.p j b).val ∨ (j=v ∧ (q.p j b).val=older)) :
    Slice q.a v (s-v) older := by
  intro k size
  let j := v+k
  have past : v≤j := by dsimp [j]; omega
  have end_ : j<s := by dsimp [j]; omega
  have gate := q.gate j (by omega)
  have old (b : Bool) : v≤(q.p j b).val ∨ (k=0 ∧ (q.p j b).val=older) := by
    rcases reads j past end_ b with hz|⟨same,old⟩
    · exact .inl hz
    · exact .inr ⟨by dsimp [j] at same; omega,old⟩
  rcases star j past end_ with f|t
  · refine ⟨(q.p j true).val, Nat.le_of_lt_succ (q.p j true).isLt, ?_, old true⟩
    simpa [j, Nat.add_assoc, f] using (show q.a (j+1)=q.a j+q.a (q.p j true).val by rw [gate,f])
  · refine ⟨(q.p j false).val, Nat.le_of_lt_succ (q.p j false).isLt, ?_, old false⟩
    simpa [j, Nat.add_assoc] using (show q.a (j+1)=q.a j+q.a (q.p j false).val by rw [gate,t,Nat.add_comm])

/-- The fork exits at V, before both values supplied to the next protected
fork. If the intervening piece has an optional final minor its older port
is still the original predecessor, including a one-step piece. -/
theorem attach_fork {a L s o k u} (tail : Tail a s o L) (bd : Boundary a s o)
    (f : Fork) (physical : ForkAt a k u f)
    (before : exitIndex k f≤o) (piece : Slice a (exitIndex k f) (s-exitIndex k f) (exitIndex k f-1)) :
    Tail a k u L := by
  let v := exitIndex k f
  have vs : v≤s := by rcases bd with eq|⟨eq,_⟩ <;> change exitIndex k f≤s <;> omega
  have span : v+(s-v)=s := by omega
  rcases bd with pure|⟨optional,proper⟩
  · subst o
    have out : back v (s-v) false true=s := by simpa [back] using span
    apply Tail.fork f physical piece false (by simp [CanMark])
    change Tail a (v+(s-v)) (back v (s-v) false true) L
    rwa [span,out]
  · have vv : v≤o := before
    have sm : s-v=(o-v)+1 := by omega
    have old : v+(o-v)=o := by omega
    have mark : CanMark a v (s-v) true := by
      intro _
      exact ⟨o-v,sm,by rwa [span,old]⟩
    have out : back v (s-v) true true=o := by simp [back,sm,old]
    apply Tail.fork f physical piece true mark
    change Tail a (v+(s-v)) (back v (s-v) true true) L
    rwa [span,out]

/-- A canonical fork, with a local star tail up to the old boundary and
the verified parent-index guard at its new inlet, contradicts a minimally
unprocessed counterexample. This terminates even when the number of
protected forks is unbounded. -/
theorem no_canonical {L h s o i} {q : Program L h} (m : Minimal L h s o i q)
    {k u} (f : Fork) (early : k<s) (ports : Boundary q.a k u) (phys : ForkAt q.a k u f)
    (before : exitIndex k f≤o)
    (star : ∀ j, exitIndex k f≤j → j<s → Chron q.p j)
    (reads : ∀ j, exitIndex k f≤j → j<s → ∀ b,
      exitIndex k f≤(q.p j b).val ∨ (j=exitIndex k f ∧ (q.p j b).val=exitIndex k f-1))
    (guard : Shield q.p k u L) : False := by
  have os : o≤s := by rcases m.ports with e|⟨e,_⟩ <;> omega
  exact no_earlier_port m q early ports (attach_fork m.covered m.ports f phys before
    (piece_of_gates q (before.trans os) m.bound star reads)) guard le_rfl

end
end KS.PhysicalProtect
