import PhysicalInlet

/-! At the last injection u, a gate after the active hole either uses its
predecessor, or both its parents lie above u. This covers a protected
suffix of arbitrary complexity. -/
namespace KS.PhysicalRight
open KS.Crossings KS.PhysicalObstruction KS.PhysicalMinimal

structure Route {L h} (q : Program L h) (i u : Nat) : Prop where
  access : KS.PhysicalInlet.Access q i
  fewer : ∀ k<h, ¬Nonempty (Program L k)
  gates : ∀ j, i<j → j<L →
    ((q.p j false).val=j ∨ (q.p j true).val=j) ∨ (u<(q.p j false).val ∧ u<(q.p j true).val)

theorem Route.of_last {L h i u} {q : Program L h} (m : Minimal (i:=i) q) : Route q i u :=
  ⟨KS.PhysicalInlet.Access.of_last m,m.1.fewer,fun j ij jl => Or.inl (m.1.laterStar j ij jl)⟩

theorem Route.old {L h i u} {q : Program L h} (route : Route q i u)
    {j : Nat} (ij : i<j) (jl : j<L) {b : Bool} (bound : (q.p j b).val≤u) :
    (q.p j false).val=j ∨ (q.p j true).val=j := by
  rcases route.gates _ ij jl with ch|both
  · exact ch
  · cases b <;> omega

theorem Route.pre {L h i u} {q : Program L h} (route : Route q i u)
    {j : Nat} (ij : i<j) (jl : j<L) (ju : j≤u) :
    (q.p j false).val=j ∨ (q.p j true).val=j :=
  route.old ij jl (b:=false) ((Nat.le_of_lt_succ (q.p j false).isLt).trans ju)

end KS.PhysicalRight
