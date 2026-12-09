import PhysicalSealedAccess
import PhysicalRightRoute
import PhysicalFrontier

/-! Recover the right-side route of any protected frontier. The two
uses of the bypass necessarily occur before the older inlet port. The
optional final predecessor between the ports stays chronological. -/
namespace KS.PhysicalSealedRight
open KS.PhysicalFrontier KS.PhysicalObstruction KS.Crossings KS.PhysicalCrossingBounds

theorem access {L h s o i} {q : Program L h} (m : Minimal L h s o i q) :
    KS.PhysicalInlet.Access q i := by
  have io := below_older m.toCandidate
  obtain ⟨chron,close⟩ := sealed m.toCandidate
  exact KS.PhysicalSealedAccess.of_sealed (u:=o-1) m.ranked (m.index.trans_le m.bound) m.hole
    (fun j ij h _ => chron j ij (by omega)) (fun j _ h jl b => close j (by omega) jl b)

theorem before_older {L h s o i t u} {q : Program L h} (m : Candidate L h s o i q)
    (cut : KS.PhysicalInlet.Cut q i t u) : u<o := by
  obtain ⟨_,d,_,read,_⟩ := cut.wiring
  have end_ := cut.finalUse
  by_contra! after
  have := (sealed m).2 u after end_ d
  omega

theorem of_frontier {L h s o i t u} {q : Program L h} (m : Minimal L h s o i q)
    (cut : KS.PhysicalInlet.Cut q i t u) : KS.PhysicalRight.Route q i u := by
  have before := before_older m.toCandidate cut
  refine ⟨access m,m.fewer,?_⟩
  intro j ij jl
  by_cases before' : j<s
  · exact Or.inl (m.between j ij before')
  · exact Or.inr ⟨before.trans_le (m.shield.core j (by omega) jl false),
      before.trans_le (m.shield.core j (by omega) jl true)⟩

end KS.PhysicalSealedRight
