import PhysicalJoin
import PhysicalSealedRight
import PhysicalRightBlock
import PhysicalOptimum

/-! The unrestricted Knuth–Stolarsky inequality, in the statement used
by LeftToSolve and in population form for any addition chain. -/
namespace KS

/-- Every addition chain of length r ending at n uses at least
floor(log₂ n) + ceil(log₂ ν(n)) additions. -/
theorem knuth_stolarsky : Endpoint.Target := by
  apply PhysicalFrontier.target_iff.mpr
  rintro ⟨L,h,s,o,i,w,m⟩
  obtain ⟨t,u,cut⟩ := PhysicalInlet.cut_of_access (PhysicalFrontier.access m)
  have right := PhysicalRight.block_of_access (PhysicalSealedRight.of_frontier m cut) cut
  obtain ⟨Q,d,hQ,hd,budget,X⟩ := right.powers
  exact PhysicalJoin.close m cut hQ hd budget X right.exitValue
    (fun j uj js => right.reads j uj (js.trans_le m.bound))

/-- In particular this applies to a shortest chain, with s=r−floor(log₂ n). -/
theorem population_le_small_steps {n r : Nat} {a : Nat → Nat} (hc : Endpoint.SiteChain n r a) :
    Propagation.population n ≤ 2^(r-n.log2) := by
  have pos := (Endpoint.entry_bounds hc r le_rfl).1
  rw [hc.2.1] at pos
  exact (Endpoint.logarithmic_iff hc).mp (knuth_stolarsky n pos r a hc)

/-- ν(n) ≤ 2^(ℓ(n)−⌊log₂ n⌋), with ℓ the minimum over actual chains. -/
theorem optimal_population : ∀ n : Nat, 0<n →
    Propagation.population n ≤ 2^(PhysicalOptimum.smallSteps n) :=
  PhysicalOptimum.target_iff.mp knuth_stolarsky

end KS
