import NormalizedMass
import NormalizedGeometry
import NormalizedRoles
import MarkedEndpoint

/-! The Knuth–Stolarsky inequality for arbitrarily many normalized fork
blocks, with arbitrary ordinary pieces between them and at either end. -/
namespace KS.NormalizedChain
open KS.Blocks KS.NormalizedGraph KS.NormalizedFamilies KS.NormalizedGeometry
noncomputable section

theorem population_bound (c : Chain) :
    KS.Propagation.population (endpoint c false) ≤ 2^(size c - (endpoint c false).log2) :=
  KS.MarkedEndpoint.population_bound (place c) (rules c) (w c) (verts c)
    (verts_nodup c) (geometry c) (represents c)
    (endpoint c false) (doublingCount c) (size c) (KS.NormalizedMass.common_scale c)
    (by rw [verts_count,budget])

/-- Each fork uses three non-doubling gates and its three explicit doubling
runs. Each ordinary piece pays exactly its actual number of steps. -/
def blockLength (v : Fork × Piece) := den v.1+3+v.2.length

private def extend (c : Chain) (v : Fork × Piece) := Chain.step c v.1 v.2

private theorem end_fold (c : Chain) (blocks : List (Fork × Piece)) :
    endpoint (blocks.foldl extend c)=runPhysical (endpoint c) blocks := by
  induction blocks generalizing c with
  | nil => rfl
  | cons v rest ih => exact ih (extend c v)

private theorem size_fold (c : Chain) (blocks : List (Fork × Piece)) :
    size (blocks.foldl extend c)=size c+(blocks.map blockLength).sum := by
  induction blocks generalizing c with
  | nil => simp
  | cons v rest ih =>
    simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons,extend,size,blockLength]
    omega

/-- The physical recurrence in `Blocks.runPhysical` obeys KS with its
explicit chain length, independently of the number of forks and port choices. -/
theorem run_population (p : Piece) (blocks : List (Fork × Piece)) :
    let N := runPhysical (portMass p false) blocks false
    KS.Propagation.population N ≤ 2^(p.length+(blocks.map blockLength).sum-N.log2) := by
  simpa only [end_fold,size_fold,endpoint,size] using
    population_bound (blocks.foldl extend (.init p))

end
end KS.NormalizedChain
