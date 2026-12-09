import MarkedBranches
import PortGeometry

namespace KS.MarkedRegression
open KS.MarkedBranches

-- z tells whether the one ordinary zero is included in the independent set.
-- Both children meet z and remain mutually compatible on the split ports.
private def singletonRoot : Root Bool :=
  ⟨2, ⟨1, Bool.not⟩, ⟨1, Bool.not⟩⟩

theorem double_marked_singleton :
    singletonRoot.bare = 4 ∧
    relaxed false [singletonRoot] + relaxed true [singletonRoot] = 13 ∧
    actual false [singletonRoot] + actual true [singletonRoot] = 45 := by decide

-- A weight-two root with two free weight-one children and an independent
-- ordinary zero. The isolated child pieces must be fresh.
private def freeRoot : Root Bool :=
  ⟨2, ⟨1, fun _ => true⟩, ⟨1, fun _ => true⟩⟩

theorem two_free_children :
    freeRoot.bare = 4 ∧
    relaxed false [freeRoot] + relaxed true [freeRoot] = 18 ∧
    actual false [freeRoot] + actual true [freeRoot] = 50 := by decide

end KS.MarkedRegression
