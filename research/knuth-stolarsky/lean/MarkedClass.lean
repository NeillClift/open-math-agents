import MarkedMinimal

/-! Hereditary hypotheses on the nonordinary ports of a weighted graph.
They refer only to the displayed labels. Removing the second child of a
binary fork therefore gives a unary fork over the surviving labels. -/
namespace KS.MarkedClass
open KS.DeletionLinks KS.MarkedMinimal

structure Geometry (r : Rules V) (w : V → Nat) (vs : List V) where
  roots : RootSystem r vs
  weights : ∀ x∈vs, ∀ p∈vs, r.requires x p → 1≤w x ∧ 2≤w p
  port : ∀ x∈vs, ∀ p∈vs, r.requires x p → ∃ mark, ∀ y∈vs, r.conflict x y → y=mark

def Geometry.restrict {r : Rules V} {w : V → Nat} {vs ys : List V}
    (g : Geometry r w vs) (inc : ys⊆vs) : Geometry r w ys where
  roots := g.roots.restrict inc
  weights := fun x hx p hp => g.weights x (inc hx) p (inc hp)
  port := by
    intro x hx p hp req
    obtain ⟨m,h⟩ := g.port x (inc hx) p (inc hp) req
    exact ⟨m,fun y hy => h y (inc hy)⟩

theorem Geometry.unique {r : Rules V} {w : V→Nat} {vs : List V} (g : Geometry r w vs)
    {x p q : V} (hx : x∈vs) (hp : p∈vs) (hq : q∈vs)
    (xp : r.requires x p) (xq : r.requires x q) : p=q :=
  g.roots.uniqueParent x hx p hp q hq xp xq

theorem Geometry.noChain {r : Rules V} {w : V→Nat} {vs : List V} (g : Geometry r w vs)
    {x p q : V} (hx : x∈vs) (hp : p∈vs) (hq : q∈vs)
    (xp : r.requires x p) (pq : r.requires p q) : False :=
  (g.roots.rootAt p hp (g.roots.parent x hx p hp xp)).optional q hq pq

theorem Geometry.root_clear {r : Rules V} {w : V→Nat} {vs : List V} (g : Geometry r w vs)
    {x p z : V} (hx : x∈vs) (hp : p∈vs) (hz : z∈vs)
    (xp : r.requires x p) : ¬r.conflict p z :=
  (g.roots.rootAt p hp (g.roots.parent x hx p hp xp)).clear z hz

end KS.MarkedClass
