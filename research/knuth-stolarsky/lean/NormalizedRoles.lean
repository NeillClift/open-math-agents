import NormalizedGraph

/-! A physical fork has two positive children and one optional root. Its
boundary contacts remain unique even when both ports meet the same gate. -/
namespace KS.NormalizedGeometry
open KS.Blocks KS.NormalizedPorts KS.NormalizedChain KS.NormalizedGraph KS.MarkedClass
noncomputable section
open Classical

private inductive Role | ordinary | root | child deriving DecidableEq

private def role : (c : Chain) → Label c → Role
  | .init _,_ => .ordinary
  | .step c _ _,.inl a => role c a
  | .step _ _ _,.inr (.inl .root) => .root
  | .step _ _ _,.inr (.inl .left) => .child
  | .step _ _ _,.inr (.inl .right) => .child
  | .step _ _ _,.inr (.inr _) => .ordinary

private theorem tailOrd (c : Chain) (a : Label c) (h : trailing c a) : role c a=.ordinary := by
  cases c with
  | init => rfl
  | step c f p => rcases a with a|(u|i) <;> first | rfl | exact h.elim

private theorem tailUnique (c : Chain) {a b : Label c} (ha : trailing c a) (hb : trailing c b) : a=b := by
  cases c with
  | init p => obtain ⟨_,h₁⟩ := ha; obtain ⟨_,h₂⟩ := hb; exact Nat.add_right_cancel (h₁.trans h₂.symm)
  | step c f p =>
    rcases a with a|(u|i) <;> rcases b with b|(v|j)
    all_goals first
      | exact ha.elim
      | exact hb.elim
      | exact congrArg _ (congrArg _ (Nat.add_right_cancel (ha.2.trans hb.2.symm)))

private theorem reqRoles (c : Chain) (x z : Label c) (req : requires c x z) :
    role c x=.child ∧ role c z=.root ∧ 1≤w c x ∧ 2≤w c z := by
  induction c with
  | init => exact req.elim
  | step c f p ih =>
    rcases x with a|(u|i) <;> rcases z with b|(v|j)
    all_goals try cases u
    all_goals try cases v
    all_goals first
      | exact req.elim
      | exact ih _ _ req
      | exact ⟨rfl,rfl,f.e_pos,f.q_min⟩ | exact ⟨rfl,rfl,f.d_pos,f.q_min⟩

private theorem clear (c : Chain) (x y : Label c) (root : role c x=.root) : ¬conflict c x y := by
  induction c with
  | init => cases root
  | step c f p ih =>
    rcases x with a|(u|i) <;> rcases y with b|(v|j)
    all_goals try cases u
    all_goals try cases v
    all_goals first
      | contradiction
      | exact id
      | exact ih _ _ root
      | exact fun h => by have := (tailOrd c _ h).symm.trans root; contradiction

private theorem unique (c : Chain) (x y z : Label c) (xy : requires c x y) (xz : requires c x z) : y=z := by
  induction c with
  | init => exact xy.elim
  | step c f p ih =>
    rcases x with a|(u|i) <;> rcases y with b|(v|j) <;> rcases z with k|(t|n)
    all_goals try cases u
    all_goals try cases v
    all_goals try cases t
    all_goals first
      | exact xy.elim
      | exact xz.elim
      | rfl
      | exact congrArg Sum.inl (ih _ _ _ xy xz)

private theorem mem_old {c : Chain} {f : Fork} {p : Piece} {a : Label c}
    (h : Sum.inl a∈verts (.step c f p)) : a∈verts c := by
  change Sum.inl a∈concat (verts c) partList (gates p p.length) at h
  simpa [concat,List.mem_append,List.mem_map] using h

private theorem mem_gate {c : Chain} {f : Fork} {p : Piece} {i : Nat}
    (h : Sum.inr (Sum.inr i)∈verts (.step c f p)) : i∈gates p p.length := by
  change Sum.inr (Sum.inr i)∈concat (verts c) partList (gates p p.length) at h
  simpa [concat,List.mem_append,List.mem_map] using h

private theorem uniquePort (c : Chain) (x : Label c) (kid : role c x=.child)
    (y : Label c) (hy : y∈verts c) (xy : conflict c x y)
    (z : Label c) (hz : z∈verts c) (xz : conflict c x z) : y=z := by
  induction c with
  | init => cases kid
  | step c f p ih =>
    have leaf {a : Label c} (h : role c a=.child) : ¬trailing c a :=
      fun t => by have := (tailOrd c _ t).symm.trans h; contradiction
    have local_eq {i j : Nat} (mi : Sum.inr (Sum.inr i)∈verts (.step c f p))
        (mj : Sum.inr (Sum.inr j)∈verts (.step c f p)) (bi : p.minor i=none) (bj : p.minor j=none) : i=j :=
      (p.outside_first i ((gate_mem _ _ _).mp (mem_gate mi)).1 bi).trans
        (p.outside_first j ((gate_mem _ _ _).mp (mem_gate mj)).1 bj).symm
    rcases x with a|(u|i) <;> rcases y with b|(v|j) <;> rcases z with k|(t|n)
    all_goals try cases u
    all_goals try cases v
    all_goals try cases t
    all_goals first
      | exact xy.elim
      | exact xz.elim
      | contradiction
      | rfl
      | exact congrArg Sum.inl (ih _ kid _ (mem_old hy) xy _ (mem_old hz) xz)
      | exact False.elim (leaf kid xy) | exact False.elim (leaf kid xz)
      | exact congrArg Sum.inl (tailUnique c xy xz)
      | exact congrArg _ (congrArg _ (local_eq hy hz xy xz))

def geometry (c : Chain) : Geometry (rules c) (w c) (verts c) := by
  refine ⟨⟨fun x => role c x=.root,?_,?_,?_⟩,?_,?_⟩
  · intro x _ root
    refine ⟨fun y _ => clear c _ _ root,?_,?_⟩
    · intro y _ req
      have := (reqRoles c x y req).1.symm.trans root
      contradiction
    · intro y _ yx z _ zy
      have := (reqRoles c y x yx).1.symm.trans (reqRoles c z y zy).2.1
      contradiction
  · exact fun x _ y _ h => (reqRoles c x y h).2.1
  · exact fun x _ y _ z _ => unique c x y z
  · exact fun x _ y _ req => (reqRoles c x y req).2.2
  · intro x _ z _ req
    by_cases h : ∃ y∈verts c, conflict c x y
    · obtain ⟨y,hy,xy⟩ := h
      exact ⟨y,fun t ht xt => uniquePort c x (reqRoles c x z req).1 t ht xt y hy xy⟩
    · exact ⟨x,fun y hy xy => False.elim (h ⟨y,hy,xy⟩)⟩

end
end KS.NormalizedGeometry
