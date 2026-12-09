import Std

/-!
# Replacing a fixed or unary marked root by ordinary intervals

Port sites are exterior and private. Doubling integer coordinates and extending
each old right end by one preserves all intersections and separates the two
ports even if both marked ends originally occupied the very same single site.
The theorem specifies the *whole* resulting intersection relation, so in
particular it precludes accidental edges between simultaneous replacements.
-/

namespace KS.PortGeometry

structure Interval where
  lo : Int
  hi : Int
  ordered : lo ≤ hi
deriving DecidableEq

def meet (a b : Interval) : Prop := a.lo ≤ b.hi ∧ b.lo ≤ a.hi

theorem meet_comm (a b : Interval) : meet a b ↔ meet b a := and_comm

def split (a : Interval) : Interval :=
  ⟨2*a.lo, 2*a.hi+1, by have := a.ordered; omega⟩

theorem split_meet (a b : Interval) : meet (split a) (split b) ↔ meet a b := by
  simp only [meet, split]
  omega

def leftNear (x : Int) : Interval := ⟨2*x-2, 2*x, by omega⟩
def leftFar (x : Int) : Interval := ⟨2*x-2, 2*x-2, by omega⟩
def rightNear (y : Int) : Interval := ⟨2*y+1, 2*y+3, by omega⟩
def rightFar (y : Int) : Interval := ⟨2*y+3, 2*y+3, by omega⟩

/-- A left port names the only ordinary interval at the extreme left site. -/
structure LeftPort (old : V → Interval) where
  mark : V
  site : Int
  atMark : (old mark).lo = site
  privateSite : ∀ i, i ≠ mark → site < (old i).lo

structure RightPort (old : V → Interval) where
  mark : V
  site : Int
  atMark : (old mark).hi = site
  privateSite : ∀ i, i ≠ mark → (old i).hi < site

theorem LeftPort.near_meets {old : V → Interval} (p : LeftPort old) (i : V) :
    meet (leftNear p.site) (split (old i)) ↔ i = p.mark := by
  have ho := (old i).ordered
  by_cases h : i = p.mark
  · subst i
    have hf := p.atMark
    simp [meet, leftNear, split, hf] <;> omega
  · have hf := p.privateSite i h
    simp [meet, leftNear, split, h] <;> omega

theorem LeftPort.far_meets_none {old : V → Interval} (p : LeftPort old) (i : V) :
    ¬ meet (leftFar p.site) (split (old i)) := by
  have h : p.site ≤ (old i).lo := by
    by_cases eq : i=p.mark
    · subst i; simp [p.atMark]
    · exact Int.le_of_lt (p.privateSite i eq)
  simp only [meet, leftFar, split]; omega

theorem RightPort.near_meets {old : V → Interval} (p : RightPort old) (i : V) :
    meet (rightNear p.site) (split (old i)) ↔ i = p.mark := by
  have ho := (old i).ordered
  by_cases h : i = p.mark
  · subst i
    have hf := p.atMark
    simp [meet, rightNear, split, hf] <;> omega
  · have hf := p.privateSite i h
    simp [meet, rightNear, split, h] <;> omega

theorem RightPort.far_meets_none {old : V → Interval} (p : RightPort old) (i : V) :
    ¬ meet (rightFar p.site) (split (old i)) := by
  have h : (old i).hi ≤ p.site := by
    by_cases eq : i=p.mark
    · subst i; simp [p.atMark]
    · exact Int.le_of_lt (p.privateSite i eq)
  simp only [meet, rightFar, split]; omega

theorem sites_ordered {old : V → Interval} (left : LeftPort old) (right : RightPort old) :
    left.site ≤ right.site := by
  have hl := left.atMark
  have hr := right.atMark
  have intv := (old left.mark).ordered
  by_cases h : left.mark = right.mark
  · rw [h] at hl intv
    omega
  · have smaller := right.privateSite left.mark h
    omega

inductive Vertex (V : Type) where
  | old (v : V)
  | leftNear | leftFar | rightNear | rightFar
deriving DecidableEq

/-- A unary port uses both vertices on that side. A freed child uses just the
near vertex; the far vertex can be omitted. An unconsumed port uses neither. -/
def place (old : V → Interval) (l : LeftPort old) (r : RightPort old) :
    Vertex V → Interval
  | .old i => split (old i)
  | .leftNear => leftNear l.site
  | .leftFar => leftFar l.site
  | .rightNear => rightNear r.site
  | .rightFar => rightFar r.site

/-- The two alternatives at one port intersect each other. Only the near
alternative meets an old interval. Opposite ports have no new-to-new edge. -/
def intended (old : V → Interval) (l : LeftPort old) (r : RightPort old) :
    Vertex V → Vertex V → Prop
  | .old i, .old j => meet (old i) (old j)
  | .old i, .leftNear | .leftNear, .old i => i = l.mark
  | .old i, .rightNear | .rightNear, .old i => i = r.mark
  | .leftFar, .leftNear | .leftNear, .leftFar => True
  | .rightFar, .rightNear | .rightNear, .rightFar => True
  | .leftNear, .leftNear | .leftFar, .leftFar => True
  | .rightNear, .rightNear | .rightFar, .rightFar => True
  | _, _ => False

/-- Realization theorem for every pair, including coincident marked vertices
and integer intervals initially supported at a single site. Restricting this
identity to any subset preserves it, so it also applies to fixed-root children. -/
theorem realizes {old : V → Interval} (l : LeftPort old) (r : RightPort old)
    (a b : Vertex V) : meet (place old l r a) (place old l r b) ↔ intended old l r a b := by
  have order := sites_ordered l r
  cases a <;> cases b <;> simp only [place, intended]
  all_goals first
    | exact split_meet _ _
    | exact l.near_meets _
    | exact r.near_meets _
    | exact (meet_comm _ _).trans (l.near_meets _)
    | exact (meet_comm _ _).trans (r.near_meets _)
    | exact iff_false_intro (l.far_meets_none _)
    | exact iff_false_intro (r.far_meets_none _)
    | exact (meet_comm _ _).trans (iff_false_intro (l.far_meets_none _))
    | exact (meet_comm _ _).trans (iff_false_intro (r.far_meets_none _))
    | (simp [meet, leftNear, rightNear, leftFar, rightFar] <;> omega)

/-- An unconsumed opposite port remains exterior and private after replacing
one end. The far edge of its old marked interval is unchanged by insertions. -/
theorem right_port_survives_left {old : V → Interval} (l : LeftPort old) (r : RightPort old) :
    (split (old r.mark)).hi = 2*r.site+1 ∧
    (∀ i, i ≠ r.mark → (split (old i)).hi < 2*r.site+1) ∧
    (leftNear l.site).hi < 2*r.site+1 ∧ (leftFar l.site).hi < 2*r.site+1 := by
  have order := sites_ordered l r
  refine ⟨by simp [split,r.atMark], ?_, ?_, ?_⟩
  · intro i hi; have := r.privateSite i hi; simp [split]; omega
  · simp [leftNear]; omega
  · simp [leftFar]; omega

theorem left_port_survives_right {old : V → Interval} (l : LeftPort old) (r : RightPort old) :
    (split (old l.mark)).lo = 2*l.site ∧
    (∀ i, i ≠ l.mark → 2*l.site < (split (old i)).lo) ∧
    2*l.site < (rightNear r.site).lo ∧ 2*l.site < (rightFar r.site).lo := by
  have order := sites_ordered l r
  refine ⟨by simp [split,l.atMark], ?_, ?_, ?_⟩
  · intro i hi; have := l.privateSite i hi; simp [split]; omega
  · simp [rightNear]; omega
  · simp [rightFar]; omega

/-- A genuinely fresh component is disjoint from every old component,
independently of the naming scheme used by the originals. -/
def locatedMeet {P : Type} (a b : P × Interval) : Prop := a.1 = b.1 ∧ meet a.2 b.2

theorem fresh_isolated {P : Type} (original : P) (u v : Interval) :
    ¬ locatedMeet (P := Sum P Unit) (.inl original,u) (.inr (),v) := by
  intro h
  cases h.1

/-- Admissibility after deleting one child: raw flags are (root, surviving child).
A blocked child is forbidden. The replacement flags are (root alone, root+child). -/
def allowed (blocked sel child : Bool) : Prop :=
  child = true → sel = true ∧ blocked = false

def alternatives (blocked alone both : Bool) : Prop :=
  (alone = true → both = false) ∧ (both = true → blocked = false)

def encode (sel child : Bool) : Bool × Bool := (sel && !child, child)
def decode (alone both : Bool) : Bool × Bool := (alone || both, both)

theorem encode_valid (blocked sel child : Bool) (h : allowed blocked sel child) :
    alternatives blocked (encode sel child).1 (encode sel child).2 ∧
      decode (encode sel child).1 (encode sel child).2 = (sel,child) := by
  cases blocked <;> cases sel <;> cases child <;>
    simp_all [allowed, alternatives, encode, decode]

theorem decode_valid (blocked alone both : Bool) (h : alternatives blocked alone both) :
    allowed blocked (decode alone both).1 (decode alone both).2 ∧
      encode (decode alone both).1 (decode alone both).2 = (alone,both) := by
  cases blocked <;> cases alone <;> cases both <;>
    simp_all [allowed, alternatives, encode, decode]

theorem encode_weight (q w : Nat) (blocked sel child : Bool) (h : allowed blocked sel child) :
    (if sel then q else 0) + (if child then w else 0) =
    (if (encode sel child).1 then q else 0) + (if (encode sel child).2 then q+w else 0) := by
  cases sel <;> cases child <;> simp_all [allowed, encode]

end KS.PortGeometry
