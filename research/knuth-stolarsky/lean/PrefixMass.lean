import DeletionLinks

/-!
# One-position mass estimate from actual relaxed selections

The vertices in the availability list are the positives together with the
residual zero vertices. The independent ordinary anchors are summed out:
each anchor meeting the selected set divides its normalized activity by two.
A newly available root may invalidate choices with a previously free child.
-/

namespace KS.PrefixMass

open KS.DeletionLinks (Rules)
open KS.Propagation (units)

structure Graph (V A : Type) where
  rules : Rules V
  raw : V → Nat
  anchors : List A
  touches : V → A → Prop

def relaxed (g : Graph V A) (available selected : List V) : Prop :=
  (∀ i ∈ selected, ∀ j ∈ selected, ¬g.rules.conflict i j) ∧
  (∀ i ∈ selected, ∀ j ∈ available, g.rules.requires i j → j ∈ selected)

/-- All selection lists (one representative per subset when the input is nodup). -/
def choices {V : Type} : List V → List (List V)
  | [] => [[]]
  | v :: vs => choices vs ++ (choices vs).map (v :: ·)

theorem sublist_of_choice {s av : List V} (h : s ∈ choices av) : s.Sublist av := by
  induction av generalizing s with
  | nil => simp [choices] at h; subst s; exact .slnil
  | cons v av ih =>
    simp only [choices, List.mem_append, List.mem_map] at h
    rcases h with left | ⟨s', belongs, rfl⟩
    · exact .cons _ (ih left)
    · exact .cons_cons _ (ih belongs)

def hit (g : Graph V A) (s : List V) (anchor : A) : Prop :=
  ∃ v ∈ s, g.touches v anchor

private theorem hit_cons (g : Graph V A) (v : V) (s : List V) (anchor : A) :
    hit g (v::s) anchor ↔ g.touches v anchor ∨ hit g s anchor := by
  simp [hit, List.mem_cons]

private theorem hit_subset (g : Graph V A) {s av : List V} (sub : s.Sublist av)
    {anchor : A} (h : hit g s anchor) : hit g av anchor := by
  obtain ⟨v, sv, touches⟩ := h
  exact ⟨v, sub.mem sv, touches⟩

noncomputable section
open Classical

def number (p : A → Prop) : List A → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + number p xs

def cost (g : Graph V A) (s : List V) : Nat :=
  (s.map g.raw).sum + number (hit g s) g.anchors

def fresh (g : Graph V A) (v : V) (av : List V) : Nat :=
  number (fun a => g.touches v a ∧ ¬ hit g av a) g.anchors

private theorem anchor_payment (g : Graph V A) (v : V) {s av : List V}
    (sub : s.Sublist av) (as : List A) :
    number (hit g s) as + number (fun a => g.touches v a ∧ ¬hit g av a) as ≤
      number (hit g (v::s)) as := by
  induction as with
  | nil => simp [number]
  | cons a as ih =>
    simp only [number, hit_cons]
    by_cases hs : hit g s a
    · have ha := hit_subset g sub hs
      simp [hs, ha]; omega
    · by_cases hn : g.touches v a <;> by_cases ha : hit g av a <;>
        simp [hs, hn, ha] <;> omega

theorem cost_increase (g : Graph V A) (v : V) {s av : List V} (sub : s.Sublist av) :
    cost g s + (g.raw v + fresh g v av) ≤ cost g (v::s) := by
  have paid := anchor_payment g v sub g.anchors
  simp [cost, fresh] at *
  omega

private theorem project_omit (g : Graph V A) {v : V} {s av : List V}
    (valid : relaxed g (v::av) s) : relaxed g av s :=
  ⟨valid.1, fun i hi j hj => valid.2 i hi j (List.mem_cons_of_mem _ hj)⟩

private theorem project_keep (g : Graph V A) {v : V} {s av : List V}
    (new_ : v ∉ av) (valid : relaxed g (v::av) (v::s)) : relaxed g av s := by
  constructor
  · intro i hi j hj
    exact valid.1 i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj)
  · intro i hi j hj req
    have keep := valid.2 i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj) req
    rcases List.mem_cons.mp keep with eq | stays
    · subst j; contradiction
    · exact stays

/-- Scaled numerator of one normalized choice. Take B at least the maximum
cost so all dyadic terms are represented exactly. -/
def term (g : Graph V A) (B : Nat) (av s : List V) : Nat :=
  if relaxed g av s then units B (cost g s) else 0

def mass (g : Graph V A) (B : Nat) (av : List V) : Nat :=
  ((choices av).map (term g B av)).sum

private theorem lower_units {B small big sh : Nat} (fit : big ≤ B) (costs : small+sh ≤ big) :
    units B big * 2^sh ≤ units B small := by
  unfold units
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

private theorem one_row (g : Graph V A) (B : Nat) (v : V) {s av : List V}
    (new_ : v ∉ av) (sub : s.Sublist av) (fit : cost g (v::s) ≤ B) :
    (term g B (v::av) s + term g B (v::av) (v::s)) * 2^(g.raw v + fresh g v av) ≤
      term g B av s * (2^(g.raw v + fresh g v av) + 1) := by
  let w := g.raw v + fresh g v av
  have left : term g B (v::av) s ≤ term g B av s := by
    unfold term
    by_cases h : relaxed g (v::av) s
    · simp [h, project_omit g h]
    · simp [h]
  have right : term g B (v::av) (v::s) * 2^w ≤ term g B av s := by
    unfold term
    by_cases h : relaxed g (v::av) (v::s)
    · simp only [h, project_keep g new_ h, if_true]
      exact lower_units fit (cost_increase g v sub)
    · simp [h]
  have a := Nat.mul_le_mul_right (2^w) left
  change (_+_)*2^w ≤ _*(2^w+1)
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]
  omega

private theorem sum_rows {X : Type} (rows : List X) (a b c : X → Nat) (k : Nat)
    (point : ∀ x ∈ rows, (a x+b x)*k ≤ c x*(k+1)) :
    ((rows.map a).sum+(rows.map b).sum)*k ≤ (rows.map c).sum*(k+1) := by
  induction rows with
  | nil => simp
  | cons x rows ih =>
    have top := point x (by simp)
    have tail := ih (fun y hy => point y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons]
    have merge : (a x+(rows.map a).sum + (b x+(rows.map b).sum))*k =
        (a x+b x)*k+((rows.map a).sum+(rows.map b).sum)*k := by grind
    rw [merge, Nat.add_mul (c x) (rows.map c).sum]
    exact Nat.add_le_add top tail

/-- Successor inequality used by SuffixBounds.factor. Ordinary edges and
arbitrary child prerequisites are both retained when a root first appears. -/
theorem one_step (g : Graph V A) (B : Nat) {av : List V} {v : V}
    (new_ : v ∉ av) (fit : ∀ s ∈ choices av, cost g (v::s) ≤ B) :
    mass g B (v::av) * 2^(g.raw v + fresh g v av) ≤
      mass g B av * (2^(g.raw v + fresh g v av) + 1) := by
  have total := sum_rows (choices av) (term g B (v::av))
    (fun s => term g B (v::av) (v::s)) (term g B av) (2^(g.raw v + fresh g v av))
    (fun s h => one_row g B v new_ (sublist_of_choice h) (fit s h))
  simpa [mass, choices, List.map_map, Function.comp_def] using total

/-- Raw weight plus a safe allowance for every touched anchor. -/
def precision (g : Graph V A) (av : List V) := (av.map g.raw).sum + g.anchors.length

private theorem cost_fits (g : Graph V A) {av s : List V} (sub : s.Sublist av) :
    cost g s ≤ precision g av := by
  have countBound (p : A → Prop) (xs : List A) : number p xs ≤ xs.length := by
    induction xs with
    | nil => simp [number]
    | cons x xs ih => simp only [number, List.length_cons]; split <;> omega
  have rawBound : (s.map g.raw).sum ≤ (av.map g.raw).sum := by
    induction sub with
    | slnil => simp
    | cons x sub ih => simp; omega
    | cons_cons x sub ih => simp; omega
  unfold cost precision
  exact Nat.add_le_add rawBound (countBound _ _)

theorem one_step_at_precision (g : Graph V A) {B : Nat} {av : List V} {v : V}
    (new_ : v ∉ av) (wide : precision g (v::av) ≤ B) :
    mass g B (v::av) * 2^(g.raw v + fresh g v av) ≤
      mass g B av * (2^(g.raw v + fresh g v av)+1) :=
  one_step g B new_ (fun _ h => Nat.le_trans (cost_fits g (.cons_cons v (sublist_of_choice h))) wide)

/-- Raw weight plus anchors newly touched by v alone among the final pair. -/
def own (g : Graph V A) (v w : V) (av : List V) : Nat :=
  g.raw v + fresh g v (w::av)

def shared (g : Graph V A) (v w : V) (av : List V) : Nat :=
  number (fun a => g.touches v a ∧ g.touches w a ∧ ¬hit g av a) g.anchors

private theorem separate_new (g : Graph V A) (v w : V) (av : List V) :
    g.raw v + fresh g v av = own g v w av + shared g v w av := by
  have parts (as : List A) :
      number (fun a => g.touches v a ∧ ¬hit g av a) as =
      number (fun a => g.touches v a ∧ ¬hit g (w::av) a) as +
      number (fun a => g.touches v a ∧ g.touches w a ∧ ¬hit g av a) as := by
    induction as with
    | nil => simp [number]
    | cons a as ih =>
      simp [hit_cons] at ih
      simp only [number, hit_cons]
      by_cases hv : g.touches v a <;> by_cases hw : g.touches w a <;>
        by_cases old : hit g av a <;> simp [hv, hw, old] <;> omega
  unfold own fresh shared
  rw [parts]
  omega

private theorem shared_comm (g : Graph V A) (v w : V) (av : List V) :
    shared g v w av = shared g w v av := by
  unfold shared
  congr 1
  funext a
  apply propext
  grind

private theorem scaled_branch (g : Graph V A) {B sh : Nat} {av s av' s' : List V}
    (pr : relaxed g av' s' → relaxed g av s) (fit : cost g s' ≤ B)
    (paid : cost g s + sh ≤ cost g s') :
    term g B av' s' * 2^sh ≤ term g B av s := by
  unfold term
  by_cases h : relaxed g av' s'
  · simp only [h, pr h, if_true]
    exact lower_units fit paid
  · simp [h]

private theorem four_terms {o v w both old a b d : Nat}
    (ho : o ≤ old) (hv : v*(d*a) ≤ old) (hw : w*(d*b) ≤ old)
    (hb : both*(d*a*b) ≤ old) :
    (o+v+w+both)*(d*a*b) ≤ old*((d*a*b)+(a+b+1)) := by
  have p := Nat.mul_le_mul_right (d*a*b) ho
  have q := Nat.mul_le_mul_right b hv
  have r := Nat.mul_le_mul_right a hw
  calc
    _ = o*(d*a*b) + (v*(d*a))*b + (w*(d*b))*a + both*(d*a*b) := by grind
    _ ≤ old*(d*a*b) + old*b + old*a + old := by omega
    _ = _ := by grind

private theorem four_row (g : Graph V A) {B : Nat} {s av : List V} {v w : V}
    (newv : v ∉ av) (neww : w ∉ v::av) (sub : s.Sublist av)
    (wide : precision g (w::v::av) ≤ B) :
    let a := own g v w av
    let b := own g w v av
    let d := shared g v w av
    let f := term g B (w::v::av)
    (f s + f (v::s) + f (w::s) + f (w::v::s)) * (2^d*2^a*2^b) ≤
      term g B av s * (2^d*2^a*2^b + (2^a+2^b+1)) := by
  dsimp only
  apply four_terms
  · have pr : relaxed g (w::v::av) s → relaxed g av s :=
      fun h => project_omit g (project_omit g h)
    unfold term
    by_cases h : relaxed g (w::v::av) s <;> simp [h, pr]
  · have pr : relaxed g (w::v::av) (v::s) → relaxed g av s :=
      fun h => project_keep g newv (project_omit g h)
    have fit := Nat.le_trans (cost_fits g (.cons w (.cons_cons v sub))) wide
    have paid := cost_increase g v sub
    rw [separate_new g v w av] at paid
    rw [Nat.mul_comm (2^shared g v w av), ← Nat.pow_add]
    exact scaled_branch g pr fit paid
  · have pr : relaxed g (w::v::av) (w::s) → relaxed g av s :=
      fun h => project_omit g (project_keep g neww h)
    have fit := Nat.le_trans (cost_fits g (.cons_cons w (.cons v sub))) wide
    have paid := cost_increase g w sub
    rw [separate_new g w v av, shared_comm g w v av] at paid
    rw [Nat.mul_comm (2^shared g v w av), ← Nat.pow_add]
    exact scaled_branch g pr fit paid
  · have pr : relaxed g (w::v::av) (w::v::s) → relaxed g av s :=
      fun h => project_keep g newv (project_keep g neww h)
    have fit := Nat.le_trans (cost_fits g (.cons_cons w (.cons_cons v sub))) wide
    have paidV := cost_increase g v sub
    have paidW := cost_increase g w (.cons_cons v sub)
    rw [separate_new g v w av] at paidV
    change cost g (v::s) + own g w v av ≤ cost g (w::v::s) at paidW
    rw [← Nat.pow_add, ← Nat.pow_add]
    apply scaled_branch g pr fit
    omega

private theorem sum_pointwise {X : Type} (rows : List X) (f g : X → Nat) (k l : Nat)
    (point : ∀ x ∈ rows, f x*k ≤ g x*l) :
    (rows.map f).sum * k ≤ (rows.map g).sum * l := by
  induction rows with
  | nil => simp
  | cons x xs ih =>
    have h := point x (by simp)
    have t := ih (fun y hy => point y (by simp [hy]))
    simpa [Nat.add_mul] using Nat.add_le_add h t

private theorem sum_plus {X : Type} (rows : List X) (f g : X → Nat) :
    (rows.map (fun x => f x + g x)).sum = (rows.map f).sum + (rows.map g).sum := by
  induction rows with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- The last two vertices can share new anchors. Conditioning once on their
union gives the exact joint upper factor in SuffixBounds.pair. This covers two
children touching the same anchor and any order of root insertion. -/
theorem last_pair (g : Graph V A) {B : Nat} {av : List V} {v w : V}
    (newv : v ∉ av) (neww : w ∉ v::av) (wide : precision g (w::v::av) ≤ B) :
    let a := own g v w av
    let b := own g w v av
    let d := shared g v w av
    mass g B (w::v::av) * (2^d*2^a*2^b) ≤
      mass g B av * (2^d*2^a*2^b + (2^a+2^b+1)) := by
  dsimp only
  have total := sum_pointwise (choices av)
    (fun s => term g B (w::v::av) s + term g B (w::v::av) (v::s) +
      term g B (w::v::av) (w::s) + term g B (w::v::av) (w::v::s))
    (term g B av) _ _ (fun s hs => four_row g newv neww (sublist_of_choice hs) wide)
  simp only [sum_plus] at total
  simpa [mass, choices, List.map_map, Function.comp_def, Nat.add_assoc] using total


theorem number_mono {p q : A → Prop} (implies : ∀ a, p a → q a) (as : List A) :
    number p as ≤ number q as := by
  induction as with
  | nil => simp [number]
  | cons x xs ih =>
    simp only [number]
    by_cases hp : p x
    · simp [hp, implies x hp]; omega
    · by_cases hq : q x <;> simp [hp,hq] <;> omega

theorem cost_mono (g : Graph V A) {s av : List V} (sub : s.Sublist av) :
    cost g s ≤ cost g av := by
  have rawBound : (s.map g.raw).sum ≤ (av.map g.raw).sum := by
    induction sub with
    | slnil => simp
    | cons x sub ih => simp; omega
    | cons_cons x sub ih => simp; omega
  exact Nat.add_le_add rawBound (number_mono (fun _ h => hit_subset g sub h) _)

theorem cost_cons (g : Graph V A) (v : V) (av : List V) :
    cost g (v::av) = cost g av + (g.raw v + fresh g v av) := by
  have split (xs : List A) :
      number (hit g (v::av)) xs =
      number (hit g av) xs + number (fun a => g.touches v a ∧ ¬hit g av a) xs := by
    induction xs with
    | nil => simp [number]
    | cons x xs ih =>
      simp only [number]
      rw [propext (hit_cons g v av x)]
      by_cases old : hit g av x <;> by_cases hv : g.touches v x <;>
        simp [old,hv] <;> omega
  unfold cost fresh
  rw [split]
  simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem units_scale {s B plus : Nat} (fits : s ≤ B) :
    units (B+plus) s = units B s * 2^plus := by
  simp only [units, show B+plus-s = B-s+plus by omega, Nat.pow_add]

theorem mass_scale (g : Graph V A) (av : List V) {B : Nat} (extra : Nat)
    (fits : cost g av ≤ B) :
    mass g (B+extra) av = mass g B av * 2^extra := by
  have each (s : List V) (h : s ∈ choices av) :
      term g (B+extra) av s = term g B av s * 2^extra := by
    have bound := Nat.le_trans (cost_mono g (sublist_of_choice h)) fits
    unfold term
    by_cases ok : relaxed g av s <;> simp [ok, units_scale bound]
  have sum (rows : List (List V)) (sub : ∀ s ∈ rows, s ∈ choices av) :
      (rows.map (term g (B+extra) av)).sum = (rows.map (term g B av)).sum * 2^extra := by
    induction rows with
    | nil => simp
    | cons s ss ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons, Nat.add_mul,
          each s (sub s (by simp)), ih (fun z hz => sub z (by simp [hz]))]
  exact sum (choices av) (fun _ h => h)

def tightMass (g : Graph V A) (av : List V) : Nat := mass g (cost g av) av

/-- Clearing just enough powers of two turns the one-step factor into an
integer multiplier. The relaxed parent-child admissibility may shrink here. -/
theorem next_numerator (g : Graph V A) {v : V} {av : List V} (new_ : v ∉ av) :
    tightMass g (v::av) ≤ tightMass g av * (2^(g.raw v+fresh g v av)+1) := by
  let w := g.raw v + fresh g v av
  have bound := one_step g (cost g (v::av)) new_
    (fun s h => cost_mono g (.cons_cons v (sublist_of_choice h)))
  have scale := mass_scale g av w (Nat.le_refl (cost g av))
  rw [← cost_cons] at scale
  change tightMass g (v::av) * 2^w ≤ mass g (cost g (v::av)) av * (2^w+1) at bound
  rw [scale] at bound
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^w from Nat.two_pow_pos _)
  simpa [tightMass,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using bound

/-- Actual graph terminal bound. The proper preceding *relaxed* mass has a
grid spacing of 2^(-cost av). With one remaining positive, the excess on the
new grid is at most the old numerator minus one. This works in the presence
of globally free anchors too. -/
theorem terminal_graph (g : Graph V A) {av : List V} {v : V} {C : Nat}
    (new_ : v ∉ av) (proper : tightMass g av < 2^(C+cost g av))
    (enters : 2^(C+cost g (v::av)) ≤ tightMass g (v::av))
    (sameBinade : tightMass g (v::av) < 2^(C+cost g (v::av)) + 2^(C+cost g (v::av))) :
    KS.Propagation.population (tightMass g (v::av)) ≤ C+cost g av := by
  apply KS.Propagation.terminal_population enters sameBinade _ proper
  let w := g.raw v + fresh g v av
  have bound := next_numerator g new_
  change tightMass g (v::av) ≤ tightMass g av * (2^w+1) at bound
  rw [Nat.mul_add,Nat.mul_one] at bound
  have round := Nat.mul_le_mul_right (2^w)
    (show tightMass g av+1 ≤ 2^(C+cost g av) by omega)
  rw [Nat.add_mul,Nat.one_mul] at round
  have positive : 0 < 2^w := Nat.two_pow_pos _
  have high : C+cost g (v::av) = (C+cost g av)+w := by rw [cost_cons]; omega
  rw [high,Nat.pow_add]
  omega


private theorem grid_mass_eq (g : Graph V A) {P : Nat} (av : List V) (fit : cost g av ≤ P) :
    mass g P av = tightMass g av * 2^(P-cost g av) := by
  have h := mass_scale g av (P-cost g av) (Nat.le_refl (cost g av))
  rwa [show cost g av + (P-cost g av) = P by omega] at h

private theorem scaled_threshold {C b P : Nat} (fit : b ≤ P) :
    2^(C+b) * 2^(P-b) = 2^(C+P) := by
  rw [← Nat.pow_add, show C+b+(P-b) = C+P by omega]

private theorem grid_deficit (g : Graph V A) {P C : Nat} (av : List V)
    (fit : cost g av ≤ P) (proper : tightMass g av < 2^(C+cost g av)) :
    mass g P av + units (C+P) (C+cost g av) ≤ 2^(C+P) := by
  rw [grid_mass_eq g av fit, ← scaled_threshold (C:=C) fit]
  have cap := Nat.mul_le_mul_right (2^(P-cost g av)) (show tightMass g av+1 ≤ 2^(C+cost g av) by omega)
  simpa [Nat.add_mul, units, show C+P-(C+cost g av) = P-cost g av by omega] using cap

private theorem term_le_prefix (f : Nat → Nat) {i n : Nat} (inside : i < n) :
    f i ≤ KS.Propagation.prefixSum f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [KS.Propagation.prefixSum]
    by_cases atLast : i = n
    · subst i; omega
    have := ih (by omega)
    omega

/-- Sorting by raw weight until the final private-weight-ordered pair gives the
inversion bound for every earlier/later pair. Only the two-anchor property is
needed to control the loss from sorting by raw rather than shifted weights. -/
theorem order_from_two_anchors (g : Graph V A) (av : Nat → List V) (v : Nat → V)
    {t last : Nat} (schedule : ∀ i, t ≤ i → i ≤ last → av (i+1) = v i :: av i)
    (two : ∀ i, t ≤ i → i ≤ last → number (g.touches (v i)) g.anchors ≤ 2)
    (rawSorted : ∀ i j, t ≤ i → i < j → j ≤ last → i+1 < last → g.raw (v i) ≤ g.raw (v j))
    (lastOrder : ∀ i, t ≤ i → i+1 = last →
      own g (v i) (v last) (av i) ≤ own g (v last) (v i) (av i)) :
    (∀ i j, t ≤ i → i < j → j ≤ last →
      g.raw (v i) + fresh g (v i) (av i) ≤ g.raw (v j) + fresh g (v j) (av j) + 2) ∧
    (∀ i, t ≤ i → i+1 = last →
      own g (v i) (v last) (av i) ≤ own g (v last) (v i) (av i) ∧
      shared g (v i) (v last) (av i) ≤ 2) := by
  have shareCap (i : Nat) (left : t ≤ i) (right : i ≤ last) :
      shared g (v i) (v last) (av i) ≤ 2 :=
    Nat.le_trans (number_mono (fun _ h => h.1) _) (two i left right)
  constructor
  · intro i j left before right
    by_cases early : i+1 < last
    · have h := rawSorted i j left before right early
      have b : fresh g (v i) (av i) ≤ 2 :=
        Nat.le_trans (number_mono (fun _ h => h.1) _) (two i left (by omega))
      omega
    · have hi : i+1 = last := by omega
      have hj : j = last := by omega
      subst j
      have final : av last = v i :: av i := by rw [← hi]; exact schedule i left (by omega)
      have o := lastOrder i left hi
      have a := separate_new g (v i) (v last) (av i)
      have d := shareCap i left (by omega)
      have lastShift : g.raw (v last) + fresh g (v last) (av last) =
          own g (v last) (v i) (av i) := by rw [final]; rfl
      omega
  · intro i left right
    exact ⟨lastOrder i left right, shareCap i left (by omega)⟩
/-- Full seed lemma for actual relaxed inclusion sums in a fixed order.
The inputs concerning that order are inversion by at most two, and the final
pair's private-weight ordering and shared-anchor count. The true threshold
hypotheses are made only on tight integer numerators; the proof constructs a
sufficient common scale internally for arbitrarily long heavy continuations. -/
theorem ordered_graph_seed (g : Graph V A) (av : Nat → List V) (v : Nat → V)
    {t last C r : Nat} (range : t ≤ last)
    (schedule : ∀ i, t ≤ i → i ≤ last → av (i+1) = v i :: av i)
    (new_ : ∀ i, t ≤ i → i ≤ last → v i ∉ av i)
    (proper : ∀ i, t ≤ i → i ≤ last → tightMass g (av i) < 2^(C+cost g (av i)))
    (enters : 2^(C+cost g (av (last+1))) ≤ tightMass g (av (last+1)))
    (binade : tightMass g (av (last+1)) < 2^(C+cost g (av (last+1))) + 2^(C+cost g (av (last+1))))
    (inversion : ∀ i j, t ≤ i → i < j → j ≤ last →
      g.raw (v i)+fresh g (v i) (av i) ≤ g.raw (v j)+fresh g (v j) (av j)+2)
    (pairOrder : ∀ i, t ≤ i → i+1 = last →
      own g (v i) (v last) (av i) ≤ own g (v last) (v i) (av i) ∧
      shared g (v i) (v last) (av i) ≤ 2)
    (large : 6 ≤ C+cost g (av t)) (seed : (C+cost g (av t))*2^C ≤ 2^(t+1+r)) :
    KS.Propagation.population (tightMass g (av (last+1))) * 2^C ≤ 2^(last+1+r) := by
  let P := KS.Propagation.prefixSum (fun i => cost g (av i)) (last+2) + last+2 + g.anchors.length
  have room (i : Nat) (h : i ≤ last+1) : cost g (av i)+last+1 ≤ P := by
    have bound := term_le_prefix (fun i => cost g (av i)) (n:=last+2) (i:=i) (by omega)
    dsimp only [P]; omega
  have stepCost (i : Nat) (a : t ≤ i) (b : i ≤ last) :
      cost g (av (i+1)) = cost g (av i) + (g.raw (v i)+fresh g (v i) (av i)) := by
    rw [schedule i a b, cost_cons]
  have pairEnd (i : Nat) (a : t ≤ i) (b : i+1 = last) :
      av (last+1) = v last :: v i :: av i := by
    rw [schedule last range (by omega), ← b, schedule i a (by omega)]
  have enough (i : Nat) (h : i ≤ last+1) : cost g (av i) ≤ P := by have := room i h; omega
  have precise (i : Nat) (h : i ≤ last+1) : precision g (av i) ≤ P := by
    have bound := term_le_prefix (fun j => cost g (av j)) (n:=last+2) (i:=i) (by omega)
    have rawLe : ((av i).map g.raw).sum ≤ cost g (av i) := by unfold cost; omega
    unfold precision
    dsimp only [P]
    omega
  have gridEnters : 2^(C+P) ≤ mass g P (av (last+1)) := by
    rw [grid_mass_eq g _ (enough _ (by omega)), ← scaled_threshold (C:=C) (enough (last+1) (by omega))]
    exact Nat.mul_le_mul_right _ enters
  let data : KS.Propagation.SuffixBounds t last :=
    { B := C+P, exp := fun i => C+cost g (av i),
      shift := fun i => g.raw (v i)+fresh g (v i) (av i), mass := fun i => mass g P (av i)
      width := fun i _ hi => by have := room i (by omega); omega
      fits := fun i a b => by have := stepCost i a b; have := room (i+1) (by omega); omega
      exponentStep := fun i a b => by rw [stepCost i a (by omega), Nat.add_assoc]
      inversion := inversion
      deficit := fun i a b => grid_deficit g (av i) (enough i (by omega)) (proper i a b)
      factor := fun i a b => by
        have fit := enough (i+1) (by omega)
        rw [schedule i a b] at fit ⊢
        apply one_step g P (new_ i a b)
        intro s hs
        exact Nat.le_trans (cost_mono g (.cons_cons _ (sublist_of_choice hs))) fit
      enters := gridEnters
      pair := fun i a b => by
        let x := v i
        let y := v last
        have endList := pairEnd i a b
        have oldList : av last = x::av i := by rw [← b]; exact schedule i a (by omega)
        have yFresh := new_ last range (by omega)
        rw [oldList] at yFresh
        have xFresh := new_ i a (by omega)
        have fit := precise (last+1) (by omega)
        rw [endList] at fit ⊢
        obtain ⟨ord,common⟩ := pairOrder i a b
        refine ⟨own g x y (av i), own g y x (av i), shared g x y (av i),
          ord, common, separate_new g x y (av i), ?_⟩
        -- The joint lemma needs precision only for costs of actual rows.
        exact last_pair g xFresh yFresh fit }
  have tailPop : KS.Propagation.population (tightMass g (av (last+1))) ≤ C+cost g (av last) := by
    have final := schedule last range (by omega)
    rw [final] at enters binade ⊢
    exact terminal_graph g (new_ last range (by omega)) (proper last range (by omega)) enters binade
  have exponent := KS.Propagation.propagate_exponent data.exp t last range (data.advance large)
  change C+cost g (av last) ≤ 2^(last-t)*(C+cost g (av t)) at exponent
  calc
    _ ≤ (C+cost g (av last)) * 2^C := Nat.mul_le_mul_right _ tailPop
    _ ≤ (2^(last-t)*(C+cost g (av t)))*2^C := Nat.mul_le_mul_right _ exponent
    _ = 2^(last-t)*((C+cost g (av t))*2^C) := Nat.mul_assoc _ _ _
    _ ≤ 2^(last-t)*2^(t+1+r) := Nat.mul_le_mul_left _ seed
    _ = _ := by rw [← Nat.pow_add, show last-t+(t+1+r)=last+1+r by omega]

end
end KS.PrefixMass
