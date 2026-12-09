import Grades
import Mathlib.Tactic.Ring

/-! Preservation of the actual graph mass under simultaneous anchor absorption.
Cost is only invariant for admissible selections. The cost of an entire prefix
need not be unchanged, since prefix vertices can conflict with each other. -/
namespace KS.AbsorbedMass
open KS.PrefixMass KS.PortGeometry
noncomputable section
open Classical

/-- Transfer each selected incidence into its vertex weight. All conflicts,
prerequisites and the actual anchor labels remain available. -/
def absorb (g : Graph V A) (move : V → A → Prop) : Graph V A where
  rules := g.rules
  raw := fun v => g.raw v + number (move v) g.anchors
  anchors := g.anchors
  touches := fun v a => g.touches v a ∧ ¬ move v a

/-- Exclusivity applies to each moved incidence and another possible
neighbor of its anchor. Extra conflict edges are harmless. -/
structure Valid (g : Graph V A) (move : V → A → Prop) (av : List V) : Prop where
  touched : ∀ v ∈ av, ∀ a, move v a → g.touches v a
  exclusive : ∀ v ∈ av, ∀ u ∈ av, v ≠ u → ∀ a, move v a → g.touches u a → g.rules.conflict v u

private theorem num_none (p : V → Prop) (s : List V) (h : ∀ v ∈ s, ¬p v) :
    number p s = 0 := by
  induction s with
  | nil => rfl
  | cons v s ih => simp [number,h v (by simp),ih (fun u hu => h u (by simp [hu]))]

private theorem num_unique (p : V → Prop) (s : List V) (nd : s.Nodup)
    {v : V} (hv : v ∈ s) (singleton : ∀ w ∈ s, p w ↔ w = v) : number p s = 1 := by
  induction s with
  | nil => contradiction
  | cons u us ih =>
    obtain ⟨hn,hnd⟩ := List.nodup_cons.mp nd
    by_cases eq : u=v
    · subst u
      have no := num_none p us (fun w hw h => hn (((singleton w (by simp [hw])).mp h) ▸ hw))
      simp [number,no,(singleton v (by simp)).mpr rfl]
    · have no : ¬p u := fun x => eq ((singleton u (by simp)).mp x)
      have inTail : v∈us := (List.mem_cons.mp hv).resolve_left (Ne.symm eq)
      simp [number,no,ih hnd inTail (fun w hw => singleton w (by simp [hw]))]

private theorem anchor_split (g : Graph V A) (move : V → A → Prop) (av s : List V)
    (valid : Valid g move av) (sub : s.Sublist av) (nd : s.Nodup) (ok : relaxed g av s) (a : A) :
    (if hit g s a then 1 else 0) = number (fun v => move v a) s +
      (if hit (absorb g move) s a then 1 else 0) := by
  by_cases ex : ∃ v ∈ s, move v a
  · obtain ⟨v,hv,yes⟩ := ex
    have touch := valid.touched v (sub.mem hv) a yes
    have only (w) (hw : w ∈ s) (ht : g.touches w a) : w = v := by
      by_contra ne
      exact ok.1 v hv w hw (valid.exclusive v (sub.mem hv) w (sub.mem hw) (Ne.symm ne) a yes ht)
    have one := num_unique (fun w => move w a) s nd hv (fun w hw =>
      ⟨fun h => only w hw (valid.touched w (sub.mem hw) a h),fun eq => eq ▸ yes⟩)
    have gone : ¬hit (absorb g move) s a := by
      rintro ⟨w,hw,near,nmov⟩
      exact nmov (only w hw near ▸ yes)
    simp [one,gone,show hit g s a from ⟨v,hv,touch⟩]
  · have zero := num_none (fun w => move w a) s (fun w hw h => ex ⟨w,hw,h⟩)
    have iff : hit (absorb g move) s a ↔ hit g s a :=
      ⟨fun ⟨w,hw,h,_⟩ => ⟨w,hw,h⟩,fun ⟨w,hw,h⟩ => ⟨w,hw,h,fun m => ex ⟨w,hw,m⟩⟩⟩
    simp [zero,iff]

private theorem add_counts (move : V → A → Prop) (s : List V) (a : A) (as : List A) :
    (s.map (fun v => number (move v) (a::as))).sum =
      number (fun v => move v a) s + (s.map (fun v => number (move v) as)).sum := by
  induction s with
  | nil => rfl
  | cons v s ih =>
    simp only [List.map_cons,List.sum_cons,number] at *
    omega

private theorem sum_zero (s : List V) : (s.map (fun _ => (0:Nat))).sum = 0 := by
  induction s <;> simp_all

private theorem anchor_total (g : Graph V A) (move : V → A → Prop) (av s : List V)
    (valid : Valid g move av) (sub : s.Sublist av) (nd : s.Nodup) (ok : relaxed g av s) (zs : List A) :
    number (hit g s) zs = (s.map (fun v => number (move v) zs)).sum +
      number (hit (absorb g move) s) zs := by
  induction zs with
  | nil => simpa [number] using (sum_zero s).symm
  | cons z zs ih =>
    rw [add_counts]
    change (if hit g s z then 1 else 0)+number (hit g s) zs =
      _+((if hit (absorb g move) s z then 1 else 0)+_)
    rw [anchor_split g move av s valid sub nd ok z,ih]
    omega

/-- For every actually admissible selection the two exponents coincide. -/
theorem admissible_cost (g : Graph V A) (move : V → A → Prop) (av s : List V)
    (valid : Valid g move av) (sub : s.Sublist av) (nd : s.Nodup) (ok : relaxed g av s) :
    cost g s = cost (absorb g move) s := by
  have totals := anchor_total g move av s valid sub nd ok g.anchors
  have add : (s.map (absorb g move).raw).sum =
      (s.map g.raw).sum + (s.map (fun v => number (move v) g.anchors)).sum := by
    clear totals valid sub nd ok
    induction s with
    | nil => rfl
    | cons v s ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [ih]
      change (g.raw v + number (move v) g.anchors) + _ = _
      omega
  unfold cost
  rw [add,totals]; change _ = _ + number (hit (absorb g move) s) g.anchors; omega

/-- All subprefixes of a valid arena still meet the exclusivity requirement. -/
theorem Valid.restrict {g : Graph V A} {move : V → A → Prop} {av : List V}
    (h : Valid g move av) {xs : List V} (sub : xs.Sublist av) : Valid g move xs :=
  ⟨fun v hv => h.touched v (sub.mem hv),
   fun v hv u hu => h.exclusive v (sub.mem hv) u (sub.mem hu)⟩

/-- Equality on every common binary scale, even when the two whole-prefix
denominators differ. Root activation and both kinds of conflict are unchanged. -/
theorem mass_eq (g : Graph V A) (move : V → A → Prop) (av : List V)
    (valid : Valid g move av) (nd : av.Nodup) (B : Nat) :
    mass g B av = mass (absorb g move) B av := by
  unfold mass
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  have sub := sublist_of_choice hs
  by_cases ok : relaxed g av s
  · have ok' : relaxed (absorb g move) av s := ok
    simp only [term,if_pos ok,if_pos ok',admissible_cost g move av s valid sub (sub.nodup nd) ok]
  · have ok' : ¬ relaxed (absorb g move) av s := ok
    simp only [term,if_neg ok,if_neg ok']

section geometry

def containedAt (p z : P × Interval) : Prop := p.1=z.1 ∧ KS.Absorption.contains p.2 z.2

private theorem inside_meets {x a : P × Interval} (h : containedAt x a) : locatedMeet x a := by
  obtain ⟨eq,le,ge⟩ := h
  exact ⟨eq, by have ordered := a.2.ordered; unfold meet; omega⟩

private theorem share_meets {x y a : P × Interval} (inside : containedAt x a) (other : locatedMeet y a) :
    locatedMeet x y := by
  obtain ⟨eq,le,ge⟩ := inside
  obtain ⟨eq',left,right⟩ := other
  exact ⟨eq.trans eq'.symm, by unfold meet; omega⟩

/-- Geometry gives exclusivity: a vertex containing a shared anchor meets
every other touching vertex on the same component. -/
theorem valid_intervals (g : Graph V A) (p : V → P × Interval) (z : A → P × Interval) (av : List V)
    (rep : ∀ v ∈ av, ∀ a, g.touches v a ↔ locatedMeet (p v) (z a))
    (conflict : ∀ i ∈ av, ∀ j ∈ av, i ≠ j → locatedMeet (p i) (p j) → g.rules.conflict i j) :
    Valid g (fun v a => containedAt (p v) (z a)) av := by
  refine ⟨fun v hv a h => (rep _ hv _).mpr (inside_meets h),?_⟩
  intro v hv u hu ne a h ht
  exact conflict v hv u hu ne (share_meets h ((rep _ hu _).mp ht))

/-- Only positive positions absorb, and only actual anchor occurrences count. -/
def containedIn (g : Graph V A) (p : V → P × Interval) (z : A → P × Interval)
    (u : List V) (v : V) (a : A) : Prop :=
  v ∈ u ∧ a ∈ g.anchors ∧ containedAt (p v) (z a)

private theorem number_zero_at {f : A → Prop} {as : List A} (zero : number f as=0)
    {a : A} (mem : a ∈ as) : ¬f a := by
  induction as with
  | nil => contradiction
  | cons b bs ih =>
    change (if f b then 1 else 0) + number f bs = 0 at zero
    rcases List.mem_cons.mp mem with rfl | h
    · intro yes; simp [yes] at zero
    · exact ih (by omega) h

private theorem residual_no_touches (g : Graph V A) (rs : List V) (zero : cost g rs=0)
    {v : V} (hv : v∈rs) {a : A} (ha : a∈g.anchors) : ¬g.touches v a := by
  unfold cost at zero
  exact fun t => number_zero_at (f:=hit g rs) (by omega) ha ⟨v,hv,t⟩

/-- Absorption at listed positive vertices preserves the entire residual cost.
This does not require the residual vertices themselves to be mutually compatible. -/
theorem residual_cost (g : Graph V A) (p : V → P × Interval) (z : A → P × Interval)
    (u rs : List V) (disjoint : ∀ v ∈ rs, v ∉ u) :
    cost (absorb g (containedIn g p z u)) rs = cost g rs := by
  have rawEq : rs.map (absorb g (containedIn g p z u)).raw = rs.map g.raw := by
    apply List.map_congr_left
    intro v hv
    change g.raw v + number _ _ = g.raw v
    rw [num_none _ _ (fun a _ h => disjoint v hv h.1),Nat.add_zero]
  have hitEq : hit (absorb g (containedIn g p z u)) rs = hit g rs := by
    funext a
    apply propext
    exact ⟨fun ⟨v,hv,t,_⟩ => ⟨v,hv,t⟩,
      fun ⟨v,hv,t⟩ => ⟨v,hv,t,fun h => disjoint v hv h.1⟩⟩
  unfold cost
  rw [rawEq,hitEq]
  rfl

theorem residual_zero (g : Graph V A) (p : V → P × Interval) (z : A → P × Interval)
    (u rs : List V) (disjoint : ∀ v ∈ rs, v ∉ u) (zero : cost g rs = 0) :
    cost (absorb g (containedIn g p z u)) rs = 0 :=
  (residual_cost g p z u rs disjoint).trans zero

theorem valid_arena (g : Graph V A) (p : V → P × Interval) (z : A → P × Interval) (u rs : List V)
    (zero : cost g rs=0)
    (rep : ∀ v ∈ u, ∀ a ∈ g.anchors, g.touches v a ↔ locatedMeet (p v) (z a))
    (conflict : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → locatedMeet (p i) (p j) → g.rules.conflict i j) :
    Valid g (containedIn g p z u) (u++rs) := by
  refine ⟨fun v _ a h => (rep v h.1 a h.2.1).mpr (inside_meets h.2.2),?_⟩
  intro v _ w hw ne a h t
  rcases List.mem_append.mp hw with hw | hw
  · exact conflict _ h.1 _ hw ne (share_meets h.2.2 ((rep _ hw a h.2.1).mp t))
  · exact (residual_no_touches g rs zero hw h.2.1 t).elim

private def onPath (x : P × Interval) (z : A → P × Interval) (as : List A) : List Interval :=
  (as.filter (fun a => decide (x.1=(z a).1))).map (fun a => (z a).2)

private theorem projected_number (x : P × Interval) (z : A → P × Interval) (as : List A)
    (q : A → Prop) (f : Interval → Prop)
    (equiv : ∀ a ∈ as, q a ↔ x.1=(z a).1 ∧ f (z a).2) :
    number q as = KS.Absorption.tally f (onPath x z as) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have ih' := ih (fun b hb => equiv _ (by simp [hb]))
    have e := equiv a (by simp)
    by_cases same : x.1=(z a).1
    · by_cases good : f (z a).2
      · simp [number,e.mpr ⟨same,good⟩,onPath,same,KS.Absorption.tally,KS.Absorption.sumL,
          KS.Absorption.oneIf,good] at ih' ⊢
        exact ih'
      · have no : ¬q a := fun yes => good (e.mp yes).2
        simp [number,no,onPath,same,KS.Absorption.tally,KS.Absorption.sumL,KS.Absorption.oneIf,good] at ih' ⊢
        exact ih'
    · have no : ¬q a := fun yes => same (e.mp yes).1
      simpa [number,no,onPath,same] using ih'

private theorem onPath_disjoint (x : P × Interval) (z : A → P × Interval) (as : List A)
    (d : as.Pairwise (fun a b => ¬locatedMeet (z a) (z b))) :
    (onPath x z as).Pairwise (fun a b => ¬meet a b) := by
  induction as with
  | nil => simp [onPath]
  | cons a as ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp d
    by_cases same : x.1=(z a).1
    · simp only [onPath,List.filter_cons,same,decide_true,↓reduceIte,List.map_cons,List.pairwise_cons]
      refine ⟨?_,by simpa only [onPath,same] using ih rest⟩
      intro i hi close
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
      obtain ⟨old,other⟩ := List.mem_filter.mp hb
      exact first b old ⟨of_decide_eq_true other,close⟩
    · simpa [onPath,same] using ih rest

/-- After absorption every positive has at most two remaining anchor neighbors
even with several pieces using overlapping numerical coordinates. -/
theorem at_most_two (g : Graph V A) (p : V → P × Interval) (z : A → P × Interval)
    (u : List V) {v : V} (hv : v∈u)
    (disjoint : g.anchors.Pairwise (fun a b => ¬locatedMeet (z a) (z b)))
    (rep : ∀ a ∈ g.anchors, g.touches v a ↔ locatedMeet (p v) (z a)) :
    number ((absorb g (containedIn g p z u)).touches v) g.anchors ≤ 2 := by
  apply le_trans (le_of_eq (projected_number (p v) z g.anchors _
    (KS.Absorption.stays (p v).2) (fun a ha => ?_)))
    (KS.Absorption.at_most_two_remain _ _ (onPath_disjoint _ _ _ disjoint))
  change g.touches v a ∧ ¬containedIn g p z u v a ↔ _
  rw [rep _ ha]
  simp only [containedIn,containedAt,hv,ha,true_and,locatedMeet,KS.Absorption.stays]
  tauto

theorem positive_after (g : Graph V A) (p : V → P × Interval) (z : A → P × Interval)
    (u : List V) {v : V} (hv : v∈u)
    (disjoint : g.anchors.Pairwise (fun a b => ¬locatedMeet (z a) (z b)))
    (rep : ∀ a ∈ g.anchors, g.touches v a ↔ locatedMeet (p v) (z a))
    (three : g.raw v=0 → 3 ≤ number (g.touches v) g.anchors) :
    0 < (absorb g (containedIn g p z u)).raw v := by
  change 0 < g.raw v + number _ _
  by_cases zero : g.raw v = 0
  · have old := projected_number (p v) z g.anchors (g.touches v) (meet (p v).2) rep
    have gainEq := projected_number (p v) z g.anchors (containedIn g p z u v)
      (KS.Absorption.contains (p v).2) (fun a ha => by simp [containedIn,containedAt,hv,ha])
    have gain := KS.Absorption.raises_zero_of_three _ _ (onPath_disjoint _ _ _ disjoint)
      (old ▸ three zero)
    omega
  · omega
end geometry

theorem tight_scaled (g : Graph V A) (move : V → A → Prop) (av : List V)
    (valid : Valid g move av) (nd : av.Nodup) :
    tightMass g av * 2^(cost (absorb g move) av) =
      tightMass (absorb g move) av * 2^(cost g av) := by
  let g' := absorb g move
  have e := mass_eq g move av valid nd (cost g av + cost g' av)
  rw [mass_scale g av _ (Nat.le_refl _),Nat.add_comm (cost g av),mass_scale g' av _ (Nat.le_refl _)] at e
  exact e

theorem population_eq (g : Graph V A) (move : V → A → Prop) (av : List V)
    (valid : Valid g move av) (nd : av.Nodup) :
    KS.Propagation.population (tightMass g av) = KS.Propagation.population (tightMass (absorb g move) av) := by
  have e := congrArg KS.Propagation.population (tight_scaled g move av valid nd)
  simpa only [Nat.mul_comm (tightMass g av),Nat.mul_comm (tightMass (absorb g move) av),KS.Propagation.population_scale] using e

theorem crosses_iff (g : Graph V A) (move : V → A → Prop) (av : List V)
    (valid : Valid g move av) (nd : av.Nodup) (C : Nat) :
    2^(C+cost g av) ≤ tightMass g av ↔
    2^(C+cost (absorb g move) av) ≤ tightMass (absorb g move) av := by
  let g' := absorb g move
  have e := tight_scaled g move av valid nd
  simp only [Nat.pow_add]
  constructor
  · intro le
    have h := Nat.mul_le_mul_right (2^(cost g' av)) le
    rw [e] at h
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (cost g av))
    simpa [g',Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
  · intro le
    have h := Nat.mul_le_mul_right (2^(cost g av)) le
    rw [←e] at h
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (cost g' av))
    simpa [g',Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

theorem proper_iff (g : Graph V A) (move : V → A → Prop) (av : List V)
    (valid : Valid g move av) (nd : av.Nodup) (C : Nat) :
    tightMass g av < 2^(C+cost g av) ↔ tightMass (absorb g move) av < 2^(C+cost (absorb g move) av) := by
  simpa only [not_le] using not_congr (crosses_iff g move av valid nd C)

end
end KS.AbsorbedMass
