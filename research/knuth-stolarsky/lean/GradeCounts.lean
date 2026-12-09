import Grades

/-! # Necessary low-grade counts prior to containment absorption

Equation (3) in the interval argument. The degree here counts all incident
anchors, before any bound of two on the remaining incidences is available.
The extra hypothesis on zero-weight positions is the conclusion of the
smallest maximizing deletion: each of its vertices touches at least three
anchors. It is essential for the sharper grade-one factor. -/
namespace KS.GradeCounts
open KS.PrefixMass KS.GraphRank KS.Propagation
noncomputable section
open Classical

def degree (g : Graph V A) (v : V) := number (g.touches v) g.anchors

def gradeFactor (j : Nat) := if j = 1 then 6 else 2^(j+2)

private theorem one_factor {w d j : Nat} (positive : 0 < j)
    (zero : w=0 → 3 ≤ d) (low : w + (d-1) ≤ j) :
    2^d * (2^w+1) ≤ gradeFactor j := by
  by_cases one : j = 1
  · subst j
    have hw : w = 1 := by by_cases h : w=0 <;> simp_all <;> omega
    have hd : d = 0 ∨ d = 1 := by omega
    rcases hd with rfl | rfl <;> simp [gradeFactor, hw]
  · have exp : d+w+1 ≤ j+2 := by omega
    have pos : 0 < 2^w := Nat.two_pow_pos _
    have mul := Nat.mul_le_mul_left (2^d) (show 2^w+1 ≤ 2^w*2 by omega)
    simp only [gradeFactor,one,if_false]
    exact Nat.le_trans mul (by simpa [Nat.pow_add,Nat.mul_assoc] using
      (Nat.pow_le_pow_right (n:=2) (by decide) exp))

private theorem touched_cons (g : Graph V A) (v : V) (vs : List V) :
    touched g (v::vs) ≤ degree g v + touched g vs := by
  have general (anchors : List A) :
      number (hit g (v::vs)) anchors ≤ number (g.touches v) anchors + number (hit g vs) anchors := by
    induction anchors with
    | nil => simp [number]
    | cons a as ih =>
      have h : hit g (v::vs) a ↔ g.touches v a ∨ hit g vs a := by simp [hit]
      simp only [number,h]
      by_cases i : g.touches v a <;> by_cases j : hit g vs a <;> simp [i,j] <;> omega
  exact general _

theorem light_factors (g : Graph V A) (vs : List V) {j : Nat} (hj : 0 < j)
    (zero : ∀ v ∈ vs, g.raw v=0 → 3 ≤ degree g v)
    (low : ∀ v ∈ vs, KS.Grades.grade g v ≤ j) :
    2^(touched g vs) * (vs.map (fun v => 2^g.raw v+1)).prod ≤ (gradeFactor j)^vs.length := by
  induction vs with
  | nil =>
    have z (as : List A) : number (hit g []) as = 0 := by
      induction as <;> simp_all [number,hit]
    simp [touched,z]
  | cons v vs ih =>
    have first := one_factor hj (zero v (by simp)) (low v (by simp))
    have tail := ih (fun u hu => zero u (by simp [hu])) (fun u hu => low u (by simp [hu]))
    have power := Nat.pow_le_pow_right (n:=2) (by decide) (touched_cons g v vs)
    have m := Nat.mul_le_mul_right ((2^g.raw v+1)*(vs.map (fun u => 2^g.raw u+1)).prod) power
    rw [Nat.pow_add] at m
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.pow_succ]
    apply Nat.le_trans m
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul first tail

private theorem log_mono_add (a b : Nat) (h : a ≤ b) : (a+1).log2 ≤ (b+1).log2 :=
  (Nat.le_log2 (by omega)).2 (Nat.le_trans (Nat.log2_self_le (n:=a+1) (by omega)) (by omega))

/-- For every splitting of the positive positions into low grades and
outside choices, a violating endpoint must pass the manuscript's strict
low-grade test. Exponents stay nonnegative by clearing the factor 2^C. -/
theorem grade_test (g : Graph V A) (outside light rs : List V)
    {H C j : Nat} (hj : 0 < j) (hz : cost g rs=0) (cap : residualCount g rs ≤ H)
    (zero : ∀ v ∈ light, g.raw v=0 → 3 ≤ degree g v)
    (low : ∀ v ∈ light, KS.Grades.grade g v ≤ j)
    (viol : 2^(outside.length+light.length+rs.length) <
      population (tightMass g (outside++(light++rs))) * 2^C) :
    2^(rs.length+light.length) < (H * (gradeFactor j)^light.length + 1).log2 * 2^C := by
  have ok := (KS.Scalar.enoughOnes_spec _ _ _ _).1 (enoughOnes_of_violation g outside light rs hz cap viol)
  simp only [KS.Scalar.pow2, Nat.shiftLeft_eq,Nat.one_mul] at ok
  have m := Nat.mul_le_mul_left H (light_factors g light hj zero low)
  rw [← Nat.mul_assoc] at m
  exact Nat.lt_of_lt_of_le ok (Nat.mul_le_mul_right (2^C) (log_mono_add _ _ m))

private theorem sum_perm (w : X → Nat) {a b : List X} (h : a.Perm b) :
    (a.map w).sum = (b.map w).sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp [Nat.add_left_comm]
  | trans _ _ a b => exact a.trans b

theorem cost_perm (g : Graph V A) {s t : List V} (h : s.Perm t) :
    cost g s = cost g t := by
  have hh : hit g s = hit g t := by
    funext a; apply propext
    exact ⟨fun ⟨v,hv,m⟩ => ⟨v,h.mem_iff.mp hv,m⟩, fun ⟨v,hv,m⟩ => ⟨v,h.mem_iff.mpr hv,m⟩⟩
  simp only [cost,hh,sum_perm g.raw h]

private theorem perm_relaxed (g : Graph V A) {av av' s t : List V}
    (h : av.Perm av') (q : s.Perm t) : relaxed g av s ↔ relaxed g av' t := by
  constructor
  · intro ⟨conf,req⟩
    exact ⟨fun i hi j hj => conf i (q.mem_iff.mpr hi) j (q.mem_iff.mpr hj),
      fun i hi j hj edge => q.mem_iff.mp (req i (q.mem_iff.mpr hi) j (h.mem_iff.mpr hj) edge)⟩
  · intro ⟨conf,req⟩
    exact ⟨fun i hi j hj => conf i (q.mem_iff.mp hi) j (q.mem_iff.mp hj),
      fun i hi j hj edge => q.mem_iff.mpr (req i (q.mem_iff.mp hi) j (h.mem_iff.mp hj) edge)⟩

private def selectSum (l : List V) (f : List V → Nat) := ((choices l).map f).sum

private theorem select_cons (a : V) (vs : List V) (f : List V → Nat) :
    selectSum (a::vs) f = selectSum vs f + selectSum vs (fun s => f (a::s)) := by
  simp [selectSum,choices,List.map_append,List.sum_append,List.map_map,Function.comp_def]

private theorem select_perm {u v : List V} (q : u.Perm v) (f : List V → Nat)
    (inv : ∀ {s t}, s.Perm t → f s = f t) : selectSum u f = selectSum v f := by
  induction q generalizing f with
  | nil => rfl
  | cons a h ih =>
    rw [select_cons,select_cons,ih f inv,ih (fun s => f (a::s)) (fun p => inv (p.cons a))]
  | swap a b vs =>
    have same : (fun s => f (b::a::s)) = (fun s => f (a::b::s)) :=
      funext (fun s => inv (List.Perm.swap _ _ _))
    simp only [select_cons,same]
    omega
  | trans _ _ a b => exact (a f inv).trans (b f inv)

/-- In particular the binade and the population on which pruning depends do
not change when reordering the available positions. May be used with roots
and their children: the available set, and hence every prerequisite, is held fixed. -/
theorem tightMass_perm (g : Graph V A) {u v : List V} (q : u.Perm v) :
    tightMass g u = tightMass g v := by
  change selectSum u (term g (cost g u) u) = selectSum v (term g (cost g v) v)
  have same : term g (cost g u) u = term g (cost g v) v := by
    funext s
    rw [cost_perm g q]
    simp only [term,perm_relaxed g q (List.Perm.refl s)]
  rw [same]
  apply select_perm q
  intro s t h
  simp only [term,perm_relaxed g (List.Perm.refl v) h,cost_perm g h]

/-- Equation (3) for all numbers of chosen low-grade positions *of one
fixed graph*. Select an arbitrary-sized sublist of the low grades and
permute it to the conditional block. Both zero multiplicities and empty
light lists are included. -/
theorem all_grade_counts (g : Graph V A) (u rs : List V) {H C : Nat}
    (hz : cost g rs = 0) (cap : residualCount g rs ≤ H)
    (zero : ∀ v ∈ u, g.raw v = 0 → 3 ≤ degree g v)
    (viol : 2^(u.length+rs.length) < population (tightMass g (u++rs))*2^C)
    (j : Nat) (hj : 0 < j) (n : Nat)
    (hn : n ≤ ((u.map (KS.Grades.grade g)).filter (· ≤ j)).length) :
    2^(rs.length+n) < (H*gradeFactor j^n+1).log2 * 2^C := by
  let eligible := u.filter (fun v => decide (KS.Grades.grade g v ≤ j))
  let light := eligible.take n
  have hlen : n ≤ eligible.length := by
    simpa only [List.filter_map,Function.comp_def,List.length_map,eligible] using hn
  have size : light.length = n := by simp [light, Nat.min_eq_left hlen]
  have sub : light.Sublist u := (List.take_sublist n eligible).trans List.filter_sublist
  obtain ⟨outside,p⟩ := sub.exists_perm_append
  have order : u.Perm (outside++light) := p.trans List.perm_append_comm
  have same := tightMass_perm g (order.append_right rs)
  have lens : u.length = outside.length + light.length := by simpa using order.length_eq
  rw [same,lens,List.append_assoc] at viol
  have low (v) (hv : v ∈ light) : KS.Grades.grade g v ≤ j :=
    of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hv : v ∈ eligible)).2
  simpa [size] using grade_test g outside light rs hj hz cap (fun v h => zero v (sub.mem h)) low viol

/-- Zero chosen vertices give the exact initial cut of Scalar.candidate. -/
theorem empty_grade_test (g : Graph V A) (u rs : List V) {H C : Nat}
    (hz : cost g rs = 0) (cap : residualCount g rs ≤ H)
    (zero : ∀ v ∈ u, g.raw v = 0 → 3 ≤ degree g v)
    (viol : 2^(u.length+rs.length) < population (tightMass g (u++rs))*2^C) :
    2^rs.length < (H+1).log2 <<< C := by
  have b := all_grade_counts g u rs hz cap zero viol 1 (by decide) 0 (by omega)
  simpa [Nat.shiftLeft_eq] using b

/-- Matches the executable successive grade-count test. Only its positive
count branch uses the exact logarithm of a shifted integer plus one. -/
theorem executable_grade_test (g : Graph V A) (u rs : List V) {H C : Nat}
    (hz : cost g rs = 0) (cap : residualCount g rs ≤ H)
    (zero : ∀ v ∈ u, g.raw v = 0 → 3 ≤ degree g v)
    (viol : 2^(u.length+rs.length) < population (tightMass g (u++rs))*2^C)
    {j n : Nat} (hj : 0 < j) (hn : 0 < n)
    (count : n ≤ ((u.map (KS.Grades.grade g)).filter (· ≤ j)).length) :
    2^(rs.length+n) < (if j=1 then (H*6^n+1).log2 else H.log2+(j+2)*n) <<< C := by
  have h := all_grade_counts g u rs hz cap zero viol j hj n count
  have hp : H ≠ 0 := by
    intro bad
    rw [bad] at h; simp [show Nat.log2 1 = 0 by decide] at h
  by_cases one : j=1
  · simpa [one,gradeFactor,Nat.shiftLeft_eq] using h
  · have pos : 0 < (j+2)*n := Nat.mul_pos (by omega) hn
    have logeq := KS.Scalar.log2ShiftAddOne H ((j+2)*n) hp pos
    rw [Nat.shiftLeft_eq] at logeq
    simpa only [gradeFactor,one,if_false,←Nat.pow_mul,logeq,Nat.shiftLeft_eq] using h
end
end KS.GradeCounts
