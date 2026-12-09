import LayoutRows

/-! At either extremal residual count, blocking a single residual vertex
removes at least three independent selections. Only cardinalities and
ordinary conflicts enter the proof. -/
namespace KS.LayoutExtremal
open KS.PrefixMass KS.LayoutTerms KS.LayoutMass
noncomputable section
open Classical

private def count (vs : List V) (p : List V → Prop) : Nat :=
  ((choices vs).filter (fun s => decide (p s))).length

private theorem cons_count (x : V) (vs : List V) (p : List V → Prop) :
    count (x::vs) p = count vs p + count vs (fun s => p (x::s)) := by
  simp [count,choices,List.filter_map,Function.comp_def]

private theorem count_ext (xs : List V) {p q : List V → Prop}
    (eq : ∀ s∈choices xs, p s ↔ q s) : count xs p=count xs q := by
  apply congrArg List.length
  exact List.filter_congr (fun s hs => by simp [eq s hs])

private theorem count_perm (p : List V → Prop) {u v : List V} (pm : u.Perm v)
    (inv : ∀ {s t : List V}, s.Perm t → (p s ↔ p t)) : count u p=count v p := by
  induction pm generalizing p with
  | nil => rfl
  | cons x h ih =>
    rw [cons_count,cons_count,ih p inv,ih (fun s => p (x::s)) (fun q => inv (q.cons x))]
  | swap x y vs =>
    simp only [cons_count]
    have eq := count_ext vs (p:=fun s => p (y::x::s)) (q:=fun s => p (x::y::s))
      (fun s _ => inv (List.Perm.swap ..))
    omega
  | trans _ _ a b => exact (a p inv).trans (b p inv)

private theorem choices_length (vs : List V) : (choices vs).length = 2^vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [choices,ih,Nat.pow_succ]; omega

private theorem count_cap (vs : List V) (p : List V → Prop) : count vs p ≤ 2^vs.length := by
  rw [←choices_length]; exact List.length_filter_le ..

private theorem count_zero (vs : List V) (p : List V → Prop) (bad : ∀ s, ¬p s) :
    count vs p=0 := by simp [count,bad]

private theorem independent_perm (g : Graph V A) {s t : List V} (pm : s.Perm t) :
    Independent g s ↔ Independent g t := by
  constructor
  · exact fun h x hx y hy => h x (pm.mem_iff.mpr hx) y (pm.mem_iff.mpr hy)
  · exact fun h x hx y hy => h x (pm.mem_iff.mp hx) y (pm.mem_iff.mp hy)

private theorem compat_perm (g : Graph V A) (v : V) {s t : List V} (pm : s.Perm t) :
    Compatible g [v] s ↔ Compatible g [v] t := by
  constructor
  · exact fun h x hx y hy => h x hx y (pm.mem_iff.mpr hy)
  · exact fun h x hx y hy => h x hx y (pm.mem_iff.mp hy)

private theorem count_compatible (g : Graph V A) (rs : List V) (v : V) :
    compatibleCount g rs [v] = count rs (fun s => Independent g s ∧ Compatible g [v] s) := by
  unfold compatibleCount families count
  rw [List.filter_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro s _
  apply Bool.eq_iff_iff.mpr
  simp [and_comm]

/-- At most three out of four choices at a pair can survive when selecting
the two together is forbidden, independently of the rest of the choices. -/
private theorem pair_cap (a b : V) (tail : List V) (p : List V → Prop)
    (bad : ∀ s, ¬p (a::b::s)) :
    count (a::b::tail) p ≤ 3*2^tail.length := by
  simp only [cons_count]
  have zero := count_zero tail (fun s => p (a::b::s)) bad
  have h0 := count_cap tail p
  have h1 := count_cap tail (fun s => p (a::s))
  have h2 := count_cap tail (fun s => p (b::s))
  omega

/-- If all neighbours were incident with the blocked vertex, deleting it
would leave more independent selections than the assumed total. Hence there
is a residual edge wholly outside it. -/
private theorem disjoint_edge (g : Graph V A) (x : V) (ys : List V)
    (less : count (x::ys) (Independent g) < 2^ys.length) :
    ∃ a ∈ ys, ∃ b ∈ ys, g.rules.conflict a b := by
  apply Classical.byContradiction
  intro no
  have every : ∀ s∈choices ys, Independent g s := by
    intro s hs a ha b hb near
    have sub := sublist_of_choice hs
    exact no ⟨a,sub.mem ha,b,sub.mem hb,near⟩
  have eq := count_ext ys (q:=fun _ => True) (fun s hs => iff_true_intro (every s hs))
  have all : count ys (fun _ => True) = 2^ys.length := by
    unfold count
    rw [List.filter_eq_self.mpr (by simp)]
    exact choices_length ys
  rw [all] at eq
  rw [cons_count] at less
  change count ys (Independent g) = 2^ys.length at eq
  omega

/-- Blocking a set of zero vertices through one positive either excludes
none or at least three independent sets on each of the two exceptional rows. -/
theorem extremal_loss (g : Graph V A) (rs : List V) (v : V)
    (size : (rs.length=5 ∧ (families g rs).length=15) ∨
      (rs.length=6 ∧ (families g rs).length=27)) :
    (families g rs).length-compatibleCount g rs [v]=0 ∨
      3 ≤ (families g rs).length-compatibleCount g rs [v] := by
  by_cases blocked : ∃ x∈rs, g.rules.conflict v x
  · obtain ⟨x,hx,vx⟩ := blocked
    obtain ⟨xs,ys,split⟩ := List.append_of_mem hx
    let without := xs++ys
    have pm : rs.Perm (x::without) := by rw [split]; exact List.perm_middle
    have len := pm.length_eq
    simp only [List.length_cons] at len
    have full : count (x::without) (Independent g) = (families g rs).length :=
      (count_perm (Independent g) pm (independent_perm g)).symm
    have small : count (x::without) (Independent g) < 2^without.length := by
      rcases size with ⟨n,m⟩ | ⟨n,m⟩
      · have : without.length = 4 := by omega
        rw [this]; omega
      · have : without.length = 5 := by omega
        rw [this]; omega
    obtain ⟨a,ha,b,hb,ab⟩ := disjoint_edge g x without small
    have ne : b≠a := fun h => g.rules.irreflexive a (h ▸ ab)
    obtain ⟨ps,qs,splitA⟩ := List.append_of_mem ha
    let rest := ps++qs
    have ma : without.Perm (a::rest) := by rw [splitA]; exact List.perm_middle
    have hb' := (List.mem_cons.mp (ma.mem_iff.mp hb)).resolve_left ne
    obtain ⟨ls,ts,splitB⟩ := List.append_of_mem hb'
    let tail := ls++ts
    have mb : rest.Perm (b::tail) := by rw [splitB]; exact List.perm_middle
    have order := pm.trans ((ma.trans (mb.cons a)).cons x)
    let ok := fun s => Independent g s ∧ Compatible g [v] s
    have eq := (count_compatible g rs v).trans (count_perm ok order
      (fun h => and_congr (independent_perm g h) (compat_perm g v h)))
    rw [cons_count] at eq
    have zero := count_zero (a::b::tail) (fun s => ok (x::s))
      (fun s h => h.2 v (by simp) x (by simp) vx)
    have bound := pair_cap a b tail ok (fun s h => h.1 a (by simp) b (by simp) ab)
    have ll := order.length_eq
    simp only [List.length_cons] at ll
    right
    rcases size with ⟨n,m⟩ | ⟨n,m⟩
    · have : tail.length = 2 := by omega
      rw [this] at bound; omega
    · have : tail.length = 3 := by omega
      rw [this] at bound; omega
  · left
    have all : ∀ s∈families g rs, Compatible g [v] s := by
      intro s hs a ha b hb near
      have eq : a=v := by simpa using ha
      exact blocked ⟨b,(sublist_of_choice (List.mem_filter.mp hs).1).mem hb,eq ▸ near⟩
    have same : (families g rs).filter (fun s => decide (Compatible g [v] s)) = families g rs :=
      List.filter_eq_self.mpr (fun s hs => decide_eq_true (all s hs))
    simp [compatibleCount,same]

/-- Transfer the cardinality argument to the literal singleton row test. -/
theorem eligible (g : Graph V A) (rs light : List V) (t : KS.Marked.Trace) (rows : List Nat)
    (rlen : t.residual=rs.length) (llen : t.light.length=light.length)
    (size : rows.length=(families g rs).length)
    (single : ∀ i (hi : i < light.length),
      KS.Layouts.allowed rows (1 <<< i) = compatibleCount g rs [light[i]]) :
    KS.Layouts.extremalOK t rows=true := by
  unfold KS.Layouts.extremalOK
  by_cases ex : KS.Layouts.extremal t.residual rows.length=true
  · apply Bool.or_eq_true_iff.mpr
    right
    apply List.all_eq_true.mpr
    intro i hi
    have fit : i < light.length := llen ▸ List.mem_range.mp hi
    have val := extremal_loss g rs light[i] (by simpa [KS.Layouts.extremal,rlen,size] using ex)
    simpa [size,single i fit] using val
  · simp [Bool.eq_false_iff.mpr ex]

/-- Any permutation of the actual residual rows passes, including the
sorted list with its distinguished zero placed first. -/
theorem actual_rows_eligible (g : Graph V A) (light rs : List V) (t : KS.Marked.Trace)
    (actual : List Nat) (perm : actual.Perm (KS.LayoutRows.rows g light rs))
    (rlen : t.residual=rs.length) (llen : t.light.length=light.length) :
    KS.Layouts.extremalOK t actual=true := by
  apply eligible g rs light t actual rlen llen
  · simpa only [KS.LayoutRows.rows,List.length_map] using perm.length_eq
  · exact fun i h => KS.LayoutRows.singleton_allowed g light rs i h actual perm

end
end KS.LayoutExtremal
