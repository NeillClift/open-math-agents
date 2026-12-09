import MarkedLayoutStep
import LayoutVerdict

/-! Two proper-prefix obstructions for active marked traces. -/
namespace KS.MarkedPrefixCases
open KS.PrefixMass KS.LayoutTerms KS.LayoutMass KS.MarkedLayoutStep
noncomputable section
open Classical

private theorem zero_cost (g : Graph V A) : cost g [] = 0 := by
  have zero (xs : List A) : number (hit g []) xs = 0 := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [number,hit,ih] at *
  simpa [cost] using zero g.anchors

private theorem empty_valid (g : Graph V A) (av : List V) : relaxed g av [] := by
  simp [relaxed]

private theorem self_valid (g : Graph V A) (av : List V) (x : V)
    (self : ∀ y ∈ av, g.rules.requires x y → y=x) : relaxed g av [x] := by
  simpa [relaxed,g.rules.irreflexive] using self

private theorem light_units (e w : Nat) (he : 1 ≤ e) (hw : w ≤ 1) :
    2^(e-1) ≤ 2^(e-w) := Nat.pow_le_pow_right (by decide) (by omega)

/-- With no residuals, two independently admissible singletons of cost at
most one reach binade two before their shared prerequisite root arrives.
The two positive positions can conflict with one another. -/
theorem two_singletons (g : Graph V A) (x y : V) (e : Nat) (he : 1 ≤ e)
    (xy : ¬g.rules.requires x y) (yx : ¬g.rules.requires y x)
    (cx : cost g [x] ≤ 1) (cy : cost g [y] ≤ 1) :
    2 * 2^e ≤ mass g e [x,y] := by
  have goodx : relaxed g [x,y] [x] := self_valid g _ _ (by simp [xy])
  have goody : relaxed g [x,y] [y] := self_valid g _ _ (by simp [yx])
  have hpow : 2^(e-1) * 2 = 2^e := by rw [←Nat.pow_succ]; congr 1; omega
  have hx := light_units e _ he cx
  have hy := light_units e _ he cy
  simp only [mass,choices,List.map_nil,List.map_cons,List.nil_append,List.cons_append,
    List.sum_cons,List.sum_nil]
  simp only [term,empty_valid,goodx,goody,if_true,KS.Propagation.units,zero_cost,Nat.sub_zero]
  omega

private theorem marked_single (g : Graph V A) (v : V) : markedFamilies g [v] = [[],[v]] := by
  have good := self_valid g [v] v (by simp)
  simp [markedFamilies,choices,empty_valid,good]

private theorem three_rows (g : Graph V A) (x y : V) : 3 ≤ compatibleCount g [x,y] [] := by
  have ok : ∀ z : List V, Compatible g [] z := by simp [Compatible]
  simp [compatibleCount,families,choices,Independent,ok,g.rules.irreflexive]

private theorem two_rows (g : Graph V A) (v x y : V)
    (one : ¬g.rules.conflict v x ∨ ¬g.rules.conflict v y) :
    2 ≤ compatibleCount g [x,y] [v] := by
  by_cases a : g.rules.conflict v x <;> by_cases b : g.rules.conflict v y <;>
    simp_all [compatibleCount,families,choices,Independent,Compatible,g.rules.irreflexive]

/-- With two residual zeros, at least three choices survive with the child
absent. If its single private port meets at most one of the two residuals,
at least two choices survive with the child present. No assumption on the
conflict between the residuals is needed for this lower bound. -/
theorem child_on_edge (g : Graph V A) (v x y : V) (e : Nat) (he : 1 ≤ e)
    (zero : cost g [x,y]=0) (silent : SilentResidual g [v] [x,y])
    (one : ¬g.rules.conflict v x ∨ ¬g.rules.conflict v y) (light : cost g [v] ≤ 1) :
    4 * 2^e ≤ mass g e [v,x,y] := by
  rw [show [v,x,y]=[v]++[x,y] from rfl,
    MarkedLayoutStep.mass_decomposes g [v] [x,y] e zero silent,marked_single]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,zero_cost,Nat.sub_zero]
  have base := Nat.mul_le_mul_right (2^e) (three_rows g x y)
  have extra := Nat.mul_le_mul (two_rows g v x y one) (light_units e _ he light)
  have hpow : 2^(e-1) * 2 = 2^e := by rw [←Nat.pow_succ]; congr 1; omega
  omega

private theorem singleton_of_no_hits (g : Graph V A) (xs : List V) (v : V) (hv : v ∈ xs)
    (clean : number (hit g xs) g.anchors = 0) : cost g [v] = g.raw v := by
  have le := number_mono (p:=hit g [v]) (q:=hit g xs) (fun a ha => by
    obtain ⟨x,hx,ha⟩ := ha
    have eq : x=v := by simpa using hx
    exact ⟨x,eq ▸ hv,ha⟩) g.anchors
  simp [cost,show number (hit g [v]) g.anchors = 0 by omega]

/-- Use the actual two initial placements of a light word. Both have raw
weight one and introduce zero fresh anchors. Their total cost proves that
neither can have shared an old anchor. -/
theorem two_singletons_excluded (g : Graph V A) (x y : V) (rest heavy : List V)
    (cuts : KS.AnchorAdmission.ProperCuts g (y::x::rest) heavy [] 1)
    (later : heavy≠[] ∨ rest≠[]) (xy : ¬g.rules.requires x y) (yx : ¬g.rules.requires y x)
    (trace : (KS.AnchorAdmission.placements g [] (y::x::rest)).take 2 = [(1,0),(1,0)]) : False := by
  obtain ⟨ry,fy,rx,fx⟩ : g.raw y=1 ∧ fresh g y []=0 ∧ g.raw x=1 ∧ fresh g x [y]=0 := by
    simpa [KS.AnchorAdmission.placements,and_assoc] using trace
  have whole : cost g [x,y] = 2 := by simp [cost_cons,zero_cost,rx,ry,fx,fy]
  have clean : number (hit g [x,y]) g.anchors=0 := by simpa [cost,rx,ry] using whole
  have cx := singleton_of_no_hits g [x,y] x (by simp) clean
  have cy := singleton_of_no_hits g [x,y] y (by simp) clean
  have low := two_singletons g x y 2 (by decide) xy yx (by omega) (by omega)
  have cut := cuts.below [x,y] rest (by simp) later
  simp [tightMass,whole,Nat.not_lt_of_ge low] at cut

/-- The first position has weight one and zero fresh anchors. A private child
can only touch its designated ordinary vertex. Distinct residual labels then
give a residual it misses, irrespective of which one owns the marked port. -/
theorem child_on_edge_excluded (g : Graph V A) (v x y mark : V) (rest heavy : List V)
    (cuts : KS.AnchorAdmission.ProperCuts g (v::rest) heavy [x,y] 2)
    (later : heavy≠[] ∨ rest≠[]) (distinct : x≠y)
    (privatePort : ∀ t∈[x,y], g.rules.conflict v t → t=mark)
    (zero : cost g [x,y]=0) (silent : SilentResidual g [v] [x,y])
    (trace : (KS.AnchorAdmission.placements g [x,y] (v::rest)).head?=some (1,0)) : False := by
  obtain ⟨raw,f⟩ : g.raw v=1 ∧ fresh g v [x,y]=0 := by simpa [KS.AnchorAdmission.placements] using trace
  have whole : cost g [v,x,y] = 1 := by rw [cost_cons,zero,raw,f]
  have light : cost g [v] ≤ 1 := by
    have h := cost_mono g (show [v].Sublist [v,x,y] from List.Sublist.cons_cons _ (by simp))
    omega
  have can : ¬g.rules.conflict v x ∨ ¬g.rules.conflict v y := by
    by_cases h : g.rules.conflict v x
    · exact Or.inr (fun j => distinct ((privatePort x (by simp) h).trans (privatePort y (by simp) j).symm))
    · exact Or.inl h
  have low := child_on_edge g v x y 1 (by decide) zero silent can light
  have cut := cuts.below [v] rest (by simp) later
  simp [tightMass,whole,Nat.not_lt_of_ge low] at cut


/-- Only the active light root can be required by another light position.
The condition is indexed so that a forward reference cannot be confused with
the first or second positive label. It permits earlier children to require a
heavy root, which a light prefix has not acquired. -/
def OwnedRoot (g : Graph V A) (light : List V) (root : Nat) : Prop :=
  ∀ (i j : Nat) (hi : i<light.length) (hj : j<light.length),
    g.rules.requires light[i] light[j] → j=root

/-- Apply the actual finite role predicate without a hand-selected prefix.
This discharges the three two-singleton placements once ownership of light
prerequisites is supplied by the marked graph. -/
theorem twoSingletons_role (g : Graph V A) (light heavy rs : List V) (C : Nat)
    (p : KS.Marked.Role) (cuts : KS.AnchorAdmission.ProperCuts g light heavy rs C)
    (adm : KS.Marked.Admissible ⟨rs.length,C,KS.AnchorAdmission.placements g rs light⟩ p)
    (h : KS.Marked.twoSingletons ⟨rs.length,C,KS.AnchorAdmission.placements g rs light⟩ p = true)
    (owned : OwnedRoot g light p.root) : False := by
  obtain ⟨r,c,spec,after⟩ : rs=[] ∧ C=1 ∧
      (KS.AnchorAdmission.placements g rs light).take 2 = [(1,0),(1,0)] ∧ 2≤p.root := by
    simpa [KS.Marked.twoSingletons,and_assoc] using h
  subst rs; subst C
  have room : p.root < light.length := by simpa only [KS.LayoutVerdict.placement_length] using adm.1
  cases light with
  | nil => simp at room
  | cons a tl =>
    cases tl with
    | nil => simp at room; omega
    | cons b rest =>
      have rem : rest ≠ [] := by intro eq; simp [eq] at room; omega
      have nokBA : ¬g.rules.requires b a := by
        intro rq
        have slot := owned 1 0 (by simp) (by simp) rq
        omega
      have nokAB : ¬g.rules.requires a b := by
        intro rq
        have slot := owned 0 1 (by simp) (by simp) rq
        omega
      exact two_singletons_excluded g b a rest heavy cuts (.inr rem) nokBA nokAB spec

/-- The last placement in the role table has its sole light child at position
zero and its prerequisite at position one. Distinct residuals and the child's
private port supply the compatibility estimate without a residual count oracle. -/
theorem firstOnEdge_role (g : Graph V A) (light heavy rs : List V) (C : Nat)
    (p : KS.Marked.Role) (cuts : KS.AnchorAdmission.ProperCuts g light heavy rs C)
    (adm : KS.Marked.Admissible ⟨rs.length,C,KS.AnchorAdmission.placements g rs light⟩ p)
    (h : KS.Marked.firstOnEdge ⟨rs.length,C,KS.AnchorAdmission.placements g rs light⟩ p = true)
    (distinct : rs.Nodup) (zero : cost g rs=0) (quiet : SilentResidual g light rs)
    (port : ∀ v, light[p.first]? = some v →
      ∃ mark, ∀ t∈rs, g.rules.conflict v t → t=mark) : False := by
  obtain ⟨r,c,spec,root,child,_⟩ : rs.length=2 ∧ C=2 ∧
      (KS.AnchorAdmission.placements g rs light).head?=some (1,0) ∧
      p.root=1 ∧ p.first=0 ∧ p.second.isNone=true := by
    simpa only [KS.Marked.firstOnEdge,Bool.and_eq_true,beq_iff_eq,and_assoc] using h
  subst C
  have room : p.root < light.length := by simpa only [KS.LayoutVerdict.placement_length] using adm.1
  cases rs with
  | nil => simp at r
  | cons x tail =>
    cases tail with
    | nil => simp at r
    | cons y tl =>
      have z : tl=[] := by simpa using r
      subst tl
      have xy : x≠y := by simpa using distinct
      cases light with
      | nil => simp at room
      | cons v rest =>
        have rem : rest ≠ [] := by intro eq; simp [eq,root] at room
        obtain ⟨mark,unique'⟩ := port v (by simp [child])
        apply child_on_edge_excluded g v x y mark rest heavy cuts (.inr rem) xy unique' zero _ spec
        intro u hu w hw
        apply quiet u hu w
        rcases List.mem_append.mp hw with left|right
        · have eq : w=v := by simpa using left
          exact List.mem_append_left _ (List.mem_cons.mpr (Or.inl eq))
        · exact List.mem_append_right _ right


end
end KS.MarkedPrefixCases
