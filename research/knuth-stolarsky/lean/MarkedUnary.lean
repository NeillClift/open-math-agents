import MarkedVerdicts
import MarkedLayoutStep

/-! A terminal estimate with a single prerequisite. Each selected position
pays its raw weight and the anchors first seen at that position in the full
chronological prefix. The cap counts every flag pattern respecting the one
mandatory edge, irrespective of other conflicts or prerequisites. -/
namespace KS.MarkedUnary
open KS.PrefixMass KS.AnchorAdmission KS.Marked KS.LayoutMass
noncomputable section
open Classical

private def patterns : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (patterns n).map (false::·) ++ (patterns n).map (true::·)

private def pick {X : Type} : List Bool → List X → List X
  | b::bs, x::xs => if b then x::pick bs xs else pick bs xs
  | _,_ => []

private def flag (bs : List Bool) (i : Nat) := bs[i]?.getD false
private def combined (w : Nat × Nat) := w.1+w.2
private def exponent (w : List (Nat×Nat)) := (w.map combined).sum
private def capRow (t : Trace) (p : Role) (bs : List Bool) :=
  if flag bs p.first && !flag bs p.root then 0
  else 2^(exponent t.light-exponent (pick bs t.light))

private def cap (t : Trace) (p : Role) := ((patterns t.light.length).map (capRow t p)).sum

private theorem rows_checked : traces.all (fun t => (roles t).all (fun p =>
    !heavyChild t p || decide (KS.Layouts.packing t.residual * cap t p <
      2^(t.binade+exponent t.light)))) = true := by decide +kernel

private theorem pattern_width {bs : List Bool} {n : Nat} (h : bs∈patterns n) : bs.length=n := by
  induction n generalizing bs with
  | zero => simp [patterns] at h; subst bs; rfl
  | succ n ih =>
    simp only [patterns,List.mem_append,List.mem_map] at h
    rcases h with ⟨b,h,rfl⟩ | ⟨b,h,rfl⟩ <;> simp [ih h]

private theorem pick_choices (xs : List V) :
    (patterns xs.length).map (fun bs => pick bs xs) = choices xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,patterns,List.map_append,List.map_map,Function.comp_def,pick,
      Bool.false_eq_true,↓reduceIte,choices]
    rw [←ih,List.map_map] ; rfl

private theorem pick_sub (bs : List Bool) (xs : List V) : (pick bs xs).Sublist xs := by
  induction xs generalizing bs with
  | nil => cases bs <;> exact .slnil
  | cons x xs ih =>
    cases bs with
    | nil => exact List.nil_sublist _
    | cons b bs => cases b
                   · exact .cons _ (ih bs)
                   · exact .cons_cons _ (ih bs)

/-- Nodup is needed here: the bit at this specific position, rather than
some equal label occupying another position, records its selection. -/
private theorem flag_iff (xs : List V) (d : V) (nd : xs.Nodup) (i : Nat) (hi : i<xs.length)
    (bs : List Bool) (wid : bs.length=xs.length) :
    flag bs i = true ↔ KS.MarkedVerdicts.atPos xs d i ∈ pick bs xs := by
  induction xs generalizing i bs with
  | nil => simp at hi
  | cons x xs ih =>
    have hn := List.nodup_cons.mp nd
    cases bs with
    | nil => simp at wid
    | cons b bs =>
      have wl : bs.length=xs.length := by simpa using wid
      cases i with
      | zero =>
        have nx : x∉pick bs xs := fun h => hn.1 ((pick_sub bs xs).mem h)
        cases b <;> simp [flag,KS.MarkedVerdicts.atPos,pick,nx]
      | succ i =>
        have ib : i<xs.length := by simpa using hi
        have neq : KS.MarkedVerdicts.atPos xs d i ≠ x := by
          intro eq
          have mem : KS.MarkedVerdicts.atPos xs d i ∈ xs := by
            simp [KS.MarkedVerdicts.atPos,List.getElem?_eq_getElem ib]
          exact hn.1 (eq ▸ mem)
        have step := ih hn.2 i ib bs wl
        have unequal : xs[i] ≠ x := fun e => hn.1 (e ▸ (List.getElem_mem ib))
        cases b <;> simpa [pick,flag,KS.MarkedVerdicts.atPos,List.getElem?_eq_getElem ib,unequal] using step

private theorem charged (g : Graph V A) (xs av s : List V) (sub : s.Sublist av)
    (bs : List Bool) (wid : bs.length=xs.length) :
    cost g s + exponent (pick bs (placements g av xs)) ≤ cost g ((pick bs xs).reverse++s) := by
  induction xs generalizing bs av s with
  | nil => cases bs <;> simp [placements,pick,exponent]
  | cons v xs ih =>
    cases bs with
    | nil => simp at wid
    | cons b bs =>
      have wl : bs.length=xs.length := by simpa using wid
      cases b with
      | false => simpa [placements,pick] using ih (v::av) s (.cons v sub) bs wl
      | true =>
        have lower := cost_increase g v sub
        have rest := ih (v::av) (v::s) (.cons_cons v sub) bs wl
        simp only [placements,pick,↓reduceIte,List.reverse_cons,List.append_assoc,
          List.cons_append,List.nil_append,exponent,List.map_cons,List.sum_cons,combined] at rest ⊢
        omega

private theorem compatible_cap (g : Graph V A) (rs s : List V) :
    compatibleCount g rs s ≤ KS.GraphRank.residualCount g rs := by
  unfold compatibleCount
  apply Nat.le_trans (List.length_filter_le _ _)
  rw [KS.GraphRank.residualCount_filter g rs (fun z => decide (KS.LayoutTerms.Independent g z)) (fun _ => decide_eq_true_iff)]
  exact Nat.le_refl _

private theorem sum_le {xs : List X} {f h : X→Nat} (le : ∀ x∈xs, f x≤h x) :
    (xs.map f).sum ≤ (xs.map h).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (le x (by simp)) (ih (fun y hy => le y (by simp [hy])))

private theorem sum_scale {xs : List X} (k : Nat) (f : X→Nat) :
    (xs.map (fun x => k*f x)).sum = k*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.mul_add]

private theorem filter_sum {xs : List X} (p : X→Prop) (f : X→Nat) :
    ((xs.filter (fun x => decide (p x))).map f).sum = (xs.map (fun x => if p x then f x else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : p x <;> simp [h,ih]

private theorem precision_eq (g : Graph V A) (av xs : List V) :
    cost g (xs.reverse++av)=cost g av+exponent (placements g av xs) := by
  induction xs generalizing av with
  | nil => simp [exponent,placements]
  | cons x xs ih => simpa [placements,exponent,combined,cost_cons,List.append_assoc,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (x::av)

/-- Exact terminal transfer from graph rows to the finite envelope. -/
theorem endpoint_cap (g : Graph V A) (light rs : List V) (C : Nat) (p : Role) (d : V)
    (adm : Admissible ⟨rs.length,C,placements g rs light⟩ p)
    (nd : light.Nodup) (zero : cost g rs=0) (quiet : KS.MarkedLayoutStep.SilentResidual g light rs)
    (req : g.rules.requires (KS.MarkedVerdicts.atPos light d p.first) (KS.MarkedVerdicts.atPos light d p.root)) :
    tightMass g (light++rs) ≤ KS.GraphRank.residualCount g rs * cap ⟨rs.length,C,placements g rs light⟩ p := by
  let t : Trace := ⟨rs.length,C,placements g rs light⟩
  have perm := (List.reverse_perm light).append_right rs
  have B : cost g (light++rs)=exponent t.light := by
    rw [←KS.GradeCounts.cost_perm g perm,precision_eq,zero,Nat.zero_add]
  let contribution := fun (s : List V) => if relaxed g light s then
    compatibleCount g rs s *2^(exponent t.light-cost g s) else 0
  have physical : tightMass g (light++rs) = ((choices light).map contribution).sum := by
    rw [tightMass,B,KS.MarkedLayoutStep.mass_decomposes g light rs _ zero quiet,
      KS.MarkedLayoutStep.markedFamilies,filter_sum]
  change _ ≤ KS.GraphRank.residualCount g rs * ((patterns t.light.length).map (capRow t p)).sum
  have lEq : t.light.length=light.length := KS.LayoutVerdict.placement_length _ _ _
  rw [physical,←pick_choices,List.map_map,lEq,←sum_scale]
  apply sum_le
  intro bs mem
  have wid := pattern_width mem
  let s := pick bs light
  change contribution s ≤ _ * capRow t p bs
  by_cases valid : relaxed g light s
  · have cr := (flag_iff light d nd p.first (lEq ▸ adm.2.1) bs wid)
    have rr := (flag_iff light d nd p.root (lEq ▸ adm.1) bs wid)
    have ok : (flag bs p.first && !flag bs p.root)=false := by
      cases hc : flag bs p.first <;> cases hr : flag bs p.root <;> try rfl
      have ib : p.root < light.length := lEq ▸ adm.1
      have rootMem : KS.MarkedVerdicts.atPos light d p.root ∈ light := by
        simp [KS.MarkedVerdicts.atPos,List.getElem?_eq_getElem ib]
      exact absurd (rr.mpr (valid.2 _ (cr.mp hc) _ rootMem req)) (by simp [hr])
    have bound := charged g light rs [] (List.nil_sublist _) bs wid
    have rev := KS.GradeCounts.cost_perm g (List.reverse_perm s)
    have low : exponent (pick bs t.light) ≤ cost g s.reverse := by
      change cost g [] + exponent (pick bs t.light) ≤ cost g (s.reverse++[]) at bound
      simpa only [List.append_nil] using (Nat.le_trans (Nat.le_add_left _ _) bound)
    have e : exponent (pick bs t.light) ≤ cost g s := by rwa [rev] at low
    simp only [contribution,valid,↓reduceIte,capRow,ok,Bool.false_eq_true]
    exact Nat.mul_le_mul (compatible_cap g rs s) (Nat.pow_le_pow_right (by decide) (by omega))
  · simp [contribution,valid]

/-- A classified unary light edge is impossible both with a heavy suffix
and at a full endpoint. The root need not have a second child anywhere. -/
theorem seeded_role (g : Graph V A) (light heavy rs : List V) (C : Nat) (p : Role) (d : V)
    (listed : (⟨rs.length,C,placements g rs light⟩ : Trace) ∈ traces)
    (adm : Admissible ⟨rs.length,C,placements g rs light⟩ p)
    (cuts : ProperCuts g light heavy rs C) (zero : cost g rs=0)
    (pack : KS.GraphRank.residualCount g rs ≤ KS.Layouts.packing rs.length)
    (nd : light.Nodup) (quiet : KS.MarkedLayoutStep.SilentResidual g light rs)
    (entry : 2^(C+cost g ((light++heavy)++rs)) ≤ tightMass g ((light++heavy)++rs))
    (req : g.rules.requires (KS.MarkedVerdicts.atPos light d p.first) (KS.MarkedVerdicts.atPos light d p.root))
    (role : heavyChild ⟨rs.length,C,placements g rs light⟩ p=true) : False := by
  by_cases hn : heavy≠[]
  · exact KS.MarkedVerdicts.seed_excludes_tail g light heavy rs C zero hn cuts (Bool.and_eq_true_iff.mp role).1
  have he : heavy=[] := Classical.byContradiction hn
  simp only [he,List.append_nil] at entry
  let t : Trace := ⟨rs.length,C,placements g rs light⟩
  have cert := List.all_eq_true.mp (List.all_eq_true.mp rows_checked _ listed) p ((mem_roles_iff t p).mpr adm)
  change (!heavyChild t p || decide (_ < _))=true at cert
  change heavyChild t p=true at role
  simp only [role,Bool.not_true,Bool.false_or,decide_eq_true_eq] at cert
  have b := endpoint_cap g light rs C p d adm nd zero quiet req
  have pre := precision_eq g rs light
  rw [KS.GradeCounts.cost_perm g ((List.reverse_perm light).append_right rs),zero,Nat.zero_add] at pre
  apply Nat.not_lt_of_ge entry
  rw [pre]
  exact (b.trans (Nat.mul_le_mul_right _ pack)).trans_lt cert

end
end KS.MarkedUnary
