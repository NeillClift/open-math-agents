import LayoutVerdict
import Mathlib.Tactic.NormNum

/-! Graph-mass verdicts for the four active-role cases. All numerators use
the actual relaxed prerequisite relation at the prefix being tested. -/
namespace KS.MarkedVerdicts
open KS.PrefixMass KS.AnchorAdmission KS.Marked
noncomputable section
open Classical

private theorem placement_cost (g : Graph V A) (av xs : List V) :
    cost g (xs.reverse++av) = cost g av + ((placements g av xs).map (fun x => x.1+x.2)).sum := by
  induction xs generalizing av with
  | nil => simp [placements]
  | cons v xs ih =>
    simpa [List.append_assoc, placements, cost_cons, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using ih (v::av)

/-- A seed in the complete light word excludes every nonempty heavy suffix,
even if roots arriving in that suffix invalidate some earlier selections. -/
theorem seed_excludes_tail (g : Graph V A) (light heavy rs : List V) (C : Nat)
    (hz : cost g rs=0) (hn : heavy ≠ []) (cuts : ProperCuts g light heavy rs C)
    (seeded : seed ⟨rs.length,C,placements g rs light⟩=true) : False := by
  have no := cuts.noSeed light.reverse [] (by simp) (.inl hn)
  rw [placement_cost, hz, Nat.zero_add, List.length_reverse] at no
  have s := of_decide_eq_true seeded
  change 6 ≤ C+_ ∧ (C+_)*2^C ≤ 2^((placements g rs light).length+1+rs.length) at s
  rw [KS.LayoutVerdict.placement_length] at s
  exact no (by simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using s)

private theorem row_bound (g : Graph V A) (av s : List V) (k low : Nat)
    (small : low≤7) (h : low ≤ cost g s) :
    term g (7+k) av s ≤ 2^(7-low)*2^k := by
  unfold term
  split
  · unfold KS.Propagation.units
    rw [←Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide : 0<2)
    omega
  · exact Nat.zero_le _

private theorem row_zero (g : Graph V A) {av s : List V} {child root : V}
    (req : g.rules.requires child root) (hc : child∈s) (hr : root∈av) (out : root∉s)
    (B : Nat) : term g B av s = 0 := by
  have no : ¬relaxed g av s := fun h => out (h.2 child hc root hr req)
  simp [term,no]

/-- With a single other positive of weight at least three, the mass is at
most (1+1/8)(1+(1/4)(1+1/2)^2)=225/128. The two distinct children must
select the weight-two-or-higher root. Arbitrary anchor hits and conflicts
can only reduce this bound. -/
theorem full_fork (g : Graph V A) (r x y v : V)
    (nd : [r,x,y,v].Nodup) (rx : g.rules.requires x r) (ry : g.rules.requires y r)
    (wr : 2 ≤ g.raw r) (wx : 1 ≤ g.raw x) (wy : 1 ≤ g.raw y) (wv : 3 ≤ g.raw v) :
    128*tightMass g [r,x,y,v] ≤ 225*2^(cost g [r,x,y,v]) := by
  let av := [r,x,y,v]
  have enough : 7 ≤ cost g av := by simp [av,cost]; omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le enough
  have hcost : cost g [r,x,y,v]=7+k := hk
  have nr : r ≠ x ∧ r ≠ y ∧ r ≠ v := by simpa using (List.nodup_cons.mp nd).1
  have bound (s : List V) (w : Nat) (lo : w≤7) (hs : w≤(s.map g.raw).sum) :=
    row_bound g av s k w lo (by unfold cost; omega)
  have z (s : List V) (child : V) (req : g.rules.requires child r) (hc : child∈s) (hn : r∉s) :=
    row_zero g req hc (show r∈av by simp [av]) hn (7+k)
  have tab : choices av = [[],[v],[y],[y,v],[x],[x,v],[x,y],[x,y,v],[r],[r,v],[r,y],[r,y,v],[r,x],[r,x,v],[r,x,y],[r,x,y,v]] := rfl
  let caps : List Nat := [128,16,0,0,0,0,0,0,32,4,16,2,16,2,8,1]
  have rows : List.Forall₂ (· ≤ ·) ((choices av).map (term g (7+k) av))
      (caps.map (· * 2^k)) := by
    rw [tab]
    simp only [caps,List.map_cons,List.map_nil]
    repeat' apply List.Forall₂.cons
    · exact bound [] 0 (by decide) (Nat.zero_le _)
    · exact bound [v] 3 (by decide) (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    · rw [z [y] y ry (by simp) (by simp [nr.2.1])] ; exact Nat.zero_le _
    · rw [z [y,v] y ry (by simp) (by simp [nr.2.1, nr.2.2])] ; exact Nat.zero_le _
    · rw [z [x] x rx (by simp) (by simp [nr.1])] ; exact Nat.zero_le _
    · rw [z [x,v] x rx (by simp) (by simp [nr.1, nr.2.2])] ; exact Nat.zero_le _
    · rw [z [x,y] x rx (by simp) (by simp [nr.1, nr.2.1])] ; exact Nat.zero_le _
    · rw [z [x,y,v] x rx (by simp) (by simp [nr.1, nr.2.1, nr.2.2])] ; exact Nat.zero_le _
    · exact bound [r] 2 (by decide) (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    · exact bound [r,v] 5 (by decide) (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    · exact bound [r,y] 3 (by decide) (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    · exact bound [r,y,v] 6 (by decide) (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    · exact bound [r,x] 3 (by decide) (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    · exact bound [r,x,v] 6 (by decide) (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    · exact bound [r,x,y] 4 (by decide) (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    · exact bound [r,x,y,v] 7 (by decide) (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    · exact .nil
  have addRows {a b : List Nat} (h : List.Forall₂ (· ≤ ·) a b) : a.sum ≤ b.sum := by
    induction h with
    | nil => exact Nat.le_refl _
    | cons h _ ih => exact Nat.add_le_add h ih
  have sum := addRows rows
  have rhs : (caps.map (· * 2^k)).sum = 225 * 2^k := by
    have scale (ds : List Nat) : (ds.map (· * 2^k)).sum = ds.sum * 2^k := by
      induction ds with
      | nil => simp
      | cons d ds ih => simp [ih,Nat.add_mul]
    rw [scale]
    rfl
  rw [rhs] at sum
  change 128 * mass g (cost g [r,x,y,v]) av ≤ _
  rw [hcost,Nat.pow_add]
  change 128 * ((choices av).map (term g (7+k) av)).sum ≤ 225*(128*2^k)
  calc _ ≤ 128*(225*2^k) := Nat.mul_le_mul_left 128 sum
       _ = _ := by ac_rfl

private def fourth (t : Trace) (p : Role) : Nat :=
  ((List.range t.light.length).filter fun i => !p.slots.contains i).head?.getD 0

private def fourCheck (t : Trace) (p : Role) : Bool :=
  if oneRemaining t p then
    match p.second with
    | none => false
    | some j => decide ([p.root,p.first,j,fourth t p].Perm (List.range t.light.length) ∧
        3≤(entry t (fourth t p)).1 ∧ 2≤(entry t p.root).1 ∧
        1≤(entry t p.first).1 ∧ 1≤(entry t j).1 ∧ t.residual=0 ∧ t.binade=1)
  else true

private theorem four_checks : traces.all (fun t => (roles t).all (fourCheck t))=true := by decide

def atPos (xs : List V) (d : V) (i : Nat) := xs[i]?.getD d

private theorem range_atPos (xs : List V) (d : V) :
    (List.range xs.length).map (atPos xs d) = xs := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [atPos,List.getElem?_eq_getElem hj]

private theorem entry_raw (g : Graph V A) (av xs : List V) (C i : Nat) (d : V) (hi : i<xs.length) :
    (entry ⟨av.length,C,placements g av xs⟩ i).1 = g.raw (atPos xs d i) := by
  suffices eq : ((placements g av xs)[i]?.getD (0,0)).1 = _ by exact eq
  induction xs generalizing av i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (x::av) i (by simpa using hi)

/-- The index labelling is part of the hypotheses: when a second child is
light it occupies the stated index; otherwise it is among the heavy vertices.
Only the two physical prerequisite edges, the trace and the proper-cut data
are used. -/
theorem seeded_roles (g : Graph V A) (light heavy rs : List V) (C : Nat) (p : Role) (d : V)
    (ht : (⟨rs.length,C,placements g rs light⟩ : Trace) ∈ traces)
    (hp : Admissible ⟨rs.length,C,placements g rs light⟩ p)
    (hz : cost g rs=0) (cuts : ProperCuts g light heavy rs C)
    (absent : p.second=none → heavy≠[])
    (firstReq : g.rules.requires (atPos light d p.first) (atPos light d p.root))
    (secondReq : ∀ j, p.second=some j →
      g.rules.requires (atPos light d j) (atPos light d p.root))
    (nd : light.Nodup)
    (entryMass : 2^(C+cost g ((light++heavy)++rs)) ≤ tightMass g ((light++heavy)++rs))
    (role : heavyChild ⟨rs.length,C,placements g rs light⟩ p=true ∨
      oneRemaining ⟨rs.length,C,placements g rs light⟩ p=true) : False := by
  let t : Trace := ⟨rs.length,C,placements g rs light⟩
  change heavyChild t p=true ∨ oneRemaining t p=true at role
  rcases role with h | h
  · obtain ⟨s,hn⟩ := Bool.and_eq_true_iff.mp h
    exact seed_excludes_tail g light heavy rs C hz (absent (Option.isNone_iff_eq_none.mp hn)) cuts s
  · have seeded : seed t = true := by
      simp only [oneRemaining,Bool.and_eq_true_iff] at h
      exact h.1.1.1.1
    by_cases nh : heavy≠[]
    · exact seed_excludes_tail g light heavy rs C hz nh cuts seeded
    have he : heavy=[] := Classical.byContradiction nh
    obtain ⟨j,hj⟩ : ∃ j, p.second=some j := by
      cases hs : p.second with
      | none => exact False.elim (nh (absent hs))
      | some j => exact ⟨j,rfl⟩
    have ok := List.all_eq_true.mp (List.all_eq_true.mp four_checks _ ht) p ((mem_roles_iff t p).mpr hp)
    change fourCheck t p=true at ok
    simp only [fourCheck,h,↓reduceIte,hj,decide_eq_true_eq] at ok
    obtain ⟨perm,wv,wr,wx,wy,zero,one⟩ := ok
    have peq := (perm.map (atPos light d))
    have width : t.light.length=light.length := KS.LayoutVerdict.placement_length _ _ _
    simp only [width,range_atPos,List.map_cons,List.map_nil] at peq
    have ir (i : Nat) (hin : i∈[p.root,p.first,j,fourth t p]) : i<light.length := by
      rw [←width]; exact List.mem_range.mp (perm.mem_iff.mp hin)
    have wt (i : Nat) (hin : i∈[p.root,p.first,j,fourth t p]) :
        (entry t i).1=g.raw (atPos light d i) := entry_raw _ _ _ _ _ _ (ir i hin)
    rw [wt _ (by simp)] at wr wx wy wv
    have b := full_fork g _ _ _ _ (peq.nodup_iff.mpr nd) firstReq (secondReq j hj) wr wx wy wv
    rw [KS.GradeCounts.tightMass_perm g peq, KS.GradeCounts.cost_perm g peq] at b
    have nr : rs=[] := List.length_eq_zero_iff.mp zero
    have b1 : C=1 := one
    simp only [he,nr,List.append_nil,b1,Nat.pow_add,Nat.pow_one] at entryMass
    have pos := Nat.two_pow_pos (cost g light)
    omega

end
end KS.MarkedVerdicts
