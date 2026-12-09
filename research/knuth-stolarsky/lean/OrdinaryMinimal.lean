import Simplicial
import LayoutMass

/-! Deletion and link powers are evaluated on a common dyadic grid. The
link is the actual induced list obtained by deleting every neighbour of the
selected vertex. -/
namespace KS.OrdinaryMinimal
open KS.PrefixMass KS.Simplicial KS.DeletionLinks KS.Propagation KS.LayoutTerms
noncomputable section
open Classical

def NoReq (r : Rules V) (vs : List V) : Prop := ∀ x∈vs, ∀ y∈vs, ¬r.requires x y

theorem NoReq.restrict {r : Rules V} {u vs : List V} (h : NoReq r vs)
    (inc : ∀ x∈u, x∈vs) : NoReq r u := fun x hx y hy => h x (inc x hx) y (inc y hy)

private theorem denom_split (g : Graph V A) (av : List V) {B : Nat} (fit : cost g av ≤ B) :
    mass g B av = tightMass g av * 2^(B-cost g av) := by
  have eq := mass_scale g av (B:=cost g av) (B-cost g av) (Nat.le_refl _)
  rwa [Nat.add_sub_of_le fit] at eq

theorem mass_perm (g : Graph V A) {u vs : List V} (pm : u.Perm vs) {B : Nat}
    (fit : cost g vs ≤ B) : mass g B u=mass g B vs := by
  have c := KS.GradeCounts.cost_perm g pm
  rw [denom_split g u (c ▸ fit),denom_split g vs fit,c,KS.GradeCounts.tightMass_perm g pm]

private theorem family_mass (r : Rules V) (w : V → Nat) (vs : List V) (B : Nat)
    (free : NoReq r vs) :
    mass (ordinary r w) B vs = ((families (ordinary r w) vs).map (fun s => 2^(B-(s.map w).sum))).sum := by
  let g := ordinary r w
  have empty (s : List V) : KS.LayoutMass.compatibleCount g [] s = 1 := by
    simp [KS.LayoutMass.compatibleCount,KS.LayoutMass.Compatible,families,Independent,choices]
  have m := KS.LayoutMass.mass_decomposes g vs [] B (by simp [g,cost,ordinary,number])
    (by simp only [List.append_nil]; exact free)
  simp only [List.append_nil,empty,Nat.one_mul] at m
  simpa only [cost,g,ordinary,number,Nat.add_zero] using m

private theorem choices_filter (p : V → Bool) (vs : List V) :
    choices (vs.filter p) = (choices vs).filter (fun s => s.all p) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    by_cases h : p v=true
    · simp [h,choices,List.filter_map,Function.comp_def,ih]
    · simp [h,choices,List.filter_map,Function.comp_def,ih]

private theorem families_filter (g : Graph V A) (p : V → Bool) (vs : List V) :
    families g (vs.filter p) = (families g vs).filter (fun s => s.all p) := by
  simp only [families,choices_filter,List.filter_filter,Bool.and_comm]

def link (r : Rules V) (v : V) (vs : List V) : List V := vs.filter (fun x => decide (¬r.conflict v x))

private theorem family_step (r : Rules V) (w : V → Nat) (v : V) (vs : List V) :
    families (ordinary r w) (v::vs) = families (ordinary r w) vs ++
      (families (ordinary r w) (link r v vs)).map (v::·) := by
  rw [families_cons,link,families_filter]
  apply congrArg (List.append _)
  apply congrArg (List.map (v::·))
  apply List.filter_congr
  intro s _
  apply Bool.eq_iff_iff.mpr
  simp [List.all_eq_true,ordinary]
  exact decide_eq_true_iff

private theorem mul_sum (k : Nat) (xs : List X) (f : X → Nat) :
    k * (xs.map f).sum = (xs.map (fun x => k * f x)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Nat.mul_add,ih]

/-- Exact deletion/link expansion on any grid fine enough for all weights. -/
theorem split (r : Rules V) (w : V → Nat) (v : V) (vs : List V) {B : Nat}
    (free : NoReq r (v::vs)) (fit : cost (ordinary r w) (v::vs) ≤ B) :
    2^(w v)*mass (ordinary r w) B (v::vs) = 2^(w v)*mass (ordinary r w) B vs +
      mass (ordinary r w) B (link r v vs) := by
  let g := ordinary r w
  have sub : (link r v vs).Sublist vs := List.filter_sublist
  rw [family_mass r w (v::vs) B free,family_step,List.map_append,List.sum_append,Nat.mul_add,
    family_mass r w vs B (free.restrict (fun _ hx => List.mem_cons_of_mem _ hx)),
    family_mass r w _ B (free.restrict (fun _ hx => List.mem_cons_of_mem _ (sub.mem hx)))]
  apply congrArg (Nat.add _)
  rw [List.map_map,mul_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  have sel := (sublist_of_choice (List.mem_filter.mp hs).1).trans sub
  have wide := Nat.le_trans (cost_mono g (sel.cons_cons v)) fit
  simp only [g,cost,ordinary,number,Nat.add_zero,List.map_cons,List.sum_cons] at wide
  simp only [Function.comp_apply,List.map_cons,List.sum_cons,←Nat.pow_add]
  congr 1; omega

private theorem double_one (g : Graph V A) (v : V) (vs : List V) {B : Nat}
    (new_ : v ∉ vs) (fit : cost g (v::vs) ≤ B) :
    mass g B (v::vs) ≤ 2 * mass g B vs := by
  let q := 2^(g.raw v + fresh g v vs)
  have pos : 0<q := Nat.two_pow_pos _
  have h := one_step g B new_ (fun s hs => Nat.le_trans (cost_mono g ((sublist_of_choice hs).cons_cons v)) fit)
  change mass g B (v::vs)*q ≤ mass g B vs*(q+1) at h
  apply Nat.le_of_mul_le_mul_right _ pos
  calc _ ≤ _ := h
       _ ≤ mass g B vs*(q+q) := Nat.mul_le_mul_left _ (by omega)
       _ = _ := by simp [Nat.mul_add,Nat.two_mul,Nat.add_mul]

/-- Dropping any d vertices reduces the mass by a factor of at most 2^d. -/
theorem projection (g : Graph V A) (removed kept : List V) {B : Nat}
    (unique : (removed++kept).Nodup) (fit : cost g (removed++kept) ≤ B) :
    mass g B (removed++kept) ≤ 2^removed.length * mass g B kept := by
  induction removed with
  | nil => simp
  | cons v rest ih =>
    have n := List.nodup_cons.mp unique
    have h := double_one g v (rest++kept) n.1 fit
    have t := ih n.2 (Nat.le_trans (cost_mono g (List.sublist_cons_self ..)) fit)
    simpa only [List.length_cons,List.cons_append,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
      using Nat.le_trans h (Nat.mul_le_mul_left 2 t)

/-- Binary population bound at the actual binade of the scaled mass m. -/
def Holds (f B m : Nat) := ∀ c, 2^(B+c) ≤ m → m < 2^(B+(c+1)) →
  population m * 2^c ≤ 2^f

private theorem holds_below {f B m c : Nat} (good : Holds f B m)
    (entry : 2^(B+c) ≤ m) : population m * 2^c ≤ 2^f := by
  have pos := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) entry
  have le := (Nat.le_log2 (by omega : m≠0)).mpr entry
  let k := m.log2 - B
  have eq : B+k = m.log2 := by dsimp [k]; omega
  have lo : 2^(B+k) ≤ m := eq ▸ Nat.log2_self_le (by omega)
  have hi : m < 2^(B+(k+1)) := (Nat.log2_lt (by omega : m≠0)).mp (by omega)
  have ord : c ≤ k := by omega
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ord)) (good k lo hi)

private theorem link_entry {B c d J D : Nat} (unit : 2^B ≤ J)
    (proj : D ≤ 2^d*J) (enters : 2^(B+c) ≤ D) :
    2^(B+(c-d)) ≤ J := by
  by_cases h : d ≤ c
  · apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
    rw [←Nat.pow_add,show d+(B+(c-d))=B+c by omega]
    exact Nat.le_trans enters proj
  · simpa only [Nat.sub_eq_zero_of_le (by omega : c≤d),Nat.add_zero] using unit

/-- A deletion in the old binade would make the two genuine smaller
graphs together suffice for the conjectured population bound. -/
theorem deletion_below (r : Rules V) (w : V → Nat) (v : V) (vs : List V) {B C : Nat}
    (unique : (v::vs).Nodup) (free : NoReq r (v::vs)) (fit : cost (ordinary r w) (v::vs) ≤ B)
    (delOK : Holds vs.length B (mass (ordinary r w) B vs))
    (linkOK : Holds (link r v vs).length B (mass (ordinary r w) B (link r v vs)))
    (violation : 2^(vs.length+1) < population (mass (ordinary r w) B (v::vs)) * 2^C) :
    mass (ordinary r w) B vs < 2^(B+C) := by
  let g := ordinary r w
  let er := vs.filter (fun x => decide (r.conflict v x))
  let keep := link r v vs
  have pm : (er++keep).Perm vs := by
    simpa only [er,keep,link,decide_not] using List.filter_append_perm (fun x => decide (r.conflict v x)) vs
  have part := pm.length_eq
  rw [List.length_append] at part
  have fv := Nat.le_trans (cost_mono g (List.sublist_cons_self ..)) fit
  have a := projection g er keep (pm.nodup_iff.mpr (List.nodup_cons.mp unique).2)
    (by rw [KS.GradeCounts.cost_perm g pm]; exact fv)
  rw [mass_perm g pm fv] at a
  apply Nat.lt_of_not_ge
  intro reached
  have del := holds_below delOK reached
  have jl := holds_below linkOK (link_entry (empty_unit r w keep B) a reached)
  let t := min C er.length
  have j0 : C-er.length+t=C := by dsimp [t]; omega
  have j1 : keep.length+t ≤ vs.length := by dsimp [t]; omega
  have z := Nat.mul_le_mul_right (2^t) jl
  change (population (mass g B keep) * 2^(C-er.length))*2^t ≤ 2^keep.length*2^t at z
  rw [Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add,j0] at z
  have j := Nat.le_trans z (Nat.pow_le_pow_right (by decide) j1)
  have s := split r w v vs free fit
  have p := population_add_le (2^(w v)*mass g B vs) (mass g B keep)
  rw [←s,population_scale,population_scale] at p
  have pp := Nat.mul_le_mul_right (2^C) p
  rw [Nat.add_mul] at pp
  change population (mass g B (v::vs))*2^C ≤ population (mass g B vs)*2^C + population (mass g B keep)*2^C at pp
  change 2^(vs.length+1) < population (mass g B (v::vs)) * 2^C at violation
  change population (mass g B vs)*2^C ≤ 2^vs.length at del
  rw [Nat.pow_succ] at violation
  omega

private theorem mono (r : Rules V) (w : V → Nat) (extras kept : List V) {B : Nat}
    (free : NoReq r (extras++kept)) (fit : cost (ordinary r w) (extras++kept) ≤ B) :
    mass (ordinary r w) B kept ≤ mass (ordinary r w) B (extras++kept) := by
  induction extras with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    have e := split r w v (vs++kept) free fit
    have tail := ih (free.restrict (fun x hx => List.mem_cons_of_mem _ hx))
      (Nat.le_trans (cost_mono _ (List.sublist_cons_self ..)) fit)
    apply Nat.le_trans tail
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (w v))
    rw [List.cons_append,e]
    omega

theorem grid_good (g : Graph V A) (vs : List V) {B : Nat} (fit : cost g vs ≤ B)
    (good : Holds vs.length (cost g vs) (tightMass g vs)) : Holds vs.length B (mass g B vs) := by
  intro c lo hi
  let k := B-cost g vs
  have e : B = k+cost g vs := by dsimp [k]; omega
  have eq : mass g B vs = 2^k*tightMass g vs := (denom_split g vs fit).trans (Nat.mul_comm ..)
  rw [eq,population_scale]
  apply good c
  · rw [eq,show B+c=k+(cost g vs+c) by omega,Nat.pow_add] at lo
    exact Nat.le_of_mul_le_mul_left lo (Nat.two_pow_pos _)
  · rw [eq,show B+(c+1)=k+(cost g vs+(c+1)) by omega,Nat.pow_add] at hi
    exact (Nat.mul_lt_mul_left (Nat.two_pow_pos _)).mp hi

/-- On any common grid wider than the sum of costs, the binary population,
the normalized binade, and hence its population bound are invariant. -/
theorem grid_iff (g : Graph V A) (vs : List V) {B : Nat} (fit : cost g vs ≤ B) :
    Holds vs.length (cost g vs) (tightMass g vs) ↔ Holds vs.length B (mass g B vs) := by
  refine ⟨grid_good g vs fit,?_⟩
  intro good c lo hi
  let k := B-cost g vs
  have e : B=k+cost g vs := by dsimp [k]; omega
  have eq : mass g B vs = 2^k*tightMass g vs := (denom_split g vs fit).trans (Nat.mul_comm ..)
  have go {d : Nat} : 2^(B+d) = 2^k*2^(cost g vs+d) := by
    rw [show B+d=k+(cost g vs+d) by omega,Nat.pow_add]
  have ok := good c (by rw [go,eq]; exact Nat.mul_le_mul_left _ lo)
    (by rw [go,eq]; exact Nat.mul_lt_mul_of_pos_left hi (Nat.two_pow_pos _))
  simpa only [eq,population_scale] using ok

/-- Every proper subfamily of a least violating ordinary graph lies below
the full graph's binade. The induction hypothesis is needed only for
actual smaller lists of distinct vertices from this graph. -/
theorem proper_subfamily (r : Rules V) (w : V → Nat) (vs : List V) {C : Nat}
    (nd : vs.Nodup) (free : NoReq r vs)
    (smaller : ∀ ys : List V, ys.Nodup → (∀ x∈ys, x∈vs) → ys.length < vs.length →
      Holds ys.length (cost (ordinary r w) ys) (tightMass (ordinary r w) ys))
    (viol : 2^vs.length < population (tightMass (ordinary r w) vs)*2^C)
    (missing chosen : List V) (arr : (missing++chosen).Perm vs) (ne : missing≠[]) :
    tightMass (ordinary r w) chosen < 2^(C+cost (ordinary r w) chosen) := by
  cases missing with
  | nil => contradiction
  | cons v rest =>
    let g := ordinary r w
    let B := cost g vs
    let del := rest++chosen
    let cut := link r v del
    have pm : (v::del).Perm vs := arr
    have permCost : cost g (v::del)=B := KS.GradeCounts.cost_perm g pm
    have sz : del.length+1=vs.length := pm.length_eq
    have un := pm.nodup_iff.mpr nd
    have valid := free.restrict (fun x hx => pm.mem_iff.mp hx)
    have below : cost g del ≤ B := Nat.le_trans (cost_mono g (List.sublist_cons_self ..)) (Nat.le_of_eq permCost)
    have sub : cut.Sublist del := List.filter_sublist
    have incl (x) (hx : x∈del) : x∈vs := pm.mem_iff.mp (List.mem_cons_of_mem _ hx)
    have dOK := grid_good g del below (smaller del (List.nodup_cons.mp un).2 incl (by omega))
    have cOK := grid_good g cut (Nat.le_trans (cost_mono g sub) below)
      (smaller cut (sub.nodup (List.nodup_cons.mp un).2) (fun x hx => incl x (sub.mem hx))
        (Nat.lt_of_le_of_lt sub.length_le (by omega)))
    have bad : 2^(del.length+1) < population (mass g B (v::del))*2^C := by
      rw [mass_perm g pm (Nat.le_refl _),sz]; exact viol
    have dlt := deletion_below r w v del un valid (Nat.le_of_eq permCost) dOK cOK bad
    have suble := mono r w rest chosen (valid.restrict (fun _ hx => List.mem_cons_of_mem _ hx)) below
    have all := Nat.lt_of_le_of_lt suble dlt
    have subcost := Nat.le_trans (cost_mono g (List.sublist_append_right rest chosen)) below
    have eql := denom_split g chosen subcost
    let k := B-cost g chosen
    have e : B+C = (C+cost g chosen)+k := by dsimp [k]; omega
    change mass g B chosen < 2^(B+C) at all
    rw [e,eql,Nat.pow_add] at all
    exact (Nat.mul_lt_mul_right (Nat.two_pow_pos k)).mp all

end
end KS.OrdinaryMinimal
