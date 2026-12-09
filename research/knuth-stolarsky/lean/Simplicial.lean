import GradeCounts

/-! Deleting a simplicial zero in an ordinary weighted graph exactly halves
its dyadic independence mass. In a nonempty interval graph a vertex attaining
the earliest right endpoint has precisely the clique property used here. -/
namespace KS.Simplicial
open KS.PrefixMass KS.DeletionLinks KS.PortGeometry KS.Propagation
noncomputable section
open Classical

def CliqueNeighbors (r : Rules V) (vs : List V) (z : V) : Prop :=
  ∀ x ∈ vs, ∀ y ∈ vs, x ≠ y → r.conflict z x → r.conflict z y → r.conflict x y

private theorem minimum_end (p : V → P × Interval) (vs : List V) (ne : vs ≠ []) :
    ∃ z ∈ vs, ∀ v ∈ vs, (p z).2.hi ≤ (p v).2.hi := by
  induction vs with
  | nil => contradiction
  | cons v vs ih =>
    by_cases empty : vs=[]
    · subst vs; exact ⟨v,by simp,by simp⟩
    obtain ⟨z,hz,least⟩ := ih empty
    by_cases le : (p v).2.hi ≤ (p z).2.hi
    · refine ⟨v,by simp,?_⟩
      intro w hw; rcases List.mem_cons.mp hw with rfl|h
      · exact Int.le_refl _
      · exact Int.le_trans le (least _ h)
    · exact ⟨z,by simp [hz],by
        intro w hw; rcases List.mem_cons.mp hw with rfl|h
        · omega
        · exact least _ h⟩

theorem exists_simplicial (p : V → P × Interval) (r : Rules V) (vs : List V)
    (ne : vs ≠ []) (rep : ∀ x ∈ vs, ∀ y ∈ vs, x ≠ y →
      (r.conflict x y ↔ locatedMeet (p x) (p y))) :
    ∃ z ∈ vs, CliqueNeighbors r vs z := by
  obtain ⟨z,hz,least⟩ := minimum_end p vs ne
  refine ⟨z,hz,?_⟩
  intro x hx y hy xy zx zy
  have ax := (rep z hz x hx (fun e => r.irreflexive x (e ▸ zx))).mp zx
  have ay := (rep z hz y hy (fun e => r.irreflexive y (e ▸ zy))).mp zy
  apply (rep x hx y hy xy).mpr
  have rightX := least x hx
  have rightY := least y hy
  exact ⟨ax.1.symm.trans ay.1,by have xlo := ax.2.2; have ylo := ay.2.2; unfold meet; omega⟩

/-- A pure ordinary graph has no integrated anchors. Its rules below are
assumed to have no prerequisites on its vertex set. -/
def ordinary (r : Rules V) (w : V → Nat) : Graph V Unit :=
  ⟨r,w,[],fun _ _ => False⟩

def raised (r : Rules V) (z : V) (w : V → Nat) (v : V) :=
  w v + if r.conflict z v then 1 else 0

private theorem degree_zero (r : Rules V) (z : V) (s : List V)
    (h : ∀ x ∈ s, ¬r.conflict z x) : number (r.conflict z) s = 0 := by
  induction s with
  | nil => rfl
  | cons x xs ih => simp [number,h x (by simp),ih (fun a ha => h a (by simp [ha]))]

private theorem degree_one (r : Rules V) (z : V) (s : List V) (nd : s.Nodup)
    (one : ∀ x ∈ s, ∀ y ∈ s, r.conflict z x → r.conflict z y → x=y)
    (any : ∃ x ∈ s, r.conflict z x) : number (r.conflict z) s = 1 := by
  induction s with
  | nil => simp at any
  | cons v vs ih =>
    by_cases front : r.conflict z v
    · have tail : ∀ x ∈ vs, ¬r.conflict z x := by
        intro x hx h
        have eq := one v (by simp) x (by simp [hx]) front h
        exact (List.nodup_cons.mp nd).1 (eq ▸ hx)
      simp [number,front,degree_zero r z vs tail]
    · have ⟨x,hx,near⟩ := any
      have mem : x∈vs := (List.mem_cons.mp hx).resolve_left (fun e => front (e ▸ near))
      have tail := ih (List.nodup_cons.mp nd).2
        (fun a ha b hb => one a (by simp [ha]) b (by simp [hb])) ⟨x,mem,near⟩
      simp [number,front,tail]

private theorem weight_eq (r : Rules V) (z : V) (w : V → Nat) (s : List V) :
    cost (ordinary r (raised r z w)) s =
      cost (ordinary r w) s + number (r.conflict z) s := by
  have sum : (s.map (raised r z w)).sum = (s.map w).sum + number (r.conflict z) s := by
    induction s with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,raised,number,ih]; omega
  simpa only [cost,ordinary,number,Nat.add_zero] using sum

private def independent (r : Rules V) (s : List V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ¬r.conflict x y

private theorem relax_iff (r : Rules V) (w : V → Nat) (av s : List V)
    (free : ∀ x ∈ s, ∀ y ∈ av, ¬r.requires x y) :
    relaxed (ordinary r w) av s ↔ independent r s := by
  exact ⟨fun ok => ok.1,fun no => ⟨no,fun x hx y hy h => False.elim (free x hx y hy h)⟩⟩

private theorem cons_indep (r : Rules V) (z : V) (s : List V) :
    independent r (z::s) ↔ independent r s ∧ ∀ x ∈ s, ¬ r.conflict z x := by
  constructor
  · intro h; exact ⟨fun x hx y hy => h x (by simp [hx]) y (by simp [hy]),
      fun x hx => h z (by simp) x (by simp [hx])⟩
  · rintro ⟨ok,clear⟩ x hx y hy
    rcases List.mem_cons.mp hx with ex|mx
    · subst x
      rcases List.mem_cons.mp hy with ey|my
      · subst y; exact r.irreflexive _
      · exact clear _ my
    · rcases List.mem_cons.mp hy with ey|my
      · subst y; exact fun near => clear _ mx (r.symmetric _ _ near)
      · exact ok _ mx _ my

/-- Exact identity on a common dyadic grid, for arbitrary nonnegative weights
on the other vertices. A strict extra bit of precision handles every selected
neighbor's raised weight. -/
theorem deletion_halves (r : Rules V) (w : V → Nat) (z : V) (vs : List V) {B : Nat}
    (zero : w z=0) (nd : (z::vs).Nodup)
    (free : ∀ x ∈ z::vs, ∀ y ∈ z::vs, ¬ r.requires x y)
    (clique : CliqueNeighbors r vs z) (fits : cost (ordinary r w) vs < B) :
    mass (ordinary r w) B (z::vs) = 2 * mass (ordinary r (raised r z w)) B vs := by
  let g := ordinary r w
  let newG := ordinary r (raised r z w)
  have row (s : List V) (hs : s∈choices vs) :
      term g B (z::vs) s + term g B (z::vs) (z::s) = 2*term newG B vs s := by
    have sub := sublist_of_choice hs
    have anymem (x) (hx : x∈s) : x∈z::vs := by simp [sub.mem hx]
    have both (x) (hx : x∈z::s) : x∈z::vs := (List.mem_cons.mp hx).elim (by rintro rfl; simp) (anymem x)
    have ar := relax_iff r w (z::vs) s (fun x hx => free x (anymem x hx))
    have br := relax_iff r w (z::vs) (z::s) (fun x hx => free x (both x hx))
    have cr := relax_iff r (raised r z w) vs s
      (fun x hx y hy => free x (anymem x hx) y (by simp [hy]))
    have cw : cost g (z::s) = cost g s := by simp [g,ordinary,cost,number,zero]
    have ww : cost newG s = cost g s + number (r.conflict z) s := weight_eq ..
    dsimp only [g,newG] at cw ww ⊢
    simp only [term,ar,br,cr,cons_indep]
    by_cases ok : independent r s
    · by_cases there : ∃ x∈s, r.conflict z x
      · have none : ¬∀ x∈s, ¬r.conflict z x := fun h => there.elim (fun x ⟨hx,hc⟩ => h x hx hc)
        have single : ∀ x ∈ s, ∀ y ∈ s, r.conflict z x → r.conflict z y → x=y := by
          intro x hx y hy nx ny
          exact Classical.byContradiction (fun ne => ok x hx y hy (clique x (sub.mem hx) y (sub.mem hy) ne nx ny))
        have dg := degree_one r z s (sub.nodup (List.nodup_cons.mp nd).2) single there
        have fit := Nat.lt_of_le_of_lt (cost_mono g sub) fits
        have scale : B-cost g s = B-(cost g s+1)+1 := by omega
        simp only [ok,none,and_false,if_true,if_false,Nat.add_zero,ww,dg,units]
        rw [scale,Nat.pow_succ,Nat.mul_comm]
      · have clear : ∀ x∈s, ¬r.conflict z x := fun x hx near => there ⟨x,hx,near⟩
        rw [if_pos ok,if_pos ⟨ok,clear⟩,if_pos ok,cw,ww,degree_zero r z s clear,Nat.add_zero,Nat.two_mul]
    · simp [ok]
  unfold mass
  simp only [choices,List.map_append,List.sum_append,List.map_map,Function.comp_def]
  have sum (ss : List (List V)) (inside : ∀ s∈ss, s∈choices vs) :
      (ss.map (term g B (z::vs))).sum + (ss.map (fun s => term g B (z::vs) (z::s))).sum =
        2*(ss.map (term newG B vs)).sum := by
    induction ss with
    | nil => simp
    | cons s ss ih =>
      have a := row s (inside s (by simp))
      have b := ih (fun x hx => inside x (by simp [hx]))
      simp only [List.map_cons,List.sum_cons,Nat.mul_add]; omega
  exact sum (choices vs) (fun _ h => h)

private theorem mass_perm (g : Graph V A) {s t : List V} (pm : s.Perm t) {B : Nat}
    (fit : cost g s ≤ B) : mass g B s = mass g B t := by
  have c := KS.GradeCounts.cost_perm g pm
  have m := KS.GradeCounts.tightMass_perm g pm
  let k := B-cost g s
  have left : cost g s + k = B := by dsimp [k]; omega
  have right : cost g t + k = B := c ▸ left
  have a := mass_scale g s (B:=cost g s) k (Nat.le_refl _)
  have b := mass_scale g t (B:=cost g t) k (Nat.le_refl _)
  rw [left] at a; rw [right] at b
  change mass g (cost g s) s = mass g (cost g t) t at m
  rw [a,b,m]

/-- Starting with any ordering of an all-zero ordinary interval graph, the
smaller graph has the same remaining intervals and every neighbor raised by one. -/
theorem all_zero_smoothing (p : V → P × Interval) (r : Rules V) (w : V → Nat)
    (vs : List V) {B : Nat} (ne : vs ≠ []) (nd : vs.Nodup)
    (zeros : ∀ x ∈ vs, w x=0) (free : ∀ x ∈ vs, ∀ y ∈ vs, ¬r.requires x y)
    (rep : ∀ x ∈ vs, ∀ y ∈ vs, x ≠ y → (r.conflict x y ↔ locatedMeet (p x) (p y)))
    (precision : cost (ordinary r w) vs < B) :
    ∃ z ∈ vs, ∃ tail : List V, vs.Perm (z::tail) ∧
      mass (ordinary r w) B vs = 2*mass (ordinary r (raised r z w)) B tail := by
  obtain ⟨z,hz,cl⟩ := exists_simplicial p r vs ne rep
  let tail := vs.erase z
  have pm : vs.Perm (z::tail) := List.perm_cons_erase hz
  have small : cost (ordinary r w) tail ≤ cost (ordinary r w) vs := by
    rw [KS.GradeCounts.cost_perm _ pm]
    exact cost_mono _ (List.sublist_cons_self ..)
  have member (x) (hx : x∈z::tail) : x∈vs := pm.mem_iff.mpr hx
  refine ⟨z,hz,tail,pm,(mass_perm _ pm (Nat.le_of_lt precision)).trans ?_⟩
  exact deletion_halves r w z tail (zeros z hz) (pm.nodup_iff.mp nd)
    (fun x hx y hy => free x (member _ hx) y (member _ hy))
    (fun x hx y hy => cl x (member _ (by simp [hx])) y (member _ (by simp [hy])))
    (Nat.lt_of_le_of_lt small precision)

/-- The empty selection contributes one normalized unit on any grid. -/
theorem empty_unit (r : Rules V) (w : V → Nat) (vs : List V) (B : Nat) :
    2^B ≤ mass (ordinary r w) B vs := by
  have member : []∈choices vs := by
    induction vs with
    | nil => simp [choices]
    | cons v vs ih => exact List.mem_append_left _ ih
  have valid : relaxed (ordinary r w) vs [] := by simp [relaxed]
  have cell : term (ordinary r w) B vs []=2^B := by
    rw [term,if_pos valid]; simp [cost,ordinary,number,units]
  have le (ls : List Nat) {n : Nat} (hn : n∈ls) : n ≤ ls.sum := by
    induction ls with
    | nil => simp at hn
    | cons a rest ih =>
      rcases List.mem_cons.mp hn with rfl|h
      · simp
      · have hr := ih h; simp; omega
  rw [←cell]
  exact le _ (List.mem_map.mpr ⟨[],member,rfl⟩)

/-- Here f is the smaller graph order and B is a common power-of-two scale.
Any strict violation descends when mass halves and exactly one vertex is removed. -/
theorem violation_descends {old new B C f : Nat} (half : old=2*new)
    (unit : 2^B ≤ new) (lower : 2^(B+C) ≤ old) (upper : old < 2^(B+C)*2)
    (viol : 2^(f+1) < population old * 2^C) :
    ∃ c, C=c+1 ∧ 2^(B+c) ≤ new ∧ new < 2^(B+c)*2 ∧ 2^f < population new * 2^c := by
  cases C with
  | zero => simp only [Nat.add_zero] at upper; omega
  | succ c =>
    have pop : population old=population new := by
      rw [half]; simpa only [Nat.pow_one] using population_scale 1 new
    simp only [Nat.add_succ,Nat.pow_succ,pop] at lower upper viol
    refine ⟨c,rfl,by omega,by omega,?_⟩
    rw [←Nat.mul_assoc] at viol
    omega

/-- The all-zero branch of a least-counterexample argument. The witnesses
are the deleted interval, the remaining ordered labels, and the smaller
binade. Taking B above the sum of both families' weights yields a common
exact grid. No position carrying a directed prerequisite is treated here. -/
theorem all_zero_violation_descends (p : V → P × Interval) (r : Rules V) (w : V → Nat)
    (vs : List V) {B C : Nat} (ne : vs ≠ []) (nd : vs.Nodup)
    (zeros : ∀ x ∈ vs, w x=0) (free : ∀ x ∈ vs, ∀ y ∈ vs, ¬r.requires x y)
    (rep : ∀ x ∈ vs, ∀ y ∈ vs, x ≠ y → (r.conflict x y ↔ locatedMeet (p x) (p y)))
    (precision : cost (ordinary r w) vs < B)
    (lower : 2^(B+C) ≤ mass (ordinary r w) B vs)
    (upper : mass (ordinary r w) B vs < 2^(B+C)*2)
    (viol : 2^vs.length < population (mass (ordinary r w) B vs) * 2^C) :
    ∃ z ∈ vs, ∃ tail : List V, ∃ c : Nat, vs.Perm (z::tail) ∧ C=c+1 ∧
      2^(B+c) ≤ mass (ordinary r (raised r z w)) B tail ∧
      mass (ordinary r (raised r z w)) B tail < 2^(B+c)*2 ∧
      2^tail.length < population (mass (ordinary r (raised r z w)) B tail) * 2^c := by
  obtain ⟨z,hz,tail,pm,half⟩ := all_zero_smoothing p r w vs ne nd zeros free rep precision
  have len := pm.length_eq
  rw [List.length_cons] at len
  obtain ⟨c,eq,lo,hi,bad⟩ := violation_descends half (empty_unit r (raised r z w) tail B) lower upper
    (len ▸ viol)
  exact ⟨z,hz,tail,c,pm,eq,lo,hi,bad⟩

end
end KS.Simplicial
