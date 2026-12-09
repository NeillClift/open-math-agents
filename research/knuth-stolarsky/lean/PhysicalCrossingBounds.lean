import Crossings
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max

/-!
# Scalar replays at an arbitrary physical cut

A crossing occurrence with source value `a l` and head `t` contributes
`a l * paths p t L` to the endpoint. Seed vertex `t` with one and the
other inputs with zero. Each gate with two positive parents costs one
addition in its replay. A zero gate disappears and a copy reuses its
input. The replay can be scaled by an already constructed value.
-/
namespace KS.PhysicalCrossingBounds
open KS.Crossings
open KS.Propagation (population population_add_le)

def tally (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => tally f i + if f i then 1 else 0

def active (p : Parents) (t : Nat) (i : Nat) : Bool :=
  decide (0 < paths p t (p i false) ∧ 0 < paths p t (p i true))

def inner (p : Parents) (r i : Nat) : Bool :=
  decide (r ≤ (p i false).val ∧ r ≤ (p i true).val)

def missed (p : Parents) (r t i : Nat) : Bool :=
  inner p r i && !(active p t i)

private theorem in_old {a : Nat → Nat} {n L k : Nat} (chain : Endpoint.SiteChain n L a)
    (hk : k ≤ L) : Endpoint.SiteChain (a k) k a :=
  ⟨chain.1,rfl,fun i pos hi => chain.2.2 i pos (hi.trans hk)⟩

theorem extend {u : Nat → Nat} {k i j : Nat}
    (hu : Endpoint.SiteChain (u k) k u) (hi : i ≤ k) (hj : j ≤ k) :
    ∃ w, Endpoint.SiteChain (w (k+1)) (k+1) w ∧
      (∀ v ≤ k, w v = u v) ∧ w (k+1) = u i + u j := by
  let w (v : Nat) := if v ≤ k then u v else u i + u j
  have old (v : Nat) (hv : v ≤ k) : w v = u v := if_pos hv
  have en : w (k+1) = u i + u j := if_neg (by omega)
  refine ⟨w,⟨(old _ (by omega)).trans hu.1,rfl,?_⟩,old,en⟩
  intro v pos hv
  by_cases h : v ≤ k
  · obtain ⟨x,hx,y,hy,eq⟩ := hu.2.2 v pos h
    exact ⟨x,hx,y,hy,by rw [old _ h,old _ (by omega),old _ (by omega),eq]⟩
  · have eq : v=k+1 := by omega
    subst v
    exact ⟨i,by omega,j,by omega,by rw [old _ hi,old _ hj,en]⟩

private theorem store_replay (a : Nat → Nat) (p : Parents) {L l t : Nat}
    (chain : Endpoint.SiteChain (a L) L a) (hl : l ≤ L) (tpos : 0 < t) (i : Nat) :
    let k := l + tally (active p t) i
    ∃ u, Endpoint.SiteChain (u k) k u ∧ u l = a l ∧
      ∀ j ≤ i, 0 < paths p t j → ∃ q ≤ k, u q = a l * paths p t j := by
  induction i with
  | zero =>
    refine ⟨a, in_old chain hl, rfl,?_⟩
    intro j hj pos
    have z : paths p t j = 0 := paths_before p _ _ (by omega)
    omega
  | succ i ih =>
    obtain ⟨u,hu,base,store⟩ := ih
    let k := l + tally (active p t) i
    let x := (p i false).val
    let y := (p i true).val
    have lx : x ≤ i := Nat.le_of_lt_succ (p i false).isLt
    have ly : y ≤ i := Nat.le_of_lt_succ (p i true).isLt
    have lk : l ≤ k := Nat.le_add_right _ _
    by_cases both : 0 < paths p t x ∧ 0 < paths p t y
    · obtain ⟨qx,hx,ex⟩ := store x lx both.1
      obtain ⟨qy,hy,ey⟩ := store y ly both.2
      obtain ⟨w,hw,old,en⟩ := extend hu hx hy
      have act : active p t i = true := by simpa only [active,decide_eq_true_eq] using both
      have ck : l + tally (active p t) (i+1) = k+1 := by simp [tally,act,k,Nat.add_assoc]
      dsimp only; rw [ck]
      refine ⟨w,hw,(old _ lk).trans base,?_⟩
      intro j hj pos
      by_cases prev : j ≤ i
      · obtain ⟨q,hq,eq⟩ := store j prev pos
        exact ⟨q,by dsimp [k]; omega,(old _ hq).trans eq⟩
      · have ej : j=i+1 := by omega
        subst j
        have ne : t ≠ i+1 := by
          intro e; have := paths_before p t x (by omega); omega
        exact ⟨_,le_rfl,by rw [en,ex,ey,paths,if_neg ne,Nat.mul_add]⟩
    · have act : active p t i = false := by simpa only [active,decide_eq_false_iff_not] using both
      simp only [tally,act,Bool.false_eq_true,↓reduceIte,Nat.add_zero]
      refine ⟨u,hu,base,?_⟩
      intro j hj pos
      by_cases prev : j ≤ i
      · exact store j prev pos
      · have ej : j=i+1 := by omega
        subst j
        by_cases seed : t=i+1
        · exact ⟨l,lk,by simp [paths,seed,base]⟩
        · have eq : paths p t (i+1) = paths p t x + paths p t y := by rw [paths,if_neg seed]
          by_cases hx : 0 < paths p t x
          · have zy : paths p t y = 0 := by omega
            rw [eq,zy,Nat.add_zero]
            exact store x lx hx
          · have zx : paths p t x = 0 := by omega
            rw [eq,zx,Nat.zero_add]
            exact store y ly (by omega)

/-- An actual construction for a nonzero physical crossing term. The prefix
may be nonstar, and later nonstar gates and returns to the old side of the
cut are allowed. -/
theorem term_construction (a : Nat → Nat) (p : Parents) {L l t : Nat}
    (chain : Endpoint.SiteChain (a L) L a) (hl : l ≤ L) (tpos : 0 < t)
    (live : 0 < paths p t L) :
    ∃ k ≤ l + tally (active p t) L, ∃ u,
      Endpoint.SiteChain (a l * paths p t L) k u := by
  obtain ⟨u,hu,_,store⟩ := store_replay a p chain hl tpos L
  obtain ⟨q,hq,eq⟩ := store L le_rfl live
  exact ⟨q,hq,u,eq ▸ in_old hu hq⟩


private theorem active_inner (p : Parents) {r t i : Nat} (hr : r ≤ t) (h : active p t i = true) :
    inner p r i = true := by
  simp only [active,decide_eq_true_eq] at h
  simp only [inner,decide_eq_true_eq]
  constructor
  · by_contra! e; have := paths_before p t (p i false) (by omega); omega
  · by_contra! e; have := paths_before p t (p i true) (by omega); omega

theorem tally_partition (p : Parents) {r t : Nat} (hr : r ≤ t) (L : Nat) :
    tally (active p t) L + tally (missed p r t) L = tally (inner p r) L := by
  induction L with
  | zero => rfl
  | succ i ih =>
    simp only [tally,missed]
    by_cases ha : active p t i = true
    · have hn := active_inner p hr ha
      simp [ha,hn]; omega
    · by_cases hn : inner p r i = true <;> simp [ha,hn] <;> omega

/-- For a fixed chosen coefficient, only internal gates whose tagged
parents include a zero can double the upper comparison factor. Both seed
heads may lie anywhere at or above the cut. The bound holds even when a
later gate ignores its predecessor and the tagged sequence drops to zero. -/
theorem compare_paths (p : Parents) {r t u : Nat} (_rt : r ≤ t) (ru : r ≤ u)
    (L : Nat) : ∀ j ≤ L, paths p u j ≤ 2^(tally (missed p r t) L) * max 1 (paths p t j) := by
  induction L with
  | zero =>
    intro j hj
    have e : j=0 := by omega
    rw [e]; simp [paths,tally]; split <;> simp
  | succ i ih =>
    let H := tally (missed p r t) i
    let x := (p i false).val
    let y := (p i true).val
    let f := 2^H
    have fpos : 1 ≤ f := Nat.two_pow_pos _
    have lx : x ≤ i := Nat.le_of_lt_succ (p i false).isLt
    have ly : y ≤ i := Nat.le_of_lt_succ (p i true).isLt
    have px : paths p u x ≤ f * max 1 (paths p t x) := ih x lx
    have py : paths p u y ≤ f * max 1 (paths p t y) := ih y ly
    have more : f ≤ 2^(tally (missed p r t) (i+1)) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
    intro j hj
    by_cases old : j≤i
    · exact (ih j old).trans (Nat.mul_le_mul_right _ more)
    have e : j=i+1 := by omega
    subst j
    by_cases head : u=i+1
    · rw [paths,if_pos head]
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ (by decide)) (by omega))
    have vu : paths p u (i+1) = paths p u x + paths p u y := by rw [paths,if_neg head]
    have vt : paths p t x + paths p t y ≤ paths p t (i+1) := by
      by_cases e : t=i+1
      · have zx := paths_before p t x (by omega)
        have zy := paths_before p t y (by omega)
        rw [zx,zy]; omega
      · rw [paths,if_neg e]
    have mh (s : Nat) (h : paths p t s ≤ paths p t (i+1)) :
        f * max 1 (paths p t s) ≤ f * max 1 (paths p t (i+1)) :=
      Nat.mul_le_mul_left _ (max_le_max le_rfl h)
    by_cases hin : inner p r i = true
    · by_cases ha : active p t i = true
      · have h := ha
        simp only [active,decide_eq_true_eq] at h
        have hx : 1 ≤ paths p t x := h.1
        have hy : 1 ≤ paths p t y := h.2
        rw [max_eq_right hx] at px
        rw [max_eq_right hy] at py
        calc
          _ = _ := vu
          _ ≤ f * (paths p t x + paths p t y) := by rw [Nat.mul_add]; omega
          _ ≤ _ := Nat.mul_le_mul more (vt.trans (le_max_right _ _))
      · have hf : tally (missed p r t) (i+1) = H+1 := by simp [tally,missed,hin,ha,H]
        have bx := px.trans (mh x (by omega))
        have by' := py.trans (mh y (by omega))
        rw [vu,hf,pow_succ,Nat.mul_right_comm]
        change _ ≤ f * max 1 (paths p t (i+1)) * 2
        omega
    · have past : (p i false).val < r ∨ (p i true).val < r := by
        simp only [inner,decide_eq_true_eq] at hin; omega
      rw [vu]
      rcases past with h|h
      · have z : paths p u x = 0 := paths_before _ _ _ (by dsimp [x]; omega)
        rw [z,Nat.zero_add]
        exact (py.trans (mh y (by omega))).trans (Nat.mul_le_mul_right _ more)
      · have z : paths p u y = 0 := paths_before _ _ _ (by dsimp [y]; omega)
        rw [z,Nat.add_zero]
        exact (px.trans (mh x (by omega))).trans (Nat.mul_le_mul_right _ more)


theorem growth (a : Nat → Nat) {L : Nat} (p : Parents)
    (mono : ∀ j k, j ≤ k → k ≤ L → a j ≤ a k)
    (sums : ∀ i < L, a (i+1) = a (p i false) + a (p i true))
    (j k : Nat) (hj : j ≤ k) (hk : k ≤ L) : a k ≤ 2^(k-j) * a j := by
  induction k with
  | zero =>
    have eq : j = 0 := by omega
    simp [eq]
  | succ i ih =>
    by_cases e : j=i+1
    · simp [e]
    · have h := ih (by omega) (by omega)
      have l := mono _ i (Nat.le_of_lt_succ (p i false).isLt) (by omega)
      have r := mono _ i (Nat.le_of_lt_succ (p i true).isLt) (by omega)
      rw [sums i (by omega), show i+1-j=(i-j)+1 by omega, pow_succ,Nat.mul_right_comm]
      omega

def contribution (p : Parents) (a : Nat → Nat) (L : Nat) (e : Edge) : Nat :=
  a (source p e) * paths p (e.1+1) L

def cutSet (p : Parents) (r L : Nat) := (frontier p r L).toFinset

private theorem live (p : Parents) {r L : Nat} {e : Edge} (he : e ∈ cutSet p r L) :
    0 < paths p (e.1+1) L := by
  have ml : e ∈ frontier p r L := List.mem_toFinset.mp he
  rw [← occurrence_count p r e (frontier_crosses _ _ _ ml).1 L]
  exact List.count_pos_iff.mpr ml

theorem log_scaled {x y d : Nat} (pos : y ≠ 0) (h : x ≤ 2^d*y) :
    x.log2 ≤ d+y.log2 := by
  by_cases zx : x=0
  · simp [zx]
  · have small := (Nat.log2_lt pos).mp (Nat.lt_succ_self y.log2)
    have := h.trans_lt (Nat.mul_lt_mul_of_pos_left small (Nat.two_pow_pos d))
    rw [←Nat.pow_add] at this
    have := (Nat.log2_lt zx).mpr this
    omega

/-- Minimality in *length* suffices here. Each replay has an independently
constructed shorter physical chain and can contain other nonstar steps. -/
def Shorter (L : Nat) : Prop :=
  ∀ n k (u : Nat → Nat), k < L → Endpoint.SiteChain n k u →
    Nat.log 2 n + Nat.clog 2 (Nat.digits 2 n).sum ≤ k

theorem log_product_bound (a : Nat → Nat) (L : Nat)
    (hc : Endpoint.SiteChain (a L) L a) (bound : Nat.log 2 (a L) + Nat.clog 2 (Nat.digits 2 (a L)).sum ≤ L) :
    population (a L) * 2^(a L).log2 ≤ 2^L := by
  have pp := (Endpoint.logarithmic_iff hc).mp bound
  have val := Endpoint.entry_bounds hc L le_rfl
  have hl := log_scaled (d:=L) (x:=a L) (y:=1) (by decide) (by simpa using val.2)
  have hl' : (a L).log2 ≤ L := by simpa only [show Nat.log2 1 = 0 by decide,Nat.add_zero] using hl
  calc
    _ ≤ 2^(L-(a L).log2)*2^(a L).log2 := Nat.mul_le_mul_right _ pp
    _ = _ := by rw [←Nat.pow_add, Nat.sub_add_cancel hl']

/-- All crossing contributions have the same weighted population cap.
`m` may be any crossing occurrence used as the reference mass. -/
theorem term_cap (a : Nat → Nat) (p : Parents) {L r : Nat}
    (chain : Endpoint.SiteChain (a L) L a) (shorter : Shorter L)
    (mono : ∀ j k, j ≤ k → k ≤ L → a j ≤ a k)
    (sums : ∀ i < L, a (i+1)=a (p i false)+a (p i true))
    (rpos : 0 < r) (cut : r ≤ L) (spare : r-1+tally (inner p r) L < L)
    {e m : Edge} (he : e ∈ cutSet p r L) (hm : m ∈ cutSet p r L) :
    population (contribution p a L e) * 2^(contribution p a L m).log2 ≤
      2^(r-1+tally (inner p r) L) := by
  let t := e.1+1
  let l := source p e
  let q := tally (active p t) L
  let H := tally (missed p r t) L
  let d := r-1-l+H
  let Y := contribution p a L e
  let M := contribution p a L m
  have ce := (frontier_crosses p r L (List.mem_toFinset.mp he)).1
  have cm := (frontier_crosses p r L (List.mem_toFinset.mp hm)).1
  have hr : r ≤ t := ce.2
  have hl : l < r := ce.1
  have partition : q+H=tally (inner p r) L := tally_partition p hr L
  have tpos : 0 < t := by omega
  have lv : 0 < paths p t L := live p he
  have apos := (Endpoint.entry_bounds chain l (by omega)).1
  have yp : Y ≠ 0 := Nat.mul_ne_zero (by omega : a l ≠ 0) (by omega : paths p t L≠0)
  obtain ⟨k,hk,u,hu⟩ := term_construction a p chain (by omega : l ≤ L) tpos lv
  have kL : k < L := by change k ≤ l+q at hk; omega
  have val : u k = Y := hu.2.1
  have hu' : Endpoint.SiteChain (u k) k u := by rw [val]; exact hu
  have result := shorter _ _ _ kL hu'
  have pop := log_product_bound u k hu' result
  rw [val] at pop
  have cg := compare_paths p (t:=t) (u:=m.1+1) hr cm.2 L L le_rfl
  rw [max_eq_right lv] at cg
  have va := mono (source p m) (r-1) (by have := cm.1; omega) (by omega)
  have vg := growth a p mono sums l (r-1) (by omega) (by omega)
  have cap : M ≤ 2^d * Y := by
    change a (source p m) * paths p (m.1+1) L ≤ 2^(r-1-l+H) * (a l * paths p t L)
    rw [Nat.pow_add]
    calc
      _ ≤ (2^(r-1-l) * a l) * (2^H * paths p t L) := Nat.mul_le_mul (va.trans vg) cg
      _ = _ := by ac_rfl
  have lg := log_scaled yp cap
  have budget : k+d ≤ r-1+tally (inner p r) L := by
    change k ≤ l+q at hk
    dsimp [d]; omega
  change population Y * 2^M.log2 ≤ _
  calc
    _ ≤ population Y * 2^(d+Y.log2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) lg)
    _ = (population Y*2^Y.log2)*2^d := by rw [Nat.pow_add]; ac_rfl
    _ ≤ 2^k*2^d := Nat.mul_le_mul_right _ pop
    _ ≤ _ := by rw [←Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) budget


theorem population_sum {α : Type} (s : Finset α) (f : α → Nat) :
    population (∑ x ∈ s, f x) ≤ ∑ x ∈ s, population (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx,Finset.sum_insert hx]
    exact (population_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- A physical cut excludes a shortest-length counterexample if the
crossing count fits `2^b` and the cut frees at least `2*b` additions.
Its routing and the number of other nonstar gates are unrestricted. -/
theorem cut_bound (a : Nat → Nat) (p : Parents) {L r b : Nat}
    (chain : Endpoint.SiteChain (a L) L a) (shorter : Shorter L)
    (mono : ∀ j k, j ≤ k → k ≤ L → a j ≤ a k)
    (sums : ∀ i < L, a (i+1)=a (p i false)+a (p i true))
    (rpos : 0 < r) (cut : r ≤ L) (spare : r-1+tally (inner p r) L < L)
    (count : (cutSet p r L).card ≤ 2^b) (budget : r-1+tally (inner p r) L + 2*b ≤ L) :
    Nat.log 2 (a L) + Nat.clog 2 (Nat.digits 2 (a L)).sum ≤ L := by
  let S := cutSet p r L
  let Y := contribution p a L
  let h := r-1+tally (inner p r) L
  have eq : a L = ∑ e ∈ S, Y e := by
    simpa only [S,cutSet,Y,contribution,Nat.mul_comm] using cut_equation p a L r sums rpos cut
  have hp := (Endpoint.entry_bounds chain L le_rfl).1
  have nonempty : S.Nonempty := by
    by_contra! hem
    rw [hem,Finset.sum_empty] at eq
    omega
  obtain ⟨m,hm,top⟩ := Finset.exists_max_image S Y nonempty
  have mm := S.sum_le_card_nsmul Y (Y m) top
  rw [nsmul_eq_mul,←eq] at mm
  have my : Y m ≠ 0 := by
    intro z; rw [z,Nat.mul_zero] at mm; omega
  have bin := log_scaled my (mm.trans (Nat.mul_le_mul_right _ count))
  have sub := population_sum S Y
  rw [←eq] at sub
  have all (e : Edge) (he : e ∈ S) : population (Y e)*2^(Y m).log2 ≤ 2^h :=
    term_cap a p chain shorter mono sums rpos cut spare he hm
  have cap := S.sum_le_card_nsmul _ _ all
  rw [nsmul_eq_mul,←Finset.sum_mul] at cap
  have sc : population (a L)*2^(Y m).log2 ≤ 2^b*2^h :=
    ((Nat.mul_le_mul_right _ sub).trans cap).trans (Nat.mul_le_mul_right _ count)
  have final : population (a L)*2^(a L).log2 ≤ 2^L := calc
    _ ≤ population (a L)*2^(b+(Y m).log2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bin)
    _ = (population (a L)*2^(Y m).log2)*2^b := by rw [Nat.pow_add]; ac_rfl
    _ ≤ (2^b*2^h)*2^b := Nat.mul_le_mul_right _ sc
    _ ≤ _ := by rw [←Nat.pow_add,←Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by dsimp [h]; omega)
  have small := (Endpoint.entry_bounds chain L le_rfl).2
  have hl := log_scaled (d:=L) (x:=a L) (y:=1) (by decide) (by simpa using small)
  simp only [show Nat.log2 1=0 by decide,Nat.add_zero] at hl
  apply (Endpoint.logarithmic_iff chain).mpr
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (a L).log2)
  rwa [←Nat.pow_add,Nat.sub_add_cancel hl]

private theorem seven_cost (k : Nat) (large : 7 ≤ k) : k ≤ 2^((k-1)/2) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases tiny : k ≤ 8
    · have h : k=7 ∨ k=8 := by omega
      rcases h with rfl|rfl <;> decide
    · have prev := ih (k-2) (by omega) (by omega)
      have eq : (k-1)/2 = ((k-2-1)/2)+1 := by omega
      rw [eq,pow_succ]; omega

/-- Seven distinct live crossing occurrences are sufficient as soon as at
least one less than their number of gates is available at the cut. -/
theorem seven_crossings_of_budget (a : Nat → Nat) (p : Parents) {L r : Nat}
    (chain : Endpoint.SiteChain (a L) L a) (shorter : Shorter L)
    (mono : ∀ j k, j ≤ k → k ≤ L → a j ≤ a k)
    (sums : ∀ i < L, a (i+1)=a (p i false)+a (p i true))
    (rpos : 0 < r) (cut : r ≤ L) (many : 7 ≤ (cutSet p r L).card)
    (budget : r-1+tally (inner p r) L + ((cutSet p r L).card-1) ≤ L) :
    Nat.log 2 (a L) + Nat.clog 2 (Nat.digits 2 (a L)).sum ≤ L :=
  cut_bound a p chain shorter mono sums rpos cut (by omega) (seven_cost _ many) (by omega)


private def slots (p : Parents) (r i : Nat) : List Edge :=
  (if (p i false).val < r ∧ r ≤ i+1 then [(i,false)] else []) ++
  (if (p i true).val < r ∧ r ≤ i+1 then [(i,true)] else [])

def allCross (p : Parents) (r : Nat) : Nat → List Edge
  | 0 => []
  | i+1 => allCross p r i ++ slots p r i

theorem in_allCross (p : Parents) {r L : Nat} {e : Edge}
    (cross : crossing p r e) (hi : e.1+1 ≤ L) : e ∈ allCross p r L := by
  induction L with
  | zero => omega
  | succ i ih =>
    simp only [allCross,List.mem_append]
    by_cases h : e.1 < i
    · exact Or.inl (ih (by omega))
    · right
      obtain ⟨j,b⟩ := e
      change j+1 ≤ i+1 at hi
      change ¬j < i at h
      have eq : j=i := by omega
      subst j
      cases b <;> simp_all [crossing,source,slots]

/-- A later gate may skip its predecessor. It suffices that one of its
parents remains on the new side of this cut. -/
def OneInlet (p : Parents) (r L : Nat) : Prop :=
  ∀ i, r ≤ i → i < L → r ≤ (p i false).val ∨ r ≤ (p i true).val

theorem crossing_charge (p : Parents) {r L : Nat} (hr : 0 < r) (route : OneInlet p r L) :
    (allCross p r L).length + tally (inner p r) L + min (r-1) L ≤
      L + if r ≤ L then 1 else 0 := by
  induction L with
  | zero => simp [allCross,tally]
  | succ i ih =>
    have old := ih (fun j hj h => route j hj (by omega))
    have fl := (p i false).isLt
    have tr := (p i true).isLt
    simp only [allCross,List.length_append,tally,slots]
    by_cases before : i+1 < r
    · have n : ¬r ≤ i+1 := by omega
      rw [if_neg (show ¬r ≤ i by omega)] at old
      have ni : inner p r i = false := by simp [inner]; omega
      simp [n,ni]; omega
    · by_cases head : i+1=r
      · have x : (p i false).val < r := by omega
        rw [if_neg (show ¬r ≤ i by omega)] at old
        have y : (p i true).val < r := by omega
        have ni : inner p r i = false := by simp [inner]; omega
        simp [head,x,y,ni]; omega
      · have inside : r≤i := by omega
        have after : r≤i+1 := by omega
        have one := route i inside (by omega)
        rw [if_pos inside] at old
        by_cases x : (p i false).val < r <;> by_cases y : (p i true).val < r <;>
          simp [x,y,after,inner, Nat.le_iff_lt_or_eq] <;>
          (repeat' split) <;> omega

/-- Seven or more crossing occurrences at a cut with at most one old
parent at every later gate exclude a shortest-length violation. In
particular this applies at the last nonstar gate, for any prefix. -/
theorem seven_crossings (a : Nat → Nat) (p : Parents) {L r : Nat}
    (chain : Endpoint.SiteChain (a L) L a) (shorter : Shorter L)
    (mono : ∀ j k, j ≤ k → k ≤ L → a j ≤ a k)
    (sums : ∀ i < L, a (i+1)=a (p i false)+a (p i true))
    (rpos : 0 < r) (cut : r ≤ L) (many : 7 ≤ (cutSet p r L).card) (route : OneInlet p r L) :
    Nat.log 2 (a L) + Nat.clog 2 (Nat.digits 2 (a L)).sum ≤ L := by
  have charge := crossing_charge p rpos route
  have monoSet : cutSet p r L ⊆ (allCross p r L).toFinset := by
    intro e he
    obtain ⟨cr,hi⟩ := frontier_crosses p r L (List.mem_toFinset.mp he)
    exact List.mem_toFinset.mpr (in_allCross p cr hi)
  have card := (Finset.card_le_card monoSet).trans (List.toFinset_card_le _)
  apply seven_crossings_of_budget a p chain shorter mono sums rpos cut many
  simp [cut] at charge; omega


/-- If the cut gate skips its immediate predecessor, its two incoming
terms can be grouped at full scalar precision. Form their sum directly
after the later parent, then append the replay seeded at the cut. This
saves at least one prefix gate. -/
theorem grouped_cap (a : Nat → Nat) (p : Parents) {L i : Nat}
    (chain : Endpoint.SiteChain (a L) L a) (shorter : Shorter L)
    (mono : ∀ j k, j ≤ k → k ≤ L → a j ≤ a k)
    (sums : ∀ j < L, a (j+1)=a (p j false)+a (p j true))
    (cut : i < L) (skip : (p i false).val < i ∧ (p i true).val < i)
    (spare : i+tally (inner p (i+1)) L < L) (alive : 0 < paths p (i+1) L)
    {m : Edge} (hm : m ∈ cutSet p (i+1) L) :
    population (a (i+1)*paths p (i+1) L) * 2^(contribution p a L m).log2 ≤
      2^(i+tally (inner p (i+1)) L) := by
  let k := max (p i false).val (p i true).val
  have hk : k < i := max_lt skip.1 skip.2
  obtain ⟨w,hw,old,en⟩ := extend (in_old chain (by omega : k ≤ L))
    (le_max_left (p i false).val (p i true).val) (le_max_right (p i false).val (p i true).val)
  have base : w (k+1) = a (i+1) := en.trans (sums i cut).symm
  obtain ⟨z,hz,_,store⟩ := store_replay w p hw (le_refl _) (Nat.zero_lt_succ i) L
  obtain ⟨q,hq,eq⟩ := store L le_rfl alive
  change q ≤ k+1+tally (active p (i+1)) L at hq
  rw [base] at eq
  have part := tally_partition p (r:=i+1) (t:=i+1) le_rfl L
  have qr : q < L := by omega
  have sub := in_old hz hq
  have cap := log_product_bound z q sub (shorter _ _ _ qr sub)
  rw [eq] at cap
  have cm := (frontier_crosses p (i+1) L (List.mem_toFinset.mp hm)).1
  have cp := compare_paths p (t:=i+1) (u:=m.1+1) le_rfl cm.2 L L le_rfl
  rw [max_eq_right alive] at cp
  have sc := mono (source p m) (i+1) cm.1.le cut
  have dom : contribution p a L m ≤ 2^(tally (missed p (i+1) (i+1)) L) * (a (i+1)*paths p (i+1) L) := by
    calc
      _ ≤ a (i+1)*(2^(tally (missed p (i+1) (i+1)) L)*paths p (i+1) L) := Nat.mul_le_mul sc cp
      _ = _ := by ac_rfl
  have pos := (Endpoint.entry_bounds chain (i+1) cut).1
  have lg := log_scaled (Nat.mul_ne_zero (by omega) (Nat.ne_of_gt alive)) dom
  calc
    _ ≤ population _ * 2^(tally (missed p (i+1) (i+1)) L + (a (i+1)*paths p (i+1) L).log2) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) lg)
    _ = (population _ * 2^(a (i+1)*paths p (i+1) L).log2)*2^(tally (missed p (i+1) (i+1)) L) := by
      rw [Nat.pow_add]; ac_rfl
    _ ≤ 2^q * 2^(tally (missed p (i+1) (i+1)) L) := Nat.mul_le_mul_right _ cap
    _ ≤ _ := by rw [←Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem head_mem (p : Parents) {L i : Nat} (alive : 0 < paths p (i+1) L) (b : Bool) :
    (i,b) ∈ cutSet p (i+1) L := by
  have cross : crossing p (i+1) (i,b) := ⟨(p i b).isLt,le_rfl⟩
  have eq := occurrence_count p (i+1) (i,b) cross L
  exact List.mem_toFinset.mpr (List.count_pos_iff.mp (eq ▸ alive))

/-- The total population has at most one cap for both cut-gate occurrences
together, and one for every other live occurrence. The comparison uses any
one of the original (ungrouped) crossing masses as its unit. -/
theorem grouped_population (a : Nat → Nat) (p : Parents) {L i : Nat}
    (chain : Endpoint.SiteChain (a L) L a) (shorter : Shorter L)
    (mono : ∀ j k, j ≤ k → k ≤ L → a j ≤ a k)
    (sums : ∀ j < L, a (j+1)=a (p j false)+a (p j true))
    (cut : i < L) (skip : (p i false).val < i ∧ (p i true).val < i)
    (spare : i+tally (inner p (i+1)) L < L) (alive : 0 < paths p (i+1) L)
    {m : Edge} (hm : m ∈ cutSet p (i+1) L) :
    population (a L) * 2^(contribution p a L m).log2 ≤
      ((cutSet p (i+1) L).card-1) * 2^(i+tally (inner p (i+1)) L) := by
  let S := cutSet p (i+1) L
  let x : Edge := (i,false)
  let y : Edge := (i,true)
  let R := (S.erase x).erase y
  let Y := contribution p a L
  let Z := a (i+1)*paths p (i+1) L
  let M := 2^(Y m).log2
  let D := 2^(i+tally (inner p (i+1)) L)
  have hx : x ∈ S := head_mem p alive false
  have hy : y ∈ S.erase x := Finset.mem_erase.mpr ⟨by simp [x,y],head_mem p alive true⟩
  have eq : a L = ∑ e ∈ S, Y e := by
    simpa only [S,cutSet,Y,contribution,Nat.mul_comm] using cut_equation p a L (i+1) sums (by omega) cut
  have totals : a L = Z + ∑ e ∈ R, Y e := by
    have ex := Finset.add_sum_erase S Y hx
    have ey := Finset.add_sum_erase (S.erase x) Y hy
    have join : Y x + Y y = Z := by
      simp only [Y,x,y,Z,contribution,source,← Nat.add_mul,sums i cut]
    rw [eq,←ex,←ey,←Nat.add_assoc,join]
  have gc : population Z * M ≤ D := grouped_cap a p chain shorter mono sums cut skip spare alive hm
  have ss (e : Edge) (he : e ∈ R) : population (Y e)*M ≤ D :=
    term_cap a p chain shorter mono sums (by omega) cut (by simpa using spare)
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he)) hm
  have rc := R.sum_le_card_nsmul _ _ ss
  rw [←Finset.sum_mul,nsmul_eq_mul] at rc
  have pc := (population_add_le Z _).trans (Nat.add_le_add_left (population_sum R Y) _)
  rw [←totals] at pc
  have card : R.card+1 = S.card-1 := by
    simp only [R,Finset.card_erase_of_mem hy,Finset.card_erase_of_mem hx]
    have pos := Finset.card_pos.mpr (show (S.erase x).Nonempty from ⟨y,hy⟩)
    rw [Finset.card_erase_of_mem hx] at pos
    omega
  calc
    _ ≤ (population Z+∑ e ∈ R, population (Y e))*M := Nat.mul_le_mul_right _ pc
    _ ≤ D+R.card*D := by rw [Nat.add_mul]; exact Nat.add_le_add gc rc
    _ = _ := by change _ = (S.card-1)*D; rw [←card,Nat.succ_mul]; omega


/-- A grouped cut closes whenever its remaining number of equal caps fits
after allowance for the actual binade increase. The chosen reference mass
can be any original crossing, in particular a largest one. -/
theorem grouped_binade (a : Nat → Nat) (p : Parents) {L i b g : Nat}
    (chain : Endpoint.SiteChain (a L) L a) (shorter : Shorter L)
    (mono : ∀ j k, j ≤ k → k ≤ L → a j ≤ a k)
    (sums : ∀ j < L, a (j+1)=a (p j false)+a (p j true))
    (cut : i < L) (skip : (p i false).val < i ∧ (p i true).val < i)
    (spare : i+tally (inner p (i+1)) L < L) (alive : 0 < paths p (i+1) L)
    {m : Edge} (hm : m ∈ cutSet p (i+1) L)
    (binade : (a L).log2 ≤ (contribution p a L m).log2+b)
    (caps : ((cutSet p (i+1) L).card-1)*2^b ≤ 2^g)
    (room : i+tally (inner p (i+1)) L+g ≤ L) :
    Nat.log 2 (a L) + Nat.clog 2 (Nat.digits 2 (a L)).sum ≤ L := by
  let M := contribution p a L m
  let h := i+tally (inner p (i+1)) L
  let k := (cutSet p (i+1) L).card
  have cap : population (a L)*2^M.log2 ≤ (k-1)*2^h :=
    grouped_population a p chain shorter mono sums cut skip spare alive hm
  have total : population (a L)*2^(a L).log2 ≤ 2^L := calc
    _ ≤ population (a L)*2^(M.log2+b) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) binade)
    _ = (population (a L)*2^M.log2)*2^b := by rw [Nat.pow_add,Nat.mul_assoc]
    _ ≤ ((k-1)*2^h)*2^b := Nat.mul_le_mul_right _ cap
    _ = ((k-1)*2^b)*2^h := by ac_rfl
    _ ≤ 2^g*2^h := Nat.mul_le_mul_right _ caps
    _ ≤ _ := by rw [←Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by dsimp [h]; omega)
  have val := (Endpoint.entry_bounds chain L le_rfl).2
  have hl := log_scaled (d:=L) (x:=a L) (y:=1) (by decide) (by simpa using val)
  simp only [show Nat.log2 1=0 by decide,Nat.add_zero] at hl
  apply (Endpoint.logarithmic_iff chain).mpr
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (a L).log2)
  rwa [←Nat.pow_add,Nat.sub_add_cancel hl]

/-- At a skipped gate with four live crossings a potential violation must
reach `4 K`; with five or six it must reach `8 K`, where `K` is the
greatest power of two no larger than the greatest original crossing
contribution. These constants apply without a bound on earlier nonstar
gates and allow later nonstar gates satisfying the one-inlet condition. -/
theorem four_to_six (a : Nat → Nat) (p : Parents) {L i : Nat}
    (chain : Endpoint.SiteChain (a L) L a) (shorter : Shorter L)
    (mono : ∀ j k, j ≤ k → k ≤ L → a j ≤ a k)
    (sums : ∀ j < L, a (j+1)=a (p j false)+a (p j true))
    (cut : i < L) (skip : (p i false).val < i ∧ (p i true).val < i)
    (alive : 0 < paths p (i+1) L) (route : OneInlet p (i+1) L)
    (lo : 4 ≤ (cutSet p (i+1) L).card) (hi : (cutSet p (i+1) L).card ≤ 6)
    {m : Edge} (hm : m ∈ cutSet p (i+1) L)
    (low : a L < 2^((contribution p a L m).log2+
      (if (cutSet p (i+1) L).card=4 then 2 else 3))) :
    Nat.log 2 (a L) + Nat.clog 2 (Nat.digits 2 (a L)).sum ≤ L := by
  let k := (cutSet p (i+1) L).card
  let M := contribution p a L m
  let b := if k=4 then 1 else 2
  have t : k=4 ∨ k=5 ∨ k=6 := by dsimp [k]; omega
  have bin : (a L).log2 ≤ M.log2+b := by
    have ap := (Endpoint.entry_bounds chain L le_rfl).1
    have bound := (Nat.log2_lt (by omega : a L≠0)).mpr low
    change (a L).log2 < M.log2 + (if k=4 then 2 else 3) at bound
    by_cases e : k=4 <;> simp [b,e] at * <;> omega
  have caps : (k-1)*2^b ≤ 2^(k-1) := by
    rcases t with e|e|e <;> simp [b,e]
  have charge := crossing_charge p (Nat.zero_lt_succ i) route
  have sub : cutSet p (i+1) L ⊆ (allCross p (i+1) L).toFinset := by
    intro e he
    obtain ⟨cr,atL⟩ := frontier_crosses p (i+1) L (List.mem_toFinset.mp he)
    exact List.mem_toFinset.mpr (in_allCross p cr atL)
  have cc : k ≤ (allCross p (i+1) L).length :=
    (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  rw [if_pos (show i+1 ≤ L from cut)] at charge
  change (allCross p (i+1) L).length + tally (inner p (i+1)) L + min i L ≤ L+1 at charge
  rw [min_eq_left cut.le] at charge
  have room : i+tally (inner p (i+1)) L+(k-1) ≤ L := by omega
  exact grouped_binade a p chain shorter mono sums cut skip (by omega) alive hm bin caps room


/-- A check on vertex versus edge counting. The labelled chain is
`1,2,3,4,7,10,14,17,20,23`. At 4, both copies of its parent 2 count.
The later uses of 3 contribute one crossing each. Vertices 3 and 4 are
incomparable in the graph and both are used repeatedly. -/
private def exampleParents : Parents := fun i b =>
  let j := if i=1 then (if b then 0 else 1) else
           if i=2 then 1 else if b then (if i=5 then 3 else 2) else i
  ⟨min i j,Nat.lt_succ_of_le (min_le_left _ _)⟩

private def exampleValue (i : Nat) : Nat := [1,2,3,4,7,10,14,17,20,23][i]?.getD 0

example : (cutSet exampleParents 3 8).card = 6 ∧
    (cutSet exampleParents 3 9).card = 7 ∧
    paths exampleParents 2 3 = 0 ∧ paths exampleParents 3 2 = 0 ∧
    contribution exampleParents exampleValue 8 (2,false) = 4 ∧
    contribution exampleParents exampleValue 8 (2,true) = 4 ∧
    exampleValue 8 < 2^((contribution exampleParents exampleValue 8 (2,false)).log2+3) := by
  decide +kernel


/-- Reachability of a later seed from an earlier one implies inclusion
of their positive supports at every vertex of the remaining physical
program, including across missing-predecessor gates. -/
theorem support_transfer (p : Parents) {s t : Nat} (_spos : 0<s) (tpos : 0<t)
    (reach : 0 < paths p s t) (j : Nat) (later : 0 < paths p t j) : 0 < paths p s j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simp [paths,show t≠0 by omega] at later
    | succ i =>
      by_cases et : t=i+1
      · exact et ▸ reach
      by_cases es : s=i+1
      · simp [paths,es]
      rw [paths,if_neg et] at later
      rw [paths,if_neg es]
      by_cases left : 0 < paths p t (p i false)
      · have := ih _ (p i false).isLt left; omega
      · have := ih _ (p i true).isLt (by omega); omega

private def shiftCost (p : Parents) (l s t i : Nat) :=
  l + tally (active p s) i + if t ≤ i then 1 else 0

private def pairValue (a : Nat → Nat) (p : Parents) (l m s t j : Nat) :=
  a l * paths p s j + a m * paths p t j

private theorem store_pair (a : Nat → Nat) (p : Parents) {L l m s t : Nat}
    (chain : Endpoint.SiteChain (a L) L a) (hl : l ≤ L) (hm : m ≤ l)
    (spos : 0 < s) (st : s < t) (reach : 0 < paths p s t)
    (inlet : active p s (t-1) = false) (i : Nat) :
    let k := shiftCost p l s t i
    ∃ u, Endpoint.SiteChain (u k) k u ∧ u l = a l ∧ u m = a m ∧
      ∀ j ≤ i, 0 < paths p s j → ∃ z ≤ k, u z = pairValue a p l m s t j := by
  let V := pairValue a p l m s t
  have zeroVal (j : Nat) (z : paths p s j = 0) : V j = 0 := by
    have e : paths p t j = 0 := by
      by_contra! ne
      have := support_transfer p spos (by omega) reach j (by omega); omega
    simp [V,pairValue,z,e]
  induction i with
  | zero =>
    simp only [shiftCost,tally,Nat.add_zero,if_neg (show ¬t ≤ 0 by omega)]
    refine ⟨a,in_old chain hl,rfl,rfl,?_⟩
    intro j hj h
    have z := paths_before p s j (by omega); omega
  | succ i ih =>
    let k := shiftCost p l s t i
    let j := i+1
    let x := (p i false).val
    let y := (p i true).val
    have ix : x ≤ i := Nat.le_of_lt_succ (p i false).isLt
    have iy : y ≤ i := Nat.le_of_lt_succ (p i true).isLt
    have lk : l ≤ k := by dsimp [k,shiftCost]; omega
    obtain ⟨u,hu,oldL,oldM,known⟩ := ih
    let A := (if active p s i then 1 else 0 : Nat)
    let B := (if t=i+1 then 1 else 0 : Nat)
    have next : shiftCost p l s t (i+1) = k+A+B := by
      dsimp [k,shiftCost,tally,A,B]
      by_cases e : t=i+1 <;> by_cases lt : t≤i <;> by_cases le : t≤i+1 <;> simp [e,lt,le] <;> omega
    have record (w : Nat → Nat) (b : Nat) (size : shiftCost p l s t (i+1)=b)
        (hw : Endpoint.SiteChain (w b) b w) (keep : ∀ z ≤ k, w z = u z) (inc : k≤b)
        (newval : 0<paths p s j → ∃ z≤b, w z=V j) :
        ∃ v, Endpoint.SiteChain (v (shiftCost p l s t (i+1))) (shiftCost p l s t (i+1)) v ∧
          v l=a l ∧ v m=a m ∧ ∀ z ≤ i+1, 0<paths p s z →
            ∃ q≤shiftCost p l s t (i+1), v q=V z := by
      refine ⟨w, size ▸ hw,(keep _ lk).trans oldL,(keep _ (hm.trans lk)).trans oldM,?_⟩
      intro v hv hp
      rw [size]
      by_cases eq : v=j
      · exact eq ▸ newval (eq ▸ hp)
      · obtain ⟨z,hz,ez⟩ := known v (by dsimp [j] at eq; omega) hp
        exact ⟨z,hz.trans inc,(keep _ hz).trans ez⟩
    by_cases es : s=j
    · have et : t≠i+1 := by dsimp [j] at es; omega
      have z := paths_before p s x (by dsimp [j] at es; omega)
      have ha : active p s i = false := by simp [active,show paths p s (p i false)=0 from z]
      have size : shiftCost p l s t (i+1) = k := by simp [next,A,B,ha,et]
      apply record u k size hu (fun _ _ => rfl) le_rfl
      intro _
      have zz := paths_before p t j (by omega)
      have o : paths p s j = 1 := by dsimp [j] at *; rw [paths,if_pos es]
      exact ⟨l,lk,by simp [V,pairValue,zz,o,oldL]⟩
    have ps : paths p s j = paths p s x + paths p s y := by dsimp [j]; rw [paths,if_neg es]
    by_cases et : t=j
    · have ha : active p s i = false := by
        have e : t-1=i := by dsimp [j] at et; omega
        simpa only [e] using inlet
      have size : shiftCost p l s t (i+1) = k+1 := by
        rw [next]; simp [A,B,ha,show t=i+1 from et]
      have z1 : paths p t x=0 := paths_before p t x (by dsimp [j] at et; omega)
      have z2 : paths p t y=0 := paths_before p t y (by dsimp [j] at et; omega)
      have unit : paths p t j = 1 := by dsimp [j] at *; rw [paths,if_pos et]
      have value_eq : V j = V x+V y + a m := by simp [V,pairValue,z1,z2,unit,ps,Nat.mul_add]
      have some : 0 < paths p s x + paths p s y := by rw [←ps,←et]; exact reach
      have no : ¬ (0<paths p s x ∧ 0<paths p s y) := by simpa only [active,decide_eq_false_iff_not] using ha
      have pre : ∃ q ≤ k, u q = V x + V y := by
        by_cases hx : 0<paths p s x
        · rw [zeroVal y (by omega),Nat.add_zero]
          exact known x ix hx
        · rw [zeroVal x (by omega),Nat.zero_add]
          exact known y iy (by omega)
      obtain ⟨q,hq,eq⟩ := pre
      obtain ⟨w,hw,keep,en⟩ := extend hu hq (hm.trans lk)
      apply record w _ size hw keep (by omega)
      exact fun _ => ⟨_,le_rfl,by rw [en,eq,oldM,value_eq]⟩
    · have no : t≠i+1 := et
      have pt : paths p t j = paths p t x + paths p t y := by dsimp [j]; rw [paths,if_neg et]
      have value_eq : V j = V x+V y := by simp only [V,pairValue,ps,pt,Nat.mul_add]; omega
      by_cases both : active p s i = true
      · have size : shiftCost p l s t (i+1)=k+1 := by simp [next,A,B,both,no]
        have axy : 0<paths p s x ∧ 0<paths p s y := by simpa only [active,decide_eq_true_eq] using both
        obtain ⟨qx,hx,ex⟩ := known x ix axy.1
        obtain ⟨qy,hy,ey⟩ := known y iy axy.2
        obtain ⟨w,hw,keep,en⟩ := extend hu hx hy
        apply record w _ size hw keep (by omega)
        exact fun _ => ⟨_,le_rfl,by rw [en,ex,ey,value_eq]⟩
      · have size : shiftCost p l s t (i+1)=k := by simp [next,A,B,both,no]
        apply record u _ size hu (fun _ _ => rfl) le_rfl
        intro hpos
        have one : ¬(0<paths p s x ∧ 0<paths p s y) := by simpa only [active,decide_eq_true_eq] using both
        rw [value_eq]
        by_cases hx : 0<paths p s x
        · rw [zeroVal y (by omega),Nat.add_zero]
          exact known x ix hx
        · rw [zeroVal x (by omega),Nat.zero_add]
          exact known y iy (by omega)

/-- A pair of crossing terms with nested sources and a positive path from
the earlier seed to the later injection costs at most one more addition
than the single earlier replay. -/
theorem paired_construction (a : Nat → Nat) (p : Parents) {L l m s t : Nat}
    (chain : Endpoint.SiteChain (a L) L a) (hl : l ≤ L) (hm : m ≤ l)
    (spos : 0 < s) (st : s < t) (reach : 0 < paths p s t)
    (inlet : active p s (t-1) = false) (live : 0 < paths p s L) :
    ∃ k ≤ l+tally (active p s) L+1, ∃ u,
      Endpoint.SiteChain (a l * paths p s L + a m * paths p t L) k u := by
  obtain ⟨u,hu,_,_,stored⟩ := store_pair a p chain hl hm spos st reach inlet L
  obtain ⟨q,hq,eq⟩ := stored L le_rfl live
  refine ⟨q,?_,u,?_⟩
  · dsimp [shiftCost] at hq; split at hq <;> omega
  · change Endpoint.SiteChain (pairValue a p l m s t L) q u
    rw [←eq]; exact in_old hu hq


/-- If the later occurrence has no larger source index and receives the
earlier seed, its combined term meets the common cap as soon as its
binade pays for the extra injection. The two indices distinguish parent
occurrences even at a doubling. -/
theorem paired_cap (a : Nat → Nat) (p : Parents) {L r : Nat}
    (chain : Endpoint.SiteChain (a L) L a) (shorter : Shorter L)
    {e f m : Edge} (he : e ∈ cutSet p r L) (hf : f ∈ cutSet p r L)
    (order : e.1 < f.1) (nested : source p f ≤ source p e)
    (reach : 0 < paths p (e.1+1) (f.1+1))
    (room : source p e+tally (active p (e.1+1)) L+1 < L)
    (advance : source p e+tally (active p (e.1+1)) L+1+(contribution p a L m).log2 ≤
      r-1+tally (inner p r) L+(contribution p a L e+contribution p a L f).log2) :
    population (contribution p a L e+contribution p a L f)*2^(contribution p a L m).log2 ≤
       2^(r-1+tally (inner p r) L) := by
  let s := e.1+1
  let t := f.1+1
  have ec := frontier_crosses p r L (List.mem_toFinset.mp he)
  have fc := frontier_crosses p r L (List.mem_toFinset.mp hf)
  have sourceOld := fc.1.1
  have after := ec.1.2
  have sourceL := ec.1.1.trans_le (after.trans ec.2)
  have zero : paths p s (source p f)=0 := paths_before p _ _ (by dsimp [s]; omega)
  have inactive : active p s (t-1)=false := by
    rcases f with ⟨i,b⟩
    change active p s i = false
    cases b <;> simp only [source] at zero <;> simp [active,zero]
  obtain ⟨k,hk,u,hu⟩ := paired_construction a p chain sourceL.le nested (Nat.zero_lt_succ e.1)
    (Nat.succ_lt_succ order) reach inactive (live p he)
  change k ≤ source p e+tally (active p (e.1+1)) L+1 at hk
  let Y := contribution p a L e+contribution p a L f
  let M := contribution p a L m
  let h := r-1+tally (inner p r) L
  have eY : u k = Y := hu.2.1
  have site : Endpoint.SiteChain (u k) k u := by rw [eY]; exact hu
  have sub := log_product_bound u k site (shorter _ _ _ (by omega) site)
  rw [eY] at sub
  have cap : k+M.log2 ≤ h+Y.log2 := by
    change source p e+tally (active p (e.1+1)) L+1+M.log2 ≤ h+Y.log2 at advance
    omega
  change population Y*2^M.log2 ≤ 2^h
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos Y.log2)
  calc
    _ = (population Y*2^Y.log2)*2^M.log2 := Nat.mul_right_comm _ _ _
    _ ≤ 2^k*2^M.log2 := Nat.mul_le_mul_right _ sub
    _ ≤ _ := by rw [←Nat.pow_add,←Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) cap

/-- A maximum-reference test that closes even the high binade at six
crossings. Four caps suffice when two later nested injections together
fit one cap. Their extra addition is costed in `advance`. -/
theorem six_paired (a : Nat → Nat) (p : Parents) {L i : Nat}
    (chain : Endpoint.SiteChain (a L) L a) (shorter : Shorter L)
    (mono : ∀ j k, j ≤ k → k ≤ L → a j ≤ a k)
    (sums : ∀ j < L, a (j+1)=a (p j false)+a (p j true))
    (cut : i<L) (skip : (p i false).val < i ∧ (p i true).val < i)
    (alive : 0<paths p (i+1) L) (route : OneInlet p (i+1) L)
    (six : (cutSet p (i+1) L).card=6)
    {e f m : Edge} (he : e ∈ cutSet p (i+1) L) (hf : f ∈ cutSet p (i+1) L)
    (hm : m ∈ cutSet p (i+1) L)
    (maximal : ∀ z ∈ cutSet p (i+1) L, contribution p a L z ≤ contribution p a L m)
    (later : i < e.1) (order : e.1 < f.1) (nested : source p f ≤ source p e)
    (reach : 0 < paths p (e.1+1) (f.1+1))
    (advance : source p e+tally (active p (e.1+1)) L+1+(contribution p a L m).log2 ≤
      i+tally (inner p (i+1)) L+(contribution p a L e+contribution p a L f).log2) :
    Nat.log 2 (a L) + Nat.clog 2 (Nat.digits 2 (a L)).sum ≤ L := by
  let S := cutSet p (i+1) L
  let Y := contribution p a L
  let x : Edge := (i,false)
  let y : Edge := (i,true)
  let A := a (i+1)*paths p (i+1) L
  let h := i+tally (inner p (i+1)) L
  let D := 2^h
  let M := Y m
  have charge := crossing_charge p (Nat.zero_lt_succ i) route
  rw [if_pos (show i+1 ≤ L from cut)] at charge
  change (allCross p (i+1) L).length + tally (inner p (i+1)) L + min i L ≤ L+1 at charge
  rw [min_eq_left cut.le] at charge
  have subSet : S ⊆ (allCross p (i+1) L).toFinset := by
    intro z hz
    obtain ⟨cr,toL⟩ := frontier_crosses p (i+1) L (List.mem_toFinset.mp hz)
    exact List.mem_toFinset.mpr (in_allCross p cr toL)
  have clen := (Finset.card_le_card subSet).trans (List.toFinset_card_le _)
  have cs : S.card=6 := six
  have room : h+5≤L := by dsimp [h]; omega
  have spare : i+tally (inner p (i+1)) L < L := by change h < L; omega
  have ec := (frontier_crosses p (i+1) L (List.mem_toFinset.mp he)).1
  have bound := tally_partition p ec.2 L
  have before := ec.1
  have pc : population (Y e+Y f)*2^M.log2 ≤ D :=
    paired_cap a p chain shorter he hf order nested reach (by omega) (by simpa using advance)
  have firstCap : population A * 2^M.log2 ≤ D := grouped_cap a p chain shorter mono sums cut skip spare alive hm
  have hx : x ∈ S := head_mem p alive false
  have hy : y ∈ S.erase x := Finset.mem_erase.mpr ⟨by simp [x,y],head_mem p alive true⟩
  have ne1 (z : Edge) (hz : i < z.1) : z ≠ x ∧ z ≠ y :=
    ⟨fun eq => by subst z; simp_all [x],
     fun eq => by subst z; simp_all [y]⟩
  have ne2 : f ≠ e := fun eq => by subst f; omega
  let R := (((S.erase x).erase y).erase e).erase f
  have eR : e ∈ (S.erase x).erase y := Finset.mem_erase.mpr
    ⟨(ne1 e later).2,Finset.mem_erase.mpr ⟨(ne1 e later).1,he⟩⟩
  have fR : f ∈ ((S.erase x).erase y).erase e := Finset.mem_erase.mpr
    ⟨ne2,Finset.mem_erase.mpr ⟨(ne1 f (later.trans order)).2,
    Finset.mem_erase.mpr ⟨(ne1 f (later.trans order)).1,hf⟩⟩⟩
  have card : R.card=2 := by
    simp only [R,Finset.card_erase_of_mem fR,Finset.card_erase_of_mem eR,
      Finset.card_erase_of_mem hy,Finset.card_erase_of_mem hx,cs]
  have eq : a L=∑ v ∈ S, Y v := by
    simpa only [S,cutSet,Y,contribution,Nat.mul_comm] using cut_equation p a L (i+1) sums (by omega) cut
  have total : a L = A+(Y e+Y f)+(∑ z ∈ R, Y z) := by
    have ex := Finset.add_sum_erase S Y hx
    have ey := Finset.add_sum_erase (S.erase x) Y hy
    have ee := Finset.add_sum_erase ((S.erase x).erase y) Y eR
    have ef := Finset.add_sum_erase (((S.erase x).erase y).erase e) Y fR
    have join : Y x+Y y=A := by
      simp only [Y,x,y,A,contribution,source,←Nat.add_mul,sums i cut]
    rw [eq,←ex,←ey,←ee,←ef,←join]; simp only [R,Nat.add_assoc]
  have bc (z : Edge) (hz : z ∈ R) : population (Y z)*2^M.log2 ≤ D :=
    term_cap a p chain shorter mono sums (by omega) cut (by simpa using spare)
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)))) hm
  have others := R.sum_le_card_nsmul _ _ bc
  rw [←Finset.sum_mul,nsmul_eq_mul,card] at others
  have pop : population (a L) ≤ population A+population (Y e+Y f)+(∑ z ∈ R, population (Y z)) := by
    rw [total]; exact (population_add_le _ _).trans (Nat.add_le_add (population_add_le _ _) (population_sum R Y))
  have four : population (a L)*2^M.log2 ≤ 4*D := by
    have sum := Nat.mul_le_mul_right (2^M.log2) pop
    rw [Nat.add_mul,Nat.add_mul] at sum; omega
  have tensor := S.sum_le_card_nsmul Y M maximal
  rw [←eq,nsmul_eq_mul,cs] at tensor
  have apos := (Endpoint.entry_bounds chain L le_rfl).1
  have mp : M ≠ 0 := by intro z; rw [z,Nat.mul_zero] at tensor; omega
  have bin := log_scaled (d:=3) mp (tensor.trans (Nat.mul_le_mul_right M (by decide : 6 ≤ 2^3)))
  have final : population (a L)*2^(a L).log2 ≤ 2^L := calc
    _ ≤ population (a L)*2^(3+M.log2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bin)
    _ = (population (a L)*2^M.log2)*8 := by
      rw [Nat.pow_add,Nat.mul_comm (2^3)]; exact (Nat.mul_assoc _ _ _).symm
    _ ≤ (4*D)*8 := Nat.mul_le_mul_right _ four
    _ = 2^(h+5) := by rw [Nat.pow_add]; change 4*2^h*8=2^h*32; omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) room
  apply (Endpoint.logarithmic_iff chain).mpr
  have size := (Endpoint.entry_bounds chain L le_rfl).2
  have hl := log_scaled (d:=L) (x:=a L) (y:=1) (by decide) (by simpa using size)
  simp only [show Nat.log2 1=0 by decide,Nat.add_zero] at hl
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (a L).log2)
  rwa [←Nat.pow_add,Nat.sub_add_cancel hl]

end KS.PhysicalCrossingBounds
