import PhysicalCrossingBounds
import Mathlib.Order.Interval.Finset.Nat

/-! Decompose a skipped block along its larger-parent edges. The parent
slots can be given in either order. The base program copies larger parents
inside the block and retains every other addition. -/
namespace KS.PhysicalLayers
open KS.Crossings KS.PhysicalCrossingBounds
open KS.Propagation (population population_add_le)
noncomputable section
open Classical

def big (p : Parents) (i : Nat) := max (p i false).val (p i true).val
def side (p : Parents) (i : Nat) := min (p i false).val (p i true).val

theorem bounds (p : Parents) (i : Nat) : side p i ≤ big p i ∧ big p i ≤ i := by
  have x := (p i false).isLt
  have y := (p i true).isLt
  simp only [side,big]; omega

theorem split_pair (p : Parents) (i : Nat) (f : Nat→Nat) :
    f (big p i)+f (side p i) = f (p i false)+f (p i true) := by
  unfold big side
  by_cases le : (p i true).val≤(p i false).val
  · rw [max_eq_left le,min_eq_right le]
  · have lt : (p i false).val≤(p i true).val := by omega
    rw [max_eq_right lt,min_eq_left lt,Nat.add_comm]

def base (p : Parents) (k r : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => if k≤i ∧ i<r then base p k r (big p i)
    else base p k r (p i false) + base p k r (p i true)
termination_by i => i
decreasing_by all_goals first | exact Nat.lt_succ_of_le (bounds p _).2 | exact (p _ _).isLt

private theorem same_prefix (a : Nat→Nat) (p : Parents) {k r L : Nat} (start : a 0=1)
    (gates : ∀ i<L, a (i+1)=a (p i false)+a (p i true)) (kL : k≤L) :
    ∀ j≤k, base p k r j = a j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => intro _; simpa [base] using start.symm
    | succ i =>
      intro h
      rw [base,if_neg (by omega),gates i (by omega),
        ih _ (p i false).isLt (by have := (p i false).isLt; omega),
        ih _ (p i true).isLt (by have := (p i true).isLt; omega)]

private theorem base_pos (p : Parents) (k r i : Nat) : 0<base p k r i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [base]
    | succ i =>
      rw [base]
      split
      · exact ih _ (Nat.lt_succ_of_le (bounds p i).2)
      · have := ih _ (p i false).isLt; omega

/-- All values in the skipped block have at most one skipped parent. -/
theorem sides_in_prefix (a : Nat→Nat) (p : Parents) {k r L : Nat} (cut : r<L) (inc : StrictMono a)
    (gates : ∀ i<L, a (i+1)=a (p i false)+a (p i true)) (major : big p r=k) :
    ∀ i<r, side p i ≤ k := by
  have head : a (r+1) ≤ a k+a k := by
    rw [gates r cut,←split_pair p r a,major]
    exact Nat.add_le_add_left (inc.monotone (major ▸ (bounds p r).1)) _
  intro i ir
  have strict := inc (show i+1<r+1 by omega)
  rw [gates i (by omega),←split_pair p i a] at strict
  have s := inc.monotone (bounds p i).1
  by_contra! no
  have t := inc no; omega

/-- A collapsed bypass value stays above half the largest retained prefix
value, even if the bypass starts with another nonstar gate. -/
theorem base_large (a : Nat→Nat) (p : Parents) {k r L : Nat} (cut : r<L) (kr : k<r)
    (start : a 0=1) (inc : StrictMono a)
    (gates : ∀ i<L, a (i+1)=a (p i false)+a (p i true)) :
    ∀ x, k<x → x≤r → a k < 2*base p k r x := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    cases x with
    | zero => omega
    | succ i =>
      intro low hi
      rw [base,if_pos (by omega)]
      have old := (bounds p i).2
      by_cases first : big p i≤k
      · rw [same_prefix a p start gates (by omega) _ first]
        have lt := inc low
        rw [gates i (by omega),←split_pair p i a] at lt
        have t := inc.monotone (bounds p i).1
        omega
      · exact ih _ (by omega) (by omega) (by omega)

/-- The physical endpoint is within a factor of four of the collapsed base,
uniformly in the wiring before and after the skipped block. -/
theorem base_factor (a : Nat→Nat) (p : Parents) {k r L : Nat} (cut : r<L) (kr : k<r)
    (start : a 0=1) (inc : StrictMono a)
    (gates : ∀ i<L, a (i+1)=a (p i false)+a (p i true)) (major : big p r=k) :
    ∀ x≤L, a x ≤ 4*base p k r x := by
  have head : a (r+1) ≤ a k+a k := by
    rw [gates r cut,←split_pair p r a,major]
    exact Nat.add_le_add_left (inc.monotone (major ▸ (bounds p r).1)) _
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro within
    by_cases pref : x≤k
    · rw [same_prefix a p start gates (by omega) _ pref]; omega
    by_cases bypass : x≤r
    · have large := base_large a p cut kr start inc gates x (by omega) bypass
      have small := inc (show x<r+1 by omega)
      omega
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x≠0)
    rw [base,if_neg (by omega),gates i (by omega)]
    have l := ih _ (p i false).isLt (by have := (p i false).isLt; omega)
    have u := ih _ (p i true).isLt (by have := (p i true).isLt; omega)
    omega

/-- Each erased gate contributes its side input times the number of paths
from its head to the endpoint. The coefficients use the original graph. -/
theorem layers_identity (a : Nat→Nat) (p : Parents) {k r L : Nat} (cut : r<L)
    (kr : k<r) (start : a 0=1) (inc : StrictMono a)
    (gates : ∀ i<L, a (i+1)=a (p i false)+a (p i true)) (major : big p r=k) :
    ∀ x≤L, a x = base p k r x + ∑ i∈Finset.Ico k r, a (side p i)*paths p (i+1) x := by
  let m := Finset.Ico k r
  let fee := fun i => a (side p i)
  have unfoldAt (i j) : paths p (i+1) (j+1) =
      (if i=j then 1 else 0) + paths p (i+1) (p j false) + paths p (i+1) (p j true) := by
    by_cases e : i=j
    · subst j
      simp [paths,paths_before p _ _ (p i false).isLt,paths_before p _ _ (p i true).isLt]
    · simp [paths,e]
  have step (j) : (∑ i∈m, fee i*paths p (i+1) (j+1)) =
    (if j∈m then fee j else 0) + (∑ i∈m, fee i*paths p (i+1) (p j false)) +
      (∑ i∈m, fee i*paths p (i+1) (p j true)) := by
    simp only [unfoldAt,Nat.mul_add,Finset.sum_add_distrib,mul_ite,Nat.mul_one,Nat.mul_zero]
    rw [Finset.sum_ite_eq']
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro within
    cases x with
    | zero =>
      simp [base,paths,start]
    | succ i =>
      change a (i+1)=base p k r (i+1)+(∑ j∈m, fee j*paths p (j+1) (i+1))
      rw [step,base,gates i (by omega)]
      have l := ih _ (p i false).isLt (by have := (p i false).isLt; omega)
      have u := ih _ (p i true).isLt (by have := (p i true).isLt; omega)
      change a _=base p k r _+(∑ j∈m, fee j*paths p (j+1) (p i false)) at l
      change a _=base p k r _+(∑ j∈m, fee j*paths p (j+1) (p i true)) at u
      by_cases erased : k≤i ∧ i<r
      · have member : i∈m := Finset.mem_Ico.mpr erased
        rw [if_pos erased,if_pos member]
        have same := same_prefix a p start gates (r:=r) (by omega : k≤L) _ (sides_in_prefix a p cut inc gates major i erased.2)
        have pair := split_pair p i (base p k r)
        rw [same] at pair
        dsimp [fee] at *
        omega
      · rw [if_neg erased,if_neg (show i∉m from fun h => erased (Finset.mem_Ico.mp h))]
        omega

private def used (k r i : Nat) := i-(min i r-k)

private theorem base_program (p : Parents) (k r i : Nat) :
    ∃ u : Nat→Nat, KS.Endpoint.SiteChain (u (used k r i)) (used k r i) u ∧
      ∀ j≤i, ∃ z≤used k r i, u z=base p k r j := by
  induction i with
  | zero => exact ⟨fun _ => 1,⟨rfl,rfl,by intro i low hi; simp [used] at hi; omega⟩,by simp [used,base]⟩
  | succ i ih =>
    obtain ⟨u,chain,store⟩ := ih
    by_cases er : k≤i ∧ i<r
    · have eq : used k r (i+1)=used k r i := by dsimp [used]; omega
      rw [eq]
      refine ⟨u,chain,?_⟩
      intro j hj
      by_cases prev : j≤i
      · exact store j prev
      · have atGate : j=i+1 := by omega
        rw [atGate,base,if_pos er]
        exact store _ (bounds p i).2
    · have eq : used k r (i+1)=used k r i+1 := by dsimp [used]; omega
      rw [eq]
      obtain ⟨x,hx,ex⟩ := store _ (Nat.le_of_lt_succ (p i false).isLt)
      obtain ⟨y,hy,ey⟩ := store _ (Nat.le_of_lt_succ (p i true).isLt)
      obtain ⟨v,chain',agree,out⟩ := KS.PhysicalCrossingBounds.extend chain hx hy
      refine ⟨v,chain',?_⟩
      intro j hj
      by_cases prev : j≤i
      · obtain ⟨z,hz,id⟩ := store j prev
        exact ⟨z,by omega,(agree z hz).trans id⟩
      · have atGate : j=i+1 := by omega
        exact ⟨_,le_rfl,by rw [atGate,base,if_neg er,out,ex,ey]⟩

theorem base_construct (p : Parents) {k r L : Nat} (cut : r≤L) :
    ∃ d≤L-(r-k), ∃ u, KS.Endpoint.SiteChain (base p k r L) d u := by
  obtain ⟨v,h,known⟩ := base_program p k r L
  obtain ⟨d,hd,e⟩ := known L le_rfl
  refine ⟨d,by simpa [used,Nat.min_eq_right cut] using hd,v,h.1,e,?_⟩
  exact fun i hi lim => h.2.2 i hi (lim.trans hd)

/-- At a seed within the bypass, paths cannot already have two positive
parents before the first retained output after the bypass. -/
private theorem initial_zero (p : Parents) {k r s : Nat} (lo : k<s) (major : big p r=k)
    (sideBound : ∀ i<r, side p i≤k) {i : Nat} (hi : i≤r) :
    active p s i=false := by
  have small : side p i≤k := by
    by_cases same : i=r
    · subst i; exact major ▸ (bounds p r).1
    · exact sideBound _ (by omega)
  have born := paths_before p s (side p i) (by omega)
  simp only [active,decide_eq_false_iff_not]
  by_cases h : (p i false).val≤(p i true).val
  · simp only [side,min_eq_left h] at born; omega
  · simp only [side,min_eq_right (by omega : (p i true).val≤(p i false).val)] at born; omega

private theorem tally_le (f : Nat→Bool) : ∀ i, tally f i ≤ i
  | 0 => Nat.le_refl _
  | i+1 => by rw [tally]; have := tally_le f i; split <;> omega

private theorem tally_mono (f : Nat→Bool) : Monotone (tally f) :=
  monotone_nat_of_le_succ (fun i => by simp only [tally]; omega)

private def stalled (p : Parents) (r s i : Nat) : Bool := decide (r<i) && !active p s i

private theorem split_cost (p : Parents) {k r s : Nat} (lo : k<s) (major : big p r=k)
    (sideBound : ∀ i<r, side p i≤k) (i : Nat) :
    tally (active p s) i + tally (stalled p r s) i = i-(r+1) := by
  induction i with
  | zero => simp [tally]
  | succ i ih =>
    simp only [tally,stalled]
    by_cases low : i≤r
    · simp [initial_zero p lo major sideBound low,show ¬r<i by omega]; omega
    · by_cases h : active p s i = true <;> simp [h,show r<i by omega] <;> omega

private theorem compare_actual (a : Nat→Nat) (p : Parents) {k r L s : Nat}
    (cut : r<L) (inc : StrictMono a) (gates : ∀ i<L, a (i+1)=a (p i false)+a (p i true))
    (major : big p r=k) (i : Nat) (within : i≤L) :
    a i ≤ (2*a k)*2^(tally (stalled p r s) i) * max 1 (paths p s i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have head : a (r+1) ≤ 2*a k := by
      rw [gates r cut,←split_pair p r a,major]
      have z := inc.monotone (major ▸ (bounds p r).1); omega
    by_cases early : i≤r+1
    · have small := (inc.monotone early).trans head
      have pos : 1≤2^(tally (stalled p r s) i) := Nat.two_pow_pos _
      have m : 1≤max 1 (paths p s i) := le_max_left ..
      exact small.trans ((Nat.le_mul_of_pos_right _ pos).trans (Nat.le_mul_of_pos_right _ m))
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
    let x := (p j false).val
    let y := (p j true).val
    have xj : x≤j := Nat.le_of_lt_succ (p j false).isLt
    have yj : y≤j := Nat.le_of_lt_succ (p j true).isLt
    let M := 2*a k*2^(tally (stalled p r s) j)
    have atParent (v : Nat) (hj : v≤j) : a v ≤ M*max 1 (paths p s v) := by
      exact (ih v (by omega) (by omega)).trans <| Nat.mul_le_mul_right _ <| Nat.mul_le_mul_left _ <|
        Nat.pow_le_pow_right (by decide) (tally_mono _ hj)
    have hx := atParent x xj
    have hy := atParent y yj
    by_cases born : s=j+1
    · subst s
      have zx := paths_before p (j+1) x (by omega)
      have zy := paths_before p (j+1) y (by omega)
      have nx : active p (j+1) j=false := by
        apply decide_eq_false
        intro h
        change 0<paths p (j+1) x ∧ 0<paths p (j+1) y at h
        omega
      have st : stalled p r (j+1) j=true := by simp [stalled,nx,show r<j by omega]
      simp only [zx,zy,Nat.max_eq_left (Nat.zero_le _),Nat.mul_one] at hx hy
      rw [gates j (by omega),tally,if_pos st,Nat.pow_succ]
      have same : paths p (j+1) (j+1)=1 := by simp [paths]
      rw [same,Nat.max_self,Nat.mul_one,←Nat.mul_assoc]
      change a x+a y≤M*2
      omega
    have eq : paths p s (j+1)=paths p s x+paths p s y := by rw [paths,if_neg born]
    rw [gates j (by omega),eq,tally]
    by_cases act : active p s j=true
    · have h : 0<paths p s x ∧ 0<paths p s y := of_decide_eq_true act
      simp only [Nat.max_eq_right h.1,Nat.max_eq_right h.2] at hx hy
      have st : stalled p r s j=false := by simp [stalled,act]
      simp only [st,Bool.false_eq_true,if_false,Nat.add_zero,Nat.max_eq_right (by omega : 1≤paths p s x+paths p s y),Nat.mul_add]
      exact Nat.add_le_add hx hy
    · have st : stalled p r s j=true := by simp [stalled,show r<j by omega,Bool.eq_false_iff.mpr act]
      rw [if_pos st,Nat.pow_succ,←Nat.mul_assoc]
      change a x+a y ≤ (M*2)*max 1 (paths p s x+paths p s y)
      have left := Nat.mul_le_mul_left M (max_le_max_left 1 (Nat.le_add_right (paths p s x) (paths p s y)))
      have right := Nat.mul_le_mul_left M (max_le_max_left 1 (Nat.le_add_left (paths p s y) (paths p s x)))
      rw [Nat.mul_two,Nat.add_mul]
      exact Nat.add_le_add (hx.trans left) (hy.trans right)

private theorem transported (n value d h : Nat) (a : Nat → Nat)
    (chain : KS.Endpoint.SiteChain value d a) (short : Shorter h) (earlier : d<h)
    {z : Nat} (ratio : n≤2^z*value) :
    population value * 2^n.log2 ≤ 2^(d+z) := by
  have en := chain.2.1
  have real : KS.Endpoint.SiteChain (a d) d a := by rwa [en]
  have good := log_product_bound a d real (short _ d a earlier real)
  rw [en] at good
  have pos := (KS.Endpoint.entry_bounds chain d le_rfl).1
  rw [en] at pos
  have bin := log_scaled (by omega : value≠0) ratio
  calc _ ≤ population value*2^(z+value.log2) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bin)
       _ = population value*2^value.log2*2^z := by rw [Nat.pow_add]; ac_rfl
       _ ≤ 2^d*2^z := Nat.mul_le_mul_right _ good
       _ = _ := (Nat.pow_add ..).symm

private theorem layer_cap (a : Nat→Nat) (p : Parents) {k r L i : Nat} (cut : r<L)
    (chain : KS.Endpoint.SiteChain (a L) L a) (short : Shorter L) (inc : StrictMono a)
    (gates : ∀ i<L, a (i+1)=a (p i false)+a (p i true)) (major : big p r=k)
    (ki : k≤i) (ir : i<r) :
    population (a (side p i)*paths p (i+1) L)*2^(a L).log2 ≤ 2^(L-(r-k)) := by
  let l := side p i
  let t := i+1
  let H := tally (stalled p r t) L
  let q := tally (active p t) L
  have sideBound := sides_in_prefix a p cut inc gates major
  have oldIndex : l≤k := sideBound _ ir
  have costs : q+H=L-(r+1) := split_cost p (by dsimp [t]; omega : k<t) major sideBound L
  by_cases alive : 0 < paths p t L
  · obtain ⟨d,size,u,program⟩ := term_construction a p chain (by omega : l≤L) (by dsimp [t]; omega : 0<t) alive
    change d≤l+q at size
    have baseSize := growth a (L:=L) p (fun x y xy _ => inc.monotone xy) gates l k oldIndex (by omega)
    have lookup := compare_actual a p (s:=t) cut inc gates major L le_rfl
    rw [Nat.max_eq_right alive] at lookup
    have ratio : a L≤2^(1+(k-l)+H)*(a l*paths p t L) := calc
      _ ≤ (2*a k)*2^H*paths p t L := lookup
      _ ≤ (2*(2^(k-l)*a l))*2^H*paths p t L :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ baseSize))
      _ = _ := by rw [Nat.pow_add,Nat.pow_add,Nat.pow_one]; ac_rfl
    exact (transported (a L) _ d L u program short (by omega) ratio).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  · have zero : paths p (i+1) L=0 := by dsimp [t] at alive; omega
    simp [zero]

/-- Collapse a skip into its retained ancestor plus one replay per side
operand. This version permits the sharper base factor when the wiring
provides one. It imposes no chronological assumption after the skip. -/
theorem collapse_bound (a : Nat→Nat) (p : Parents) {k r L e : Nat} (cut : r<L) (kr : k<r)
    (chain : KS.Endpoint.SiteChain (a L) L a) (short : Shorter L) (inc : StrictMono a)
    (gates : ∀ i<L, a (i+1)=a (p i false)+a (p i true)) (major : big p r=k)
    (ratio : a L≤2^e*base p k r L) (budget : 2^e+(r-k)≤2^(r-k)) :
    Nat.log 2 (a L)+Nat.clog 2 (Nat.digits 2 (a L)).sum ≤ L := by
  let b := r-k
  let C := 2^(a L).log2
  let unit := 2^(L-b)
  let ys := Finset.Ico k r
  let f := fun i => a (side p i)*paths p (i+1) L
  obtain ⟨d,len,u,real⟩ := base_construct p (k:=k) cut.le
  have bp := transported (a L) _ d L u real short (by omega) ratio
  have bp' : population (base p k r L)*C ≤ 2^e*unit := by
    apply bp.trans
    rw [Nat.mul_comm,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [b]; omega)
  have all (i) (hi : i∈ys) : population (f i)*C ≤ unit :=
    layer_cap a p cut chain short inc gates major (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2
  have caps := ys.sum_le_card_nsmul _ _ all
  rw [nsmul_eq_mul,←Finset.sum_mul] at caps
  have size : ys.card=b := Nat.card_Ico _ _
  rw [size] at caps
  have split := population_add_le (base p k r L) (∑ i∈ys,f i)
  rw [←layers_identity a p cut kr chain.1 inc gates major L le_rfl] at split
  have count := Nat.mul_le_mul_right C (split.trans (Nat.add_le_add_left (population_sum ys f) _))
  rw [Nat.add_mul] at count
  have final := count.trans (Nat.add_le_add bp' caps)
  rw [←Nat.add_mul] at final
  have last : population (a L)*C≤2^L := calc
    _ ≤ (2^e+b)*unit := final
    _ ≤ 2^b*unit := Nat.mul_le_mul_right _ budget
    _ = 2^L := by rw [show unit=2^(L-b) from rfl,←Nat.pow_add]; congr 1; dsimp [b]; omega
  have lg := log_scaled (d:=L) (x:=a L) (y:=1) (by decide)
    (by simpa using (KS.Endpoint.entry_bounds chain L le_rfl).2)
  simp only [show Nat.log2 1=0 by decide,Nat.add_zero] at lg
  apply (KS.Endpoint.logarithmic_iff chain).mpr
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (a L).log2)
  rwa [←Nat.pow_add,Nat.sub_add_cancel lg]

private theorem space (b : Nat) (large : 3≤b) : 4+b≤2^b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hb : 3≤b
    · have := ih hb; rw [Nat.pow_succ]; omega
    · have e : b=2 := by omega
      subst b; decide

/-- At *any* gate in a least-length ordinary counterexample, the larger
parent can skip at most two entries. All surrounding parent slots are
unrestricted. -/
theorem skip_three (a : Nat→Nat) (p : Parents) {r L : Nat} (cut : r<L)
    (chain : KS.Endpoint.SiteChain (a L) L a) (short : Shorter L) (inc : StrictMono a)
    (gates : ∀ i<L, a (i+1)=a (p i false)+a (p i true))
    (width : 3≤r-big p r) :
    Nat.log 2 (a L)+Nat.clog 2 (Nat.digits 2 (a L)).sum ≤ L :=
  collapse_bound a p (e:=2) cut (by omega) chain short inc gates rfl
    (base_factor a p cut (by omega) chain.1 inc gates rfl _ le_rfl)
    (space _ width)

/-- It is enough to control the collapse factor at the bypass entries. All
other gates either agree with the old prefix or propagate that comparison
by addition. -/
theorem local_factor (a : Nat→Nat) (p : Parents) {k r L : Nat}
    (cut : r<L) (kr : k<r) (start : a 0=1)
    (gates : ∀ i<L, a (i+1)=a (p i false)+a (p i true))
    (within : ∀ j, k<j → j≤r → a j≤2*base p k r j) :
    ∀ j≤L, a j ≤ 2*base p k r j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro jL
    by_cases old : j≤k
    · rw [same_prefix a p start gates (by omega) _ old]; omega
    by_cases inside : j≤r
    · exact within _ (by omega) inside
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    rw [base,if_neg (by omega),gates i (by omega)]
    have x := ih _ (p i false).isLt (by have := (p i false).isLt; omega)
    have y := ih _ (p i true).isLt (by have := (p i true).isLt; omega)
    omega

/-- The cost at a bypass of exactly two entries can fail only if it starts
with another hole. Its second entry must use the first entry and must exceed
twice that first entry's larger parent value. -/
theorem skip_two (a : Nat→Nat) (p : Parents) {k L : Nat} (cut : k+2<L)
    (chain : KS.Endpoint.SiteChain (a L) L a) (short : Shorter L) (inc : StrictMono a)
    (gates : ∀ i<L, a (i+1)=a (p i false)+a (p i true)) (major : big p (k+2)=k)
    (localCase : big p k=k ∨ big p (k+1)≤k ∨ a (k+2)≤2*a (big p k)) :
    Nat.log 2 (a L)+Nat.clog 2 (Nat.digits 2 (a L)).sum ≤ L := by
  have small (i) (hi : i<L) : a (i+1) ≤ 2*a (big p i) := by
    rw [gates i hi,←split_pair p i a]
    have h := inc.monotone (bounds p i).1
    omega
  have base₁ : base p k (k+2) (k+1)=a (big p k) := by
    rw [base,if_pos (by omega),same_prefix a p chain.1 gates (by omega) _ (bounds p k).2]
  have base₂ : base p k (k+2) (k+2)=base p k (k+2) (big p (k+1)) := by
    rw [base,if_pos (by omega)]
  apply collapse_bound a p (e:=1) cut (by omega) chain short inc gates major _ (by simp)
  apply local_factor a p cut (by omega) chain.1 gates _ L le_rfl
  intro j low hi
  rcases (show j=k+1 ∨ j=k+2 by omega) with rfl|rfl
  · rw [base₁]; exact small _ (by omega)
  · rw [base₂]
    by_cases h : big p (k+1)≤k
    · rw [same_prefix a p chain.1 gates (by omega) _ h]
      exact small _ (by omega)
    · have z := (bounds p (k+1)).2
      rw [show big p (k+1)=k+1 by omega,base₁]
      rcases localCase with e|false_|e
      · rw [e]
        have v := small _ cut
        rw [major] at v
        exact (inc (show k+2<(k+2)+1 by omega)).le.trans v
      · contradiction
      · exact e

theorem seed_le {p : Parents} {h t i L : Nat} (ht : h≤t) (ti : t≤L) (il : i≤L)
    (star : ∀ j, h≤j → j<L → (p j false).val=j ∨ (p j true).val=j) :
    paths p t i ≤ paths p h i := by
  have unit : ∀ z, h≤z → z≤L → 1≤paths p h z := by
    intro z
    induction z with
    | zero =>
      intro hz _
      have e : h=0 := by omega
      simp [paths,e]
    | succ z ih =>
      intro hz zl
      by_cases e : h=z+1
      · simp [paths,e]
      rw [paths,if_neg e]
      have pz := ih (by omega) (by omega)
      rcases star z (by omega) (by omega) with f|f <;> rw [f] <;> omega
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases small : i<t
    · simp [paths_before _ _ _ small]
    by_cases same : i=t
    · subst i; have z := unit t ht ti
      cases t <;> simpa [paths] using z
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
    rw [paths,if_neg (by omega : t≠j+1),paths,if_neg (by omega : h≠j+1)]
    exact Nat.add_le_add (ih _ (p j false).isLt (by have := (p j false).isLt; omega))
      (ih _ (p j true).isLt (by have := (p j true).isLt; omega))

/-- When at most two later crossing occurrences reach the endpoint, the head
of a chronological suffix pays for their possible factor-four collapse. The
two occurrences of the head gate itself have unchanged prefix inputs. -/
theorem four_factor_of_dominance (a : Nat→Nat) (p : Parents) {k r L : Nat} (cut : r<L) (kr : k<r)
    (chain : KS.Endpoint.SiteChain (a L) L a) (inc : StrictMono a)
    (gates : ∀ i<L, a (i+1)=a (p i false)+a (p i true)) (major : big p r=k)
    (headLive : 0<paths p (r+1) L)
    (dominates : ∀ e∈cutSet p (r+1) L, paths p (e.1+1) L≤paths p (r+1) L)
    (four : (cutSet p (r+1) L).card≤4) :
    a L≤2*base p k r L := by
  let A := fun e : Edge => paths p (e.1+1) L * a (source p e)
  let B := fun e : Edge => paths p (e.1+1) L * base p k r (source p e)
  let S := cutSet p (r+1) L
  let rest := (S.erase (r,false)).erase (r,true)
  let C := paths p (r+1) L
  let H := C*a (r+1)
  have inS (b : Bool) : (r,b)∈S := by
    apply List.mem_toFinset.mpr
    apply List.count_pos_iff.mp
    rwa [occurrence_count p (r+1) (r,b) ⟨(p r b).isLt,le_rfl⟩ L]
  have dif : (r,true)≠(r,false) := by simp
  have intr : (r,true)∈S.erase (r,false) := Finset.mem_erase.mpr ⟨dif,inS true⟩
  have card : rest.card≤2 := by
    have one := Finset.card_erase_add_one (inS false)
    have two := Finset.card_erase_add_one intr
    change S.card≤4 at four
    dsimp [rest]; omega
  have detach (f : Edge→Nat) : ∑ e∈S,f e = f (r,false)+f (r,true)+∑ e∈rest,f e := by
    have one := Finset.sum_erase_add S f (inS false)
    have two := Finset.sum_erase_add _ f intr
    dsimp [rest]
    omega
  have AA := cut_equation p a L (r+1) gates (by omega) (by omega)
  change a L = ∑ e∈S,A e at AA
  have BB := cut_equation_from p (base p k r) L (r+1) (by
    intro i hi end_
    rw [base,if_neg (by omega)]) (by omega) (by omega)
  change base p k r L = ∑ e∈S,B e at BB
  have orig : A (r,false)+A (r,true) = H := by
    dsimp [A,H,C,source]; rw [←Nat.mul_add,gates r cut]
  have bk (b : Bool) : B (r,b)=A (r,b) := by
    have le : (p r b).val≤k := by cases b <;> simp only [big] at major <;> omega
    dsimp [B,A,source]
    rw [same_prefix a p chain.1 gates (by omega) _ le]
  rw [detach,orig] at AA
  rw [detach,bk,bk,orig] at BB
  have row (e : Edge) (he : e∈rest) : 2*A e ≤ 4*B e+H := by
    have edge := frontier_crosses p (r+1) L (List.mem_toFinset.mp
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he)))
    have before : source p e≤r := by have h := edge.1.1; omega
    have bigg := base_factor a p cut kr chain.1 inc gates major (source p e) (by omega)
    have pay := inc (show source p e<r+1 by omega)
    have left : 2*a (source p e)≤4*base p k r (source p e)+a (r+1) := by omega
    have coeff : paths p (e.1+1) L ≤ C := dominates e (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he))
    have row' := Nat.mul_le_mul_left (paths p (e.1+1) L) left
    rw [Nat.mul_add] at row'
    have head := Nat.mul_le_mul_right (a (r+1)) coeff
    dsimp [A,B,H]
    rw [Nat.mul_left_comm (paths p (e.1+1) L) 2,Nat.mul_left_comm (paths p (e.1+1) L) 4] at row'
    omega
  have all := Finset.sum_le_sum row
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at all
  have extra := Nat.mul_le_mul_right H card
  have comparable : 2*(∑ e∈rest,A e) ≤ 4*(∑ e∈rest,B e)+2*H :=
    all.trans (Nat.add_le_add_left extra _)
  omega

theorem four_factor (a : Nat→Nat) (p : Parents) {k r L : Nat} (cut : r<L) (kr : k<r)
    (chain : KS.Endpoint.SiteChain (a L) L a) (inc : StrictMono a)
    (gates : ∀ i<L, a (i+1)=a (p i false)+a (p i true)) (major : big p r=k)
    (star : ∀ i, r<i → i<L → (p i false).val=i ∨ (p i true).val=i)
    (four : (cutSet p (r+1) L).card≤4) :
    a L≤2*base p k r L := by
  have self : 0<paths p (r+1) L := by
    have nondecr : ∀ i, r+1≤i → i≤L → 0<paths p (r+1) i := by
      intro i
      induction i with
      | zero => omega
      | succ i ih =>
        intro hi end_
        by_cases same : r=i
        · simp [paths,same]
        rw [paths,if_neg (by omega : r+1≠i+1)]
        have prev := ih (by omega) (by omega)
        rcases star i (by omega) (by omega) with h|h <;> rw [h] <;> omega
    exact nondecr L (by omega) le_rfl
  apply four_factor_of_dominance a p cut kr chain inc gates major self _ four
  intro e he
  have edge := frontier_crosses p (r+1) L (List.mem_toFinset.mp he)
  exact seed_le edge.1.2 edge.2 le_rfl (fun i hi => star i (by omega))

/-- At a chronological suffix with at most four crossings, a violating
least-length chain must have skipped exactly one entry. -/
theorem four_skip_two (a : Nat→Nat) (p : Parents) {r L : Nat} (cut : r<L)
    (chain : KS.Endpoint.SiteChain (a L) L a) (short : Shorter L) (inc : StrictMono a)
    (gates : ∀ i<L, a (i+1)=a (p i false)+a (p i true))
    (width : 2≤r-big p r) (star : ∀ i, r<i → i<L → (p i false).val=i ∨ (p i true).val=i)
    (four : (cutSet p (r+1) L).card≤4) :
    Nat.log 2 (a L)+Nat.clog 2 (Nat.digits 2 (a L)).sum ≤ L := by
  by_cases large : 3≤r-big p r
  · exact skip_three a p cut chain short inc gates large
  have eq : r-big p r=2 := by omega
  exact collapse_bound a p (e:=1) cut (by omega) chain short inc gates rfl
    (four_factor a p cut (by omega) chain inc gates rfl star four) (by rw [eq]; decide)

end
end KS.PhysicalLayers
