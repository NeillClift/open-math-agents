import PhysicalCrossingBounds

/-!
# The six-crossing cut

Take K to be the high bit of a largest individual crossing contribution.
Group the two occurrences at the skipped gate. A grouped contribution
of at least 2K has a half cap. A later contribution of at least K
has a half cap unless it uses the skipped predecessor and every
internal gate has two positive parents in its tagged replay.
-/
namespace KS.PhysicalSix
open KS.Crossings KS.PhysicalCrossingBounds
open KS.Propagation (population population_add_le)

private theorem weighted_bound {n k : Nat} {u : Nat → Nat}
    (hu : KS.Endpoint.SiteChain n k u)
    (hl : Nat.log 2 n + Nat.clog 2 (Nat.digits 2 n).sum ≤ k) :
    population n * 2^n.log2 ≤ 2^k := by
  have v := KS.Endpoint.entry_bounds hu k le_rfl
  rw [hu.2.1] at v
  have hl' : n.log2 ≤ k := by
    have strict : n < 2^(k+1) := by rw [pow_succ]; have := Nat.two_pow_pos k; omega
    have := (Nat.log2_lt (by omega : n ≠ 0)).mpr strict; omega
  have := Nat.mul_le_mul_right (2^n.log2) ((KS.Endpoint.logarithmic_iff hu).mp hl)
  rwa [←Nat.pow_add,Nat.sub_add_cancel hl'] at this

theorem half_of_replay {n k M h : Nat} {u : Nat → Nat} {L : Nat}
    (hu : KS.Endpoint.SiteChain n k u) (shorter : Shorter L) (hk : k<L)
    (margin : k+1+M.log2 ≤ h+n.log2) :
    2*(population n*2^M.log2) ≤ 2^h := by
  have cap := weighted_bound hu (shorter _ _ _ hk hu)
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos n.log2)
  calc
    _ = (population n*2^n.log2)*(2^M.log2*2) := by
      simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    _ ≤ 2^k*(2^M.log2*2) := Nat.mul_le_mul_right _ cap
    _ = 2^(k+M.log2+1) := by rw [pow_succ,Nat.pow_add,Nat.mul_assoc]
    _ ≤ _ := by rw [←Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The cut contribution has a construction using at most i prefix
additions before its coefficient replay. Build the skipped gate directly
at slot i and double it in the unused extension of the input tape. -/
theorem grouped_length (a : Nat → Nat) (p : Parents) {i L : Nat}
    (chain : KS.Endpoint.SiteChain (a L) L a)
    (sums : ∀ j<L, a (j+1)=a (p j false)+a (p j true))
    (hi : i<L) (skip : (p i false).val<i ∧ (p i true).val<i)
    (alive : 0<paths p (i+1) L) :
    ∃ k ≤ i+tally (active p (i+1)) L, ∃ u,
       KS.Endpoint.SiteChain (a (i+1)*paths p (i+1) L) k u := by
  let w (j : Nat) := if j<i then a j else 2^(j-i)*a (i+1)
  have old (j : Nat) (h : j<i) : w j=a j := if_pos h
  have wi : w i = a (i+1) := by simp [w]
  have zero : 0<i := by omega
  have hw : KS.Endpoint.SiteChain (w L) L w := by
    refine ⟨(old 0 zero).trans chain.1,rfl,?_⟩
    intro j pos jL
    by_cases lt : j<i
    · obtain ⟨x,hx,y,hy,e⟩ := chain.2.2 j pos jL
      exact ⟨x,hx,y,hy,by rw [old _ lt,old _ (by omega),old _ (by omega),e]⟩
    · by_cases e : j=i
      · subst j
        exact ⟨_,skip.1,_,skip.2,by rw [wi,old _ skip.1,old _ skip.2,sums i hi]⟩
      · refine ⟨j-1,by omega,j-1,by omega,?_⟩
        have h : j-i=(j-1-i)+1 := by omega
        simp only [w,if_neg lt,if_neg (show ¬j-1<i by omega),h,pow_succ]
        rw [Nat.mul_right_comm]; omega
  simpa only [wi] using term_construction w p hw hi.le (Nat.zero_lt_succ i) alive

private theorem six_count {K D G a b c d g A B C E : Nat}
    (size : 8*K≤G+a+b+c+d) (cg : G<4*K)
    (ca : a<2*K) (cb : b<2*K) (cc : c<2*K) (cd : d<2*K)
    (gc : g≤D) (ac : A≤D) (bc : B≤D) (ck : C≤D) (dc : E≤D)
    (gh : 2*K≤G → 2*g≤D) (ah : K≤a → 2*A≤D) (bh : K≤b → 2*B≤D)
    (ch : K≤c → 2*C≤D) (dh : K≤d → 2*E≤D) :
    g+A+B+C+E ≤ 4*D := by
  by_cases hg : 2*K≤G <;> by_cases ha : K≤a <;> by_cases hb : K≤b <;>
    by_cases hc : K≤c <;> by_cases hd : K≤d <;> omega

/-- A link reads the skipped predecessor and loses no internal gate when
its own head is used as the path-count seed. -/
def Full (p : Parents) (i L : Nat) (e : Edge) : Prop :=
  source p e=i ∧ tally (missed p (i+1) (e.1+1)) L=0

/-- Dichotomy at a skipped live gate with six occurrences and at most
one old parent at each later gate. If there is no later full link, its
construction already meets Knuth–Stolarsky. -/
theorem six_or_full (a : Nat → Nat) (p : Parents) {i L : Nat}
    (chain : KS.Endpoint.SiteChain (a L) L a) (shorter : Shorter L)
    (mono : ∀ j k, j≤k → k≤L → a j≤a k)
    (sums : ∀ j<L, a (j+1)=a (p j false)+a (p j true))
    (cut : i<L) (skip : (p i false).val<i ∧ (p i true).val<i)
    (alive : 0<paths p (i+1) L) (route : OneInlet p (i+1) L)
    (six : (cutSet p (i+1) L).card=6) :
    (Nat.log 2 (a L)+Nat.clog 2 (Nat.digits 2 (a L)).sum ≤ L) ∨
      ∃ e ∈ cutSet p (i+1) L, i<e.1 ∧ Full p i L e := by
  classical
  by_cases existsFull : ∃ e ∈ cutSet p (i+1) L, i<e.1 ∧ Full p i L e
  · exact Or.inr existsFull
  left
  let S := cutSet p (i+1) L
  let Y := contribution p a L
  let G := a (i+1)*paths p (i+1) L
  let h := i+tally (inner p (i+1)) L
  let D := 2^h
  let x : Edge := (i,false)
  let y : Edge := (i,true)
  let R := (S.erase x).erase y
  have hm' : S.Nonempty := Finset.card_pos.mp (by change 0<(cutSet p (i+1) L).card; omega)
  obtain ⟨m,hm,top⟩ := Finset.exists_max_image S Y hm'
  let M := Y m
  let K := 2^M.log2
  have apos := (KS.Endpoint.entry_bounds chain L le_rfl).1
  have eq : a L=∑ e ∈ S, Y e := by
    simpa only [S,cutSet,Y,contribution,Nat.mul_comm] using cut_equation p a L (i+1) sums (by omega) cut
  have tensor := S.sum_le_card_nsmul Y M top
  rw [←eq,nsmul_eq_mul,show S.card=6 from six] at tensor
  have mp : M≠0 := by intro z; rw [z,Nat.mul_zero] at tensor; omega
  have mb : M<2*K := by have v := (Nat.log2_lt mp).mp (Nat.lt_succ_self _); rw [pow_succ] at v; dsimp [K]; omega
  have small (e : Edge) (he : e∈S) : Y e<2*K := (top e he).trans_lt mb
  by_cases low : a L < 8*K
  · apply four_to_six a p chain shorter mono sums cut skip alive route (by omega) (by omega) hm
    rw [six]; change a L<2^(M.log2+3)
    rw [Nat.pow_add]; change a L<K*8; omega
  have hx (b : Bool) : (i,b)∈S := by
    apply List.mem_toFinset.mpr
    apply List.count_pos_iff.mp
    rw [occurrence_count p (i+1) (i,b) ⟨(p i b).isLt,le_rfl⟩ L]
    exact alive
  have hy : y∈S.erase x := Finset.mem_erase.mpr ⟨by simp [x,y],hx _⟩
  have rcard : R.card=4 := by
    simp only [R,Finset.card_erase_of_mem hy,Finset.card_erase_of_mem (hx false),x,show S.card=6 from six]
  have join : Y x+Y y=G := by simp only [Y,x,y,G,contribution,source,←Nat.add_mul,sums i cut]
  have sumR : a L=G+∑ e∈R,Y e := by
    rw [eq,←Finset.add_sum_erase S Y (hx false),←Finset.add_sum_erase (S.erase x) Y hy,
      ←Nat.add_assoc,join]
  have valid (e : Edge) (he : e∈R) : e∈S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he)
  have later (e : Edge) (he : e∈R) : i<e.1 := by
    have before := (frontier_crosses p (i+1) L (List.mem_toFinset.mp (valid e he))).1.2
    by_contra! notLater
    have e1 : e.1=i := by omega
    obtain ⟨u,b⟩ := e
    change u=i at e1; subst u
    cases b with
    | false => exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase he)).1 rfl
    | true => exact (Finset.mem_erase.mp he).1 rfl
  have closeGate : h+5 ≤ L := by
    -- Each inner gate has no old slot and each of the four remaining
    -- occurrences uses a different later gate by the inlet condition.
    have charge := crossing_charge p (Nat.zero_lt_succ i) route
    rw [if_pos (show i+1 ≤ L from cut)] at charge
    change (allCross p (i+1) L).length + tally (inner p (i+1)) L + min i L ≤ L+1 at charge
    rw [min_eq_left cut.le] at charge
    have subSet : S ⊆ (allCross p (i+1) L).toFinset := by
      intro e he
      obtain ⟨cr,toL⟩ := frontier_crosses p (i+1) L (List.mem_toFinset.mp he)
      exact List.mem_toFinset.mpr (in_allCross p cr toL)
    have cl := (Finset.card_le_card subSet).trans (List.toFinset_card_le _)
    change S.card=6 at six
    dsimp [h]; omega
  have spare : i+tally (inner p (i+1)) L<L := by change h<L; omega
  have baseCap : population G*K≤D := grouped_cap a p chain shorter mono sums cut skip spare alive hm
  have shift (n : Nat) (ge : K≤n) : M.log2 ≤ n.log2 := by
    have kp : 0<K := Nat.two_pow_pos _
    exact (Nat.le_log2 (by omega)).mpr ge
  have doubleShift (ge : 2*K≤G) : M.log2+1≤G.log2 := by
    have kp : 0<K := Nat.two_pow_pos _
    apply (Nat.le_log2 (by omega)).mpr
    rw [pow_succ]; dsimp [K] at ge; omega
  have headHalf (ge : 2*K≤G) : 2*(population G*K)≤D := by
    obtain ⟨k,hk,w,hw⟩ := grouped_length a p chain sums cut skip alive
    have part := tally_partition p (r:=i+1) (t:=i+1) le_rfl L
    have bin := doubleShift ge
    exact half_of_replay hw shorter (by omega) (by dsimp [h]; omega)
  have maxCap (e : Edge) (he : e∈R) : population (Y e)*K≤D :=
    term_cap a p chain shorter mono sums (by omega) cut (by simpa using spare) (valid e he) hm
  have linkHalf (e : Edge) (he : e∈R) (ge : K≤Y e) : 2*(population (Y e)*K)≤D := by
    have cross := frontier_crosses p (i+1) L (List.mem_toFinset.mp (valid e he))
    have ec := cross.1.1
    have et := cross.1.2
    have ev : 0<paths p (e.1+1) L := by
      rw [←occurrence_count p (i+1) e cross.1 L]
      exact List.count_pos_iff.mpr (List.mem_toFinset.mp (valid e he))
    have part := tally_partition p et L
    have no : ¬Full p i L e := fun hf => existsFull ⟨e,valid e he,later e he,hf⟩
    simp only [Full,not_and_or] at no
    obtain ⟨k,hk,w,hw⟩ := term_construction a p chain (by omega : source p e≤L)
      (Nat.zero_lt_succ e.1) ev
    change k≤source p e+tally (active p (e.1+1)) L at hk
    have less : k<h := by dsimp [h]; omega
    have bin := shift _ ge
    exact half_of_replay hw shorter (by omega) (by omega)
  obtain ⟨a₁,a₂,a₃,a₄,n12,n13,n14,n23,n24,n34,R_eq⟩ := Finset.card_eq_four.mp rcard
  have h1 : a₁∈R := by simp [R_eq]
  have h2 : a₂∈R := by simp [R_eq]
  have h3 : a₃∈R := by simp [R_eq]
  have h4 : a₄∈R := by simp [R_eq]
  have terms : a L = G+Y a₁+Y a₂+Y a₃+Y a₄ := by
    rw [sumR]; simp [R_eq,n12,n13,n14,n23,n24,n34,Nat.add_assoc]
  have Glt : G<4*K := by have u:=small _ (hx false); have v:=small _ (hx true); change Y x<2*K at u; change Y y<2*K at v; omega
  have fit := six_count (K:=K) (D:=D) (G:=G) (a:=Y a₁) (b:=Y a₂) (c:=Y a₃) (d:=Y a₄)
    (by omega) Glt (small _ (valid _ h1)) (small _ (valid _ h2)) (small _ (valid _ h3)) (small _ (valid _ h4))
    baseCap (maxCap _ h1) (maxCap _ h2) (maxCap _ h3) (maxCap _ h4)
    headHalf (linkHalf _ h1) (linkHalf _ h2) (linkHalf _ h3) (linkHalf _ h4)
  have pop : population (a L) ≤ population G + population (Y a₁)+ population (Y a₂)+
        population (Y a₃)+population (Y a₄) := by
    rw [terms]
    repeat' apply (population_add_le _ _).trans (Nat.add_le_add_right _ _)
    exact le_rfl
  have four : population (a L)*K ≤ 4*D := by
    have pp := Nat.mul_le_mul_right K pop
    simp only [Nat.add_mul] at pp; omega
  have nHigh : (a L).log2≤M.log2+3 := by
    have lt : a L < 2^(M.log2+4) := by rw [Nat.pow_add]; change a L<K*16; omega
    have := (Nat.log2_lt (by omega : a L≠0)).mpr lt; omega
  have total : population (a L)*2^(a L).log2 ≤ 2^L := calc
    _ ≤ population (a L)*2^(M.log2+3) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) nHigh)
    _ = (population (a L)*K)*8 := by rw [Nat.pow_add]; exact (Nat.mul_assoc _ _ _).symm
    _ ≤ (4*D)*8 := Nat.mul_le_mul_right _ four
    _ = 2^(h+5) := by rw [Nat.pow_add]; change 4*2^h*8=2^h*32; omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) closeGate
  apply (KS.Endpoint.logarithmic_iff chain).mpr
  have sz := (KS.Endpoint.entry_bounds chain L le_rfl).2
  have hi : (a L).log2≤L := by
    have lt : a L<2^(L+1) := by rw [pow_succ]; have:=Nat.two_pow_pos L; omega
    have := (Nat.log2_lt (by omega : a L≠0)).mpr lt; omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (a L).log2)
  rwa [←Nat.pow_add,Nat.sub_add_cancel hi]

end KS.PhysicalSix
