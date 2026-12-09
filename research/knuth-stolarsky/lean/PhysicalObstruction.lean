import PhysicalCrossingBounds
import PhysicalReduction
import PhysicalThree

/-! Necessary conditions on an actual shortest-length counterexample to the
site statement. All crossings below are parent *occurrences* reaching the
endpoint. The physical representation of a step may be chosen freely. -/
namespace KS.PhysicalObstruction
open KS.Crossings KS.Endpoint KS.PhysicalCrossingBounds
noncomputable section
open Classical

abbrev score (n : Nat) := Nat.log 2 n + Nat.clog 2 (Nat.digits 2 n).sum

private theorem at_self (p : Parents) (i : Nat) : paths p i i=1 := by
  cases i <;> simp [paths]

/-- Excise any unused gate strictly between the initial 1 and the endpoint.
Only the displayed parent pairs, not the ordering of the values, are used. -/
theorem delete_unused (a : Nat→Nat) (p : Parents) {j L : Nat}
    (start : a 0=1) (gates : ∀ i<L, a (i+1)=a (p i false)+a (p i true))
    (pos : 0<j) (inside : j<L) (unused : ∀ i<L, ∀ b, (p i b).val ≠ j) :
    ∃ u, SiteChain (a L) (L-1) u := by
  let old (i : Nat) := if i<j then i else i+1
  have first : old 0=0 := if_pos pos
  have last : old (L-1)=L := by simp only [old,if_neg (show ¬L-1<j by omega)]; omega
  use fun i => a (old i)
  refine ⟨by simpa only [first] using start,congrArg a last,?_⟩
  intro i hi bound
  let k := old i-1
  have step : k+1=old i := by dsimp [k,old]; split <;> omega
  have small : k<L := by dsimp [k,old]; split <;> omega
  obtain lift : ∀ b, ∃ s<i, old s=(p k b).val := by
    intro b
    have diff := unused k small b
    have lt := (p k b).isLt
    by_cases h : (p k b).val<j
    · exact ⟨_,by dsimp [old] at step; split at step <;> omega,if_pos h⟩
    · refine ⟨(p k b).val-1,?_,?_⟩
      · dsimp [old] at step; split at step <;> omega
      · simp only [old,if_neg (show ¬ (p k b).val-1<j by omega)]; omega
  obtain ⟨x,hx,px⟩ := lift false
  obtain ⟨y,hy,py⟩ := lift true
  exact ⟨x,hx,y,hy,by change a (old i)=a (old x)+a (old y); rw [←step,px,py,gates k small]⟩

private theorem paths_dominate (p : Parents) {j h : Nat} (positive : 0<paths p j h) (i : Nat) :
    paths p h i ≤ paths p j i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases eq : i=h
    · subst i; rw [at_self]; omega
    by_cases zero : i<j
    · have bound : j≤h := by by_contra! lack; rw [paths_before p j h lack] at positive; omega
      simp [paths_before p h i (by omega)]
    by_cases eqj : i=j
    · subst i
      have bound : j≤h := by by_contra! lack; rw [paths_before p j h lack] at positive; omega
      rw [paths_before p h j (by omega)]; omega
    cases i with
    | zero => omega
    | succ i =>
      rw [paths,if_neg (Ne.symm eq),paths,if_neg (Ne.symm eqj)]
      exact Nat.add_le_add (ih _ (p i false).isLt) (ih _ (p i true).isLt)

/-- All positive gates must have a later read in a chain giving a least-length
violation. This holds for each valid choice of the two parents. -/
theorem has_read (a : Nat→Nat) (p : Parents) {L : Nat}
    (start : a 0=1) (gates : ∀ i<L, a (i+1)=a (p i false)+a (p i true))
    (shorter : Shorter L) (bad : L<score (a L)) (j : Nat) (pos : 0<j) (lt : j<L) :
    ∃ i<L, ∃ b, (p i b).val=j := by
  by_contra! no
  obtain ⟨u,chain⟩ := delete_unused a p start gates pos lt no
  have := shorter _ _ u (by omega) chain
  change score (a L) ≤ L-1 at this
  omega

theorem all_live (a : Nat→Nat) (p : Parents) {L : Nat}
    (start : a 0=1) (gates : ∀ i<L, a (i+1)=a (p i false)+a (p i true))
    (shorter : Shorter L) (bad : L<score (a L)) (j : Nat) (pos : 0<j) (hj : j≤L) :
    0<paths p j L := by
  induction dist : L-j using Nat.strong_induction_on generalizing j with
  | h k ih =>
    by_cases eq : j=L
    · subst j; rw [at_self]; decide
    obtain ⟨i,hi,b,edge⟩ := has_read a p start gates shorter bad j pos (by omega)
    have before := (p i b).isLt
    have later := ih (L-(i+1)) (by omega) (i+1) (by omega) (by omega) rfl
    have reaches : 0<paths p j (i+1) := by
      rw [paths,if_neg (by omega)]
      have one := at_self p j
      cases b <;> simp_all
    exact Nat.lt_of_lt_of_le later (paths_dominate p reaches L)

def Hole (p : Parents) (i : Nat) : Prop := (p i false).val<i ∧ (p i true).val<i

private theorem live_edge (p : Parents) {e : Edge} {r L : Nat} (c : crossing p r e)
    (reach : 0<paths p (e.1+1) L) : e∈cutSet p r L := by
  apply List.mem_toFinset.mpr
  exact List.count_pos_iff.mp (by rwa [occurrence_count p r e c L])

/-- At least one later read of the skipped predecessor is a third,
distinct crossing in addition to both incoming slots of the hole. -/
theorem three_crossings (a : Nat→Nat) (p : Parents) {i L : Nat}
    (start : a 0=1) (gates : ∀ j<L, a (j+1)=a (p j false)+a (p j true))
    (shorter : Shorter L) (bad : L<score (a L)) (cut : i<L) (skip : Hole p i) :
    3≤(cutSet p (i+1) L).card := by
  have pos : 0<i := Nat.zero_lt_of_lt skip.1
  obtain ⟨j,bound,b,read⟩ := has_read a p start gates shorter bad i pos cut
  have ij := (p j b).isLt
  have ne : i≠j := by intro eq; subst j; cases b <;> obtain ⟨f,t⟩ := skip <;> omega
  have edge (z : Bool) : (i,z)∈cutSet p (i+1) L :=
    live_edge p (show crossing p (i+1) (i,z) from ⟨(p i z).isLt,le_rfl⟩)
      (all_live a p start gates shorter bad _ (by omega) (by omega))
  have other : (j,b)∈cutSet p (i+1) L :=
    live_edge p (show crossing p (i+1) (j,b) from ⟨by simp [source,read],by dsimp; omega⟩)
      (all_live a p start gates shorter bad _ (by omega) (by omega))
  have sub : ({(i,false),(i,true),(j,b)} : Finset Edge) ⊆ cutSet p (i+1) L := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> first | exact edge _ | exact other
  simpa [ne] using Finset.card_le_card sub

/-- A bad physical program, strictly increasing everywhere for use by the
rewrite lemmas. Values after its last gate are irrelevant to its endpoint. -/
structure Program (L h : Nat) where
  a : Nat→Nat
  p : Parents
  start : a 0=1
  increasing : StrictMono a
  gate : ∀ i<L, a (i+1)=a (p i false)+a (p i true)
  count : KS.PhysicalBypass.holes p L=h
  bad : L<score (a L)

theorem labelled_site (a : Nat→Nat) (p : Parents) (L : Nat) (start : a 0=1)
    (gates : ∀ i<L, a (i+1)=a (p i false)+a (p i true)) : SiteChain (a L) L a := by
  refine ⟨start,rfl,?_⟩
  intro i low hi
  cases i with
  | zero => omega
  | succ i => exact ⟨_,(p i false).isLt,_,(p i true).isLt,gates i (by omega)⟩

private theorem sorted_form {n d : Nat} (s : Sorted n d) :
    ∃ a : Nat→Nat, a 0=1 ∧ a d=n ∧ StrictMono a ∧ SiteChain n d a := by
  let a (i : Nat) := if h : i≤d then s.val ⟨i,by omega⟩ else n+(i-d)
  have agree (i : Fin (d+1)) : a i = s.val i := by simp [a,show i.val≤d by omega]
  have start : a 0=1 := (agree (0 : Fin (d+1))).trans s.start
  have finish : a d=n := (agree (Fin.last d)).trans s.finish
  refine ⟨a,start,finish,strictMono_nat_of_lt_succ (fun i => ?_),start,finish,?_⟩
  · by_cases lt : i<d
    · exact (agree ⟨i,by omega⟩) ▸ (agree ⟨i+1,by omega⟩) ▸
        s.increasing (show (⟨i,by omega⟩ : Fin (d+1)) < ⟨i+1,by omega⟩ from Nat.lt_succ_self _)
    · by_cases eq : i=d
      · subst i; rw [finish]; simp [a]
      · simp [a,show ¬i≤d by omega,show ¬i+1≤d by omega]; omega
  · intro i lo hi
    let t : Fin (d+1) := ⟨i,by omega⟩
    obtain ⟨j,hj,k,hk,sum⟩ := s.parents t (by intro z; have := congrArg Fin.val z; change i=0 at this; omega)
    exact ⟨j,hj,k,hk,by rw [agree j,agree k]; exact (agree t).trans sum⟩

/-- Minimize length across all violating endpoints first and hole count
second. Thus both strictly shorter comparisons and same-length rewrites
to fewer holes are available, regardless of the endpoint's numerical size. -/
theorem least_program (failure : ¬Target) :
    ∃ L h, Shorter L ∧ (∀ k<h, ¬Nonempty (Program L k)) ∧ Nonempty (Program L h) := by
  let fails (k : Nat) := ∃ n a, SiteChain n k a ∧ k<score n
  have ex : ∃ l, fails l := by
    by_contra! no
    apply failure
    intro n _ k a chain
    by_contra! bad
    exact no k ⟨n,a,chain,bad⟩
  let L := Nat.find ex
  have minimal : ∀ k<L, ¬fails k := fun _ hk => Nat.find_min ex hk
  obtain ⟨n,a,chain,bad⟩ := Nat.find_spec ex
  change SiteChain n L a at chain
  change L<score n at bad
  have shorter : Shorter L := by
    intro m k v hk hc
    by_contra! wrong
    exact minimal k hk ⟨m,v,hc,wrong⟩
  obtain ⟨d,short,⟨s⟩⟩ := normalize chain
  obtain ⟨v,start,finish,strict,site⟩ := sorted_form s
  have eq : d=L := by
    by_contra! ne
    have := shorter n d v (by omega) site
    change score n≤d at this
    omega
  subst d
  obtain ⟨p,gate,_⟩ := site_cut_equations site
  have witness : ∃ h, Nonempty (Program L h) :=
    ⟨_,⟨⟨v,p,start,strict,gate,rfl,finish ▸ bad⟩⟩⟩
  exact ⟨L,Nat.find witness,shorter,fun _ k => Nat.find_min witness k,Nat.find_spec witness⟩

/-- Locate the latest gate omitting both predecessor occurrences, giving a
suffix of star gates. Exhausting a star prefix cannot yield a violation. -/
theorem last_hole {L h : Nat} (b : Program L h) :
    ∃ i<L, Hole b.p i ∧ ∀ j, i<j → j<L → (b.p j false).val=j ∨ (b.p j true).val=j := by
  let missing := (Finset.range L).filter (Hole b.p)
  by_cases ne : missing.Nonempty
  · let i := missing.max' ne
    have m : i ∈ missing := Finset.max'_mem _ _
    obtain ⟨inside,hole⟩ := Finset.mem_filter.mp m
    refine ⟨i,Finset.mem_range.mp inside,hole,?_⟩
    intro j later limit
    by_contra! no
    have x := (b.p j false).isLt
    have y := (b.p j true).isLt
    have hm : j∈missing := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr limit,by constructor <;> omega⟩
    exact Nat.not_lt_of_ge (Finset.le_max' _ _ hm) later
  · have star : ∀ j, j<L → ∃ k≤j, b.a (j+1)=b.a j+b.a k := by
      intro j hj
      have hh : ¬Hole b.p j := fun q => ne ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,q⟩⟩
      have x := (b.p j false).isLt
      have y := (b.p j true).isLt
      have sum := b.gate j hj
      by_cases f : (b.p j false).val=j
      · exact ⟨(b.p j true).val,by omega,by simpa only [f] using sum⟩
      · have t : (b.p j true).val=j := by unfold Hole at hh; omega
        exact ⟨(b.p j false).val,by omega,by simpa only [t,Nat.add_comm (b.a (b.p j false))] using sum⟩
    exact False.elim (Nat.not_lt_of_ge (KS.StarInterval.star_logarithmic b.a L b.start star) b.bad)

/-- Every counterexample would yield an actual physical program with all these
properties simultaneously. The numerical restriction compares the endpoint
with the binade of *each* crossing term, including the largest one. -/
structure Obstruction (L h : Nat) (b : Program L h) (i : Nat) : Prop where
  shorter : Shorter L
  fewer : ∀ k<h, ¬Nonempty (Program L k)
  atGate : i<L
  skip : Hole b.p i
  laterStar : ∀ j, i<j → j<L → (b.p j false).val=j ∨ (b.p j true).val=j
  live : ∀ j, 0<j → j≤L → 0<paths b.p j L
  four : 4≤(cutSet b.p (i+1) L).card
  six : (cutSet b.p (i+1) L).card≤6
  high : ∀ e∈cutSet b.p (i+1) L, 2^((contribution b.p b.a L e).log2+
    (if (cutSet b.p (i+1) L).card=4 then 2 else 3)) ≤ b.a L

/-- The crossing estimates apply to every final hole of a witness minimizing
gate count and then hole count. Additional tie-breaks may be imposed. -/
theorem of_last {L h i : Nat} (b : Program L h) (shorter : Shorter L)
    (fewer : ∀ k<h, ¬Nonempty (Program L k)) (hi : i<L) (skip : Hole b.p i)
    (last : ∀ j, i<j → j<L → (b.p j false).val=j ∨ (b.p j true).val=j) :
    Obstruction L h b i := by
  have route : OneInlet b.p (i+1) L := by
    intro j ij jl
    obtain f|t := last j (by omega) jl
    · exact .inl (by omega)
    · exact .inr (by omega)
  have live := all_live b.a b.p b.start b.gate shorter b.bad
  have chain := labelled_site b.a b.p L b.start b.gate
  have mono : ∀ j k, j ≤ k → k ≤ L → b.a j ≤ b.a k := fun _ _ le _ => b.increasing.monotone le
  have least3 := three_crossings b.a b.p b.start b.gate shorter b.bad hi skip
  have least4 : 4≤(cutSet b.p (i+1) L).card := by
    by_contra! small
    have read := has_read b.a b.p b.start b.gate shorter b.bad i (Nat.zero_lt_of_lt skip.1) hi
    obtain ⟨d,x,q,le,less,one,inc,en,steps⟩ :=
      KS.PhysicalThree.three_reduces b.a b.p b.start b.increasing b.gate hi skip read live last (by omega)
    by_cases eq : d=L
    · subst d
      exact fewer _ (b.count ▸ less) ⟨⟨x,q,one,inc,steps,rfl,en ▸ b.bad⟩⟩
    · have low := shorter _ d x (by omega) (labelled_site x q d one steps)
      rw [en] at low
      exact (Nat.not_lt_of_ge (Nat.le_trans low le)) b.bad
  have atMost : (cutSet b.p (i+1) L).card≤6 := by
    by_contra! many
    exact Nat.not_lt_of_ge (seven_crossings b.a b.p chain shorter mono b.gate
      (by omega) (by omega) many route) b.bad

  refine ⟨shorter,fewer,hi,skip,last,live,least4,atMost,?_⟩
  intro e mem
  by_contra! low
  exact Nat.not_lt_of_ge (four_to_six b.a b.p chain shorter mono b.gate hi skip
    (live _ (by omega) (by omega)) route least4 atMost mem low) b.bad

/-- The exact unrestricted site statement is equivalent to the absence of
the physical obstruction, with no assumption about smaller levels of KS. -/
theorem target_iff : Target ↔ ¬∃ (L h : Nat) (b : Program L h) (i : Nat), Obstruction L h b i := by
  constructor
  · intro solved ⟨L,h,b,i,_⟩
    have chain := labelled_site b.a b.p L b.start b.gate
    exact Nat.not_lt_of_ge (solved _ (entry_bounds chain L le_rfl).1 L _ chain) b.bad
  · intro none
    by_contra failure
    obtain ⟨L,h,shorter,fewer,⟨b⟩⟩ := least_program failure
    obtain ⟨i,hi,skip,last⟩ := last_hole b
    exact none ⟨L,h,b,i,of_last b shorter fewer hi skip last⟩

end
end KS.PhysicalObstruction
