import PhysicalSix
import PhysicalObstruction

/-!
# Removing a zero-missed later use of the skipped predecessor

Before the distinguished use all intervening gates add a physical prefix
operand. Make the skipped sum in two additions, starting at the skipped
value, and carry that extra copy forward. At the distinguished use the
running value already equals its old output. Afterward no internal gate
can read a changed operand, since its earlier seed would then be zero.
-/
namespace KS.PhysicalSurplus
open KS.Crossings KS.PhysicalCrossingBounds KS.PhysicalBypass KS.PhysicalSix

private theorem absent {f : Nat → Bool} {L : Nat} (zero : tally f L=0) (j : Nat) (hj : j<L) :
    f j=false := by
  induction L with
  | zero => omega
  | succ i ih =>
    simp only [tally] at zero
    by_cases same : j=i
    · subst j; cases h : f i <;> simp_all
    · exact ih (by omega) (by omega)

private def Chron (p : Parents) (i L : Nat) : Prop :=
  ∀ j, i<j → j<L → (p j false).val=j ∨ (p j true).val=j

private theorem other_operand (a : Nat → Nat) (p : Parents) {i L j : Nat}
    (gates : ∀ v<L, a (v+1)=a (p v false)+a (p v true))
    (chron : Chron p i L) (later : i<j) (end_ : j<L) :
    ∃ b : Bool, a (j+1)=a j+a (p j b) ∧ (p j (!b)).val=j := by
  rcases chron j later end_ with h|h
  · exact ⟨true,by simpa [h] using gates j end_,h⟩
  · exact ⟨false,by simpa [h,Nat.add_comm (a (p j false))] using gates j end_,h⟩

/-- A full link gives an explicit strictly increasing history at the same
length and with fewer missing-predecessor steps. The prefix can contain
arbitrarily many other holes. -/
theorem surplus_keeps (a : Nat → Nat) (p : Parents) {L i t : Nat} (b : Bool)
    (start : a 0=1) (inc : StrictMono a)
    (gates : ∀ j<L, a (j+1)=a (p j false)+a (p j true))
    (skip : (p i false).val<i ∧ (p i true).val<i)
    (later : i<t) (last_ : t<L)
    (chron : ∀ j, i<j → j<L → (p j false).val=j ∨ (p j true).val=j)
    (full : Full p i L (t,b)) :
    ∃ h old, Built h (a L) old ∧ h<holes p L ∧ old.length=L ∧
      ∀ j≤L, j≤i ∨ t<j → a j∈a L::old := by
  have read : (p t b).val=i := full.1
  have none : ∀ j<L, missed p (i+1) (t+1) j=false := absent full.2
  have ignored (j : Nat) (end_ : j<L) (inside : inner p (i+1) j=true) :
      0<paths p (t+1) (p j false) ∧ 0<paths p (t+1) (p j true) := by
    have no := none j end_
    simpa only [missed,inside,Bool.true_and,Bool.not_eq_false',active,decide_eq_true_eq] using no
  have switch : a (t+1)=a t+a i := by
    have eq := gates t last_
    rcases chron t later last_ with h|h <;> cases b <;> simp_all [Nat.add_comm]
  have before (j : Nat) (ij : i<j) (jt : j<t) :
      ∃ v≤i, a (j+1)=a j+a v := by
    obtain ⟨d,eq,top⟩ := other_operand a p gates chron ij (by omega : j<L)
    refine ⟨(p j d).val,?_,eq⟩
    by_contra! hi
    have inside : inner p (i+1) j=true := by
      apply decide_eq_true
      cases d <;> simp_all <;> omega
    have act := ignored j (by omega) inside
    have z := paths_before p (t+1) (p j false).val (by have := (p j false).isLt; omega)
    omega
  have safe (j : Nat) (tj : t<j) (jl : j<L) :
      ∃ v≤j, (v≤i ∨ t<v) ∧ a (j+1)=a j+a v := by
    obtain ⟨d,eq,top⟩ := other_operand a p gates chron (by omega) jl
    refine ⟨(p j d).val,Nat.le_of_lt_succ (p j d).isLt,?_,eq⟩
    by_cases saved : (p j d).val ≤ i
    · exact Or.inl saved
    right
    have inside : inner p (i+1) j=true := by
      apply decide_eq_true
      cases d <;> simp_all <;> omega
    have act := ignored j jl inside
    by_contra! ht
    have z := paths_before p (t+1) (p j d).val (by omega)
    cases d <;> omega
  obtain ⟨h,old,base,budget,len,known⟩ := prefix_built a p L start inc gates i (by omega)
  have hstep : holes p i + 1=holes p (i+1) := by
    rw [holes,if_neg (show ¬((p i false).val=i ∨ (p i true).val=i) by omega)]
  have hm : Monotone (holes p) :=
    monotone_nat_of_le_succ (fun j => by simp only [holes]; omega)
  have better : h<holes p L := by have := hm (show i+1 ≤ L by omega); omega
  let pieces := [a (p i false),a (p i true)]
  obtain ⟨shifted,first,newLen,keep⟩ := append_values base pieces (by
    intro x hx
    simp only [pieces,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact known _ skip.1.le
    · exact known _ skip.2.le)
  have firstVal : a i+pieces.sum=a (i+1)+a i := by
    simp [pieces,gates i (by omega),Nat.add_comm]
  rw [firstVal] at first keep
  have shiftedRun : ∀ j, i<j → j≤t →
    ∃ old', Built h (a j+a i) old' ∧ old'.length=j+1 ∧
      ∀ v≤i, a v∈(a j+a i)::old' := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro ij jt
      by_cases init : j=i
      · subst j
        refine ⟨shifted,first,?_,fun v hv => keep _ (known v hv)⟩
        simp only [pieces,List.length_cons,List.length_nil] at newLen; omega
      · obtain ⟨old',prev,olen,mem⟩ := ih (by omega) (by omega)
        obtain ⟨v,vi,eq⟩ := before j (by omega) (by omega)
        obtain ⟨next,cert,nlen,held⟩ := append_values prev [a v] (by simpa using mem v vi)
        have ne : a j+a i+[a v].sum=a (j+1)+a i := by rw [eq]; simp [Nat.add_right_comm]
        rw [ne] at cert held
        exact ⟨next,cert,by simp at nlen; omega,fun q hq => held _ (mem q hq)⟩
  obtain ⟨old',prev,olen,mem⟩ := shiftedRun t later le_rfl
  rw [←switch] at prev mem
  have tail : ∀ j, t<j → j≤L →
    ∃ more, Built h (a j) more ∧ more.length=j ∧
      ∀ v≤j, v≤i ∨ t<v → a v∈a j::more := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro tj jl
      by_cases init : j=t
      · subst j
        refine ⟨old',prev,olen,?_⟩
        intro v hv ok
        rcases ok with vi|tv
        · exact mem v vi
        · have eq : v=t+1 := by omega
          simp [eq]
      · obtain ⟨more,tree,ml,seen⟩ := ih (by omega) (by omega)
        obtain ⟨v,vj,ok,eq⟩ := safe j (by omega) (by omega)
        obtain ⟨next,cert,nlen,held⟩ := append_values tree [a v] (by simpa using seen v vj ok)
        have ne : a j+[a v].sum=a (j+1) := by simp [eq]
        rw [ne] at cert held
        refine ⟨next,cert,by simp at nlen; omega,?_⟩
        intro s sj os
        by_cases prev' : s≤j
        · exact held _ (seen s prev' os)
        · have eq' : s=j+1 := by omega
          simp [eq']
  obtain ⟨more,cert,fin,history⟩ := tail L last_ le_rfl
  exact ⟨h,more,cert,better,fin,history⟩

theorem surplus (a : Nat → Nat) (p : Parents) {L i t : Nat} (b : Bool)
    (start : a 0=1) (inc : StrictMono a)
    (gates : ∀ j<L, a (j+1)=a (p j false)+a (p j true))
    (skip : (p i false).val<i ∧ (p i true).val<i)
    (later : i<t) (last_ : t<L)
    (chron : ∀ j, i<j → j<L → (p j false).val=j ∨ (p j true).val=j)
    (full : Full p i L (t,b)) :
    ∃ h old, Built h (a L) old ∧ h<holes p L ∧ old.length=L := by
  obtain ⟨h,old,tree,less,len,_⟩ := surplus_keeps a p b start inc gates skip later last_ chron full
  exact ⟨h,old,tree,less,len⟩


/-- The six-occurrence branch of the global least-counterexample reduction
is empty. The surplus exchange preserves both endpoint and length while
strictly lowering the secondary minimizing parameter. -/
theorem at_most_five {L h : Nat} {q : KS.PhysicalObstruction.Program L h} {i : Nat}
    (obs : KS.PhysicalObstruction.Obstruction L h q i) :
    (cutSet q.p (i+1) L).card ≤ 5 := by
  by_contra! many
  have upper := obs.six
  have six : (cutSet q.p (i+1) L).card = 6 := by omega
  have site := KS.PhysicalObstruction.labelled_site q.a q.p L q.start q.gate
  have route : OneInlet q.p (i+1) L := by
    intro j hj jl
    rcases obs.laterStar j (by omega) jl with eq|eq
    · exact Or.inl (by rw [eq]; exact hj)
    · exact Or.inr (by rw [eq]; exact hj)
  rcases six_or_full q.a q.p site obs.shorter (fun j k le _ => q.increasing.monotone le)
    q.gate obs.atGate obs.skip (obs.live _ (Nat.zero_lt_succ i) obs.atGate) route six with ok|full
  · exact (Nat.not_lt_of_ge ok) q.bad
  · obtain ⟨⟨t,b⟩,ht,time,read⟩ := full
    have bound := (frontier_crosses q.p (i+1) L (List.mem_toFinset.mp ht)).2
    change t+1 ≤ L at bound
    obtain ⟨k,old,built,fewer,sameLen⟩ := surplus q.a q.p b q.start q.increasing q.gate obs.skip
      time bound obs.laterStar read
    obtain ⟨v,p,one,strict,fin,steps,num,_⟩ := built.realize
    rw [sameLen] at fin steps num
    have kh : k<h := by simpa only [q.count] using fewer
    exact obs.fewer k kh ⟨⟨v,p,one,strict,steps,num,fin ▸ q.bad⟩⟩

/-- A remaining least counterexample has exactly four or five crossing
occurrences at its last nonstar gate. -/
theorem four_or_five {L h : Nat} {q : KS.PhysicalObstruction.Program L h} {i : Nat}
    (obs : KS.PhysicalObstruction.Obstruction L h q i) :
    (cutSet q.p (i+1) L).card = 4 ∨ (cutSet q.p (i+1) L).card = 5 := by
  have a := obs.four
  have b := at_most_five obs
  omega

end KS.PhysicalSurplus
