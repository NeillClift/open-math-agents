import PhysicalObstruction

/-!
# Split the unique later use of the skipped predecessor

Delete z at d+1. At its former use, replace one addition by two
successive additions using z's two original parents. This moves the
last possible nonstar gate at least one position to the left.
-/
namespace KS.PhysicalTopSplit
open KS.Crossings KS.PhysicalBypass KS.PhysicalObstruction

private def reindex (d t j : Nat) : Nat := if j≤d then j else if j≤t then j-1 else j

private def values (a : Nat → Nat) (z d t j : Nat) : Nat :=
  if j≤d then a j else if j<t then a (j+1) else if j=t then a t+a z else a j

private theorem recover (a : Nat → Nat) (z d t j : Nat) (_time : d+1<t) (ne : j≠d+1) :
    values a z d t (reindex d t j) = a j := by
  by_cases first : j≤d
  · simp [values,reindex,first]
  by_cases second : j≤t
  · simp only [reindex,if_neg first,if_pos second,values,if_neg (show ¬j-1≤d by omega),
      if_pos (show j-1<t by omega),show j-1+1=j by omega]
  · simp [reindex,values,first,second,show ¬j<t by omega,show j≠t by omega]

/-- Input i=d+1 is the skipped predecessor of the hole. After that hole
there is exactly one gate reading i. The other physical slots may read
older or newer values; in particular other bypassed values can be reused. -/
theorem split_with_map (a : Nat → Nat) (p : Parents) {d t L : Nat} (seed : a 0=1) (inc : StrictMono a)
    (gates : ∀ j<L, a (j+1)=a (p j false)+a (p j true))
    (hole : Hole p (d+1)) (time : d+1<t) (finish : t<L)
    (chron : ∀ j, d+1<j → j<L → (p j false).val=j ∨ (p j true).val=j)
    (used : ∃ b, (p t b).val=d+1)
    (only : ∀ j b, d+1<j → j<L → (p j b).val=d+1 → j=t) :
    ∃ v q, v 0=1 ∧ StrictMono v ∧ v L=a L ∧
      (∀ j<L, v (j+1)=v (q j false)+v (q j true)) ∧
      holes q L ≤ holes p L ∧
      (∀ j, d<j → j<L → (q j false).val=j) ∧
      (∀ j≤L, j≠d+1 → ∃ k≤L, v k=a j) := by
  let z := (p d false).val
  let w := (p d true).val
  let v := values a z d t
  have zOld : z≤d := Nat.le_of_lt_succ (p d false).isLt
  have wOld : w≤d := Nat.le_of_lt_succ (p d true).isLt
  have zsum : a (d+1)=a z+a w := gates d (by omega)
  have atUse : a (t+1)=a t+a (d+1) := by
    obtain ⟨b,eq⟩ := used
    have val := gates t finish
    rcases chron t time finish with h|h <;> cases b <;> simp_all [Nat.add_comm]
  have first (j : Nat) (hj : j≤d) : v j=a j := if_pos hj
  have middle (j : Nat) (dj : d<j) (jt : j<t) : v j=a (j+1) := by
    simp [v,values,Nat.not_le.mpr dj,jt]
  have bridge : v t=a t+a z := by simp [v,values,show ¬t≤d by omega]
  have last (j : Nat) (tj : t<j) : v j=a j := by
    simp [v,values,show ¬j≤d by omega,show ¬j<t by omega,show j≠t by omega]
  have pos (j : Nat) : 0<a j := by have := inc.monotone (Nat.zero_le j); omega
  have vMono : StrictMono v := by
    apply strictMono_nat_of_lt_succ
    intro j
    by_cases old : j<d
    · rw [first _ old.le,first _ (by omega)]; exact inc (Nat.lt_succ_self _)
    by_cases endOld : j=d
    · subst j; rw [first _ le_rfl,middle _ (by omega) time]; exact inc (by omega)
    by_cases before : j+1<t
    · rw [middle _ (by omega) (by omega),middle _ (by omega) before]; exact inc (by omega)
    by_cases toT : j+1=t
    · rw [middle _ (by omega) (by omega),toT,bridge]; have := pos z; omega
    by_cases atT : j=t
    · subst j; rw [bridge,last _ (by omega),atUse,zsum]; have := pos w; omega
    rw [last _ (by omega),last _ (by omega)]; exact inc (by omega)
  have minor (j : Nat) (dj : d+1<j) (jl : j<L) :
      ∃ b, a (j+1)=a j+a (p j b) := by
    rcases chron j dj jl with e|e
    · exact ⟨true,by simpa [e] using gates j jl⟩
    · exact ⟨false,by simpa [e,Nat.add_comm (a (p j false))] using gates j jl⟩
  have steps (j : Nat) : ∃ l r : Fin (j+1),
      (j<d → l=p j false ∧ r=p j true) ∧ (j<L → v (j+1)=v l+v r) ∧
      (d<j → j<L → l.val=j) := by
    by_cases old : j<d
    · refine ⟨p j false,p j true,fun _ => ⟨rfl,rfl⟩,?_,fun dj _ => by omega⟩
      intro jl
      rw [first _ (by omega),first _ (by have := (p j false).isLt; omega),
          first _ (by have := (p j true).isLt; omega),gates j jl]
    by_cases cut : j=d
    · subst j
      have x : (p (d+1) false).val≤d := by have := hole.1; omega
      have y : (p (d+1) true).val≤d := by have := hole.2; omega
      refine ⟨⟨_,Nat.lt_succ_of_le x⟩,⟨_,Nat.lt_succ_of_le y⟩,by omega,?_,by omega⟩
      intro _
      change v (d+1)=v (p (d+1) false) + v (p (d+1) true)
      rw [middle _ (by omega) time,first _ x,first _ y,gates (d+1) (by omega)]
    by_cases jl : j<L
    · suffices ∃ x≤j, v (j+1)=v j+v x by
        obtain ⟨x,hx,ex⟩ := this
        exact ⟨⟨j,by omega⟩,⟨x,by omega⟩,by omega,fun _ => ex,fun _ _ => rfl⟩
      by_cases before : j+1<t
      · obtain ⟨b,eq⟩ := minor (j+1) (by omega) (by omega)
        let x := (p (j+1) b).val
        have xj := Nat.le_of_lt_succ (p (j+1) b).isLt
        have ne : x≠d+1 := fun e => (Nat.ne_of_lt before) (only _ b (by omega) (by omega) e)
        refine ⟨reindex d t x,?_,?_⟩
        · dsimp [reindex,x]; split <;> (try split) <;> omega
        · rw [middle _ (by omega) before,middle _ (by omega) (by omega)]
          exact eq.trans (congrArg (a (j+1) + ·) (recover a z d t x time ne).symm)
      by_cases atT : j+1=t
      · refine ⟨z,by omega,?_⟩
        rw [atT,bridge,middle _ (by omega) (by omega),atT,first _ zOld]
      by_cases isT : j=t
      · subst j
        refine ⟨w,by omega,?_⟩
        rw [last _ (by omega),atUse,zsum,bridge,first _ wOld,Nat.add_assoc]
      · obtain ⟨b,eq⟩ := minor j (by omega) jl
        let x := (p j b).val
        have xj := Nat.le_of_lt_succ (p j b).isLt
        have ne : x≠d+1 := fun e => isT (only _ b (by omega) jl e)
        refine ⟨reindex d t x,?_,?_⟩
        · dsimp [reindex,x]; split <;> (try split) <;> omega
        · rw [last _ (by omega),last _ (by omega)]
          exact eq.trans (congrArg (a j + ·) (recover a z d t x time ne).symm)
    · exact ⟨0,0,by omega,by omega,by omega⟩
  choose lp rp agreed gl major using steps
  let q : Parents := fun j b => if b then rp j else lp j
  have same : ∀ j≤d, holes q j=holes p j := by
    intro j
    induction j with
    | zero => simp [holes]
    | succ j ih =>
      intro hi; obtain ⟨l,r⟩ := agreed j (by omega)
      simp only [holes,q,Bool.false_eq_true,↓reduceIte,l,r,ih (by omega)]
  have aft : ∀ j, d<j → j≤L → holes q j=holes q (d+1) := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro dj jl
      by_cases e : j=d
      · rw [e]
      · have yes : (q j false).val=j ∨ (q j true).val=j := Or.inl (major j (by omega) (by omega))
        rw [holes,if_pos yes,Nat.add_zero,ih (by omega) (by omega)]
  have hm : Monotone (holes p) := monotone_nat_of_le_succ (fun j => by simp only [holes]; omega)
  have posHole : holes p (d+2)=holes p (d+1)+1 := by
    rw [holes,if_neg (show ¬((p (d+1) false).val=d+1 ∨ (p (d+1) true).val=d+1) by have := hole.1; have := hole.2; omega)]
  refine ⟨v,q,(first _ (by omega)).trans seed,vMono,last _ finish,gl,?_,major,?_⟩
  swap
  · intro j hj ne
    refine ⟨reindex d t j,?_,recover a z d t j time ne⟩
    dsimp [reindex]; split <;> (try split) <;> omega
  rw [aft L (by omega) le_rfl,holes,same d le_rfl]
  have p1 := hm (show d≤d+1 by omega)
  have p2 := hm (show d+2≤L by omega)
  split <;> omega


/-- The same exchange when only length, endpoint and last-hole location
are needed. -/
theorem split (a : Nat → Nat) (p : Parents) {d t L : Nat} (seed : a 0=1) (inc : StrictMono a)
    (gates : ∀ j<L, a (j+1)=a (p j false)+a (p j true))
    (hole : Hole p (d+1)) (time : d+1<t) (finish : t<L)
    (chron : ∀ j, d+1<j → j<L → (p j false).val=j ∨ (p j true).val=j)
    (used : ∃ b, (p t b).val=d+1)
    (only : ∀ j b, d+1<j → j<L → (p j b).val=d+1 → j=t) :
    ∃ v q, v 0=1 ∧ StrictMono v ∧ v L=a L ∧
      (∀ j<L, v (j+1)=v (q j false)+v (q j true)) ∧ holes q L ≤ holes p L ∧
      (∀ j, d<j → j<L → (q j false).val=j) := by
  obtain ⟨v,q,one,up,fin,add,holeBound,star,_⟩ :=
    split_with_map a p seed inc gates hole time finish chron used only
  exact ⟨v,q,one,up,fin,add,holeBound,star⟩

end KS.PhysicalTopSplit
