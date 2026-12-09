import PhysicalRightShape

/-! Three-quarter rigidity of a chronological coefficient projection.
Before the marker, an internal gate must double its full projected value;
its two physical parents can differ only on an injection plateau. -/
namespace KS.PhysicalRight
open KS.Crossings KS.PhysicalCrossingBounds

private theorem count_early (p : Parents) {r j : Nat} (jr : j≤r) :
    tally (inner p r) j=0 := by
  induction j with
  | zero => rfl
  | succ i ih =>
    have x := (p i false).isLt
    simp [tally,inner,ih (by omega),show ¬r≤(p i false).val by omega]

theorem missed_before (p : Parents) {r s i : Nat} (earlier : i≤s) :
    tally (missed p r s) i=tally (inner p r) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have z := paths_before p s (p i false) (Nat.lt_of_lt_of_le (p i false).isLt earlier)
    simp [tally,missed,active,z,ih (by omega)]

/-- If the output is strictly above three quarters of its maximum at its
number of internal additions, the full projection attains a power of two
at *every* gate after the initial seed. -/
theorem exact_prefix (p : Parents) {r s : Nat} (rs : r≤s)
    (chron : ∀ j, r≤j → j<s → (p j false).val=j ∨ (p j true).val=j)
    (gain : 3*2^(tally (missed p r s) s)<4*paths p r s) :
    ∀ l, r≤l → l≤s → paths p r l=2^(tally (inner p r) l) := by
  let M := tally (inner p r)
  let C := paths p r
  let Exact (j : Nat) := ∀ l, r≤l → l≤j → C l=2^(M l)
  have step (j : Nat) (rj : r≤j) (js : j≤s) :
      Exact j ∨ 4*C j≤3*2^(M j) := by
    induction j with
    | zero =>
      have rz : r=0 := by omega
      subst r
      left; intro l _ hl
      have eq : l=0 := by omega
      simp [C,M,eq,self_paths,tally]
    | succ j ih =>
      by_cases same : j+1=r
      · left; intro l rl lj
        have eq : l=r := by omega
        simp [C,M,eq,self_paths,count_early _ (Nat.le_refl r)]
      have rj' : r≤j := by omega
      have cur := pre_max (r:=r) (s:=j) p (fun t rt tj => chron t rt (by omega))
      have recu : C (j+1)=C (p j false)+C (p j true) := by
        change paths p r (j+1)=_; rw [paths,if_neg (by omega)]
      have xf : (p j false).val≤j := Nat.le_of_lt_succ (p j false).isLt
      have xt : (p j true).val≤j := Nat.le_of_lt_succ (p j true).isLt
      have xf' : C (p j false)≤C j := cur _ xf
      have xt' : C (p j true)≤C j := cur _ xt
      have previous := ih rj' (by omega)
      have add (all : Exact j) (eq : C (j+1)=2^(M (j+1))) : Exact (j+1) := by
        intro l rl lj
        by_cases e : l=j+1
        · simpa [e] using eq
        · exact all l rl (by omega)
      by_cases internal : inner p r j=true
      · have count : M (j+1)=M j+1 := by simp [M,tally,internal]
        rcases previous with all|loss
        · have good := all j rj' le_rfl
          by_cases dbl : C (j+1)=2*C j
          · left; apply add all; rw [count,pow_succ,dbl,good,Nat.mul_comm]
          · right
            have low (b : Bool) (smaller : C (p j b)<C j) : 2*C (p j b)≤C j := by
              have ri : r≤(p j b).val := by
                have both := of_decide_eq_true internal
                cases b <;> first | exact both.1 | exact both.2
              rw [all _ ri (Nat.le_of_lt_succ (p j b).isLt),good] at smaller ⊢
              have mm : M (p j b)<M j := by
                by_contra! h
                have lim := Nat.pow_le_pow_right (by decide : 0<2) h
                omega
              rw [Nat.mul_comm,←pow_succ]
              exact Nat.pow_le_pow_right (by decide) mm
            have d : C (p j false)<C j ∨ C (p j true)<C j := by omega
            rw [count,pow_succ,←good]
            rcases d with h|h
            · have := low false h; omega
            · have := low true h; omega
        · right; rw [count,pow_succ]; omega
      · have count : M (j+1)=M j := by simp [M,tally,internal]
        have non : ¬(r≤(p j false).val ∧ r≤(p j true).val) := by
          simpa only [inner,decide_eq_true_eq] using internal
        have copy : C (j+1)=C j := by
          rcases chron j rj' (by omega) with e|e
          · have z := paths_before p r (p j true) (by omega)
            rw [e,show C (p j true)=0 from z,Nat.add_zero] at recu; exact recu
          · have z := paths_before p r (p j false) (by omega)
            rw [e,show C (p j false)=0 from z,Nat.zero_add] at recu; exact recu
        rcases previous with all|loss
        · exact Or.inl (add all (by rw [count,copy,all j rj' le_rfl]))
        · exact Or.inr (by rwa [count,copy])
  rcases step s rs le_rfl with ok|small
  · exact ok
  · rw [missed_before p (Nat.le_refl s)] at gain
    exact False.elim ((Nat.not_lt_of_ge small) gain)

end KS.PhysicalRight
