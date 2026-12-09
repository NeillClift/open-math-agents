import PhysicalRightExceptions

/-! Move the first use of z one place to the right across the exceptional
addition. The middle tape value changes. The parent-labelled program,
all prefix hole totals and all surviving values are exhibited explicitly. -/
namespace KS.PhysicalRight
open KS.Crossings KS.PhysicalBypass KS.PhysicalObstruction KS.PhysicalMinimal

def shiftedValue (a : Nat→Nat) (t j : Nat) : Nat := if j=t+1 then 2*a t else a j

def shiftedParents (p : Parents) (i t : Nat) : Parents := fun j b =>
  if j=t then Fin.last j else if j=t+1 then
    if b then ⟨min i j,Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ else Fin.last j
  else p j b

theorem absorb {L h i t : Nat} (q : Program L h)
    (it : i<t) (tl : t+2<L)
    (first : q.a (t+1)=q.a t+q.a i) (jump : q.a (t+2)=q.a (t+1)+q.a t)
    (chron₁ : (q.p t false).val=t ∨ (q.p t true).val=t)
    (chron₂ : (q.p (t+1) false).val=t+1 ∨ (q.p (t+1) true).val=t+1)
    (unused : ∀ j, t+1<j → j<L → ∀ b : Bool, (q.p j b).val≠t+1) :
    ∃ c : Program L h, c.a=shiftedValue q.a t ∧ c.p=shiftedParents q.p i t ∧
      ∀ v, holes c.p v=holes q.p v := by
  let a := shiftedValue q.a t
  let p := shiftedParents q.p i t
  have pos (j : Nat) : 0<q.a j := by have z := q.increasing.monotone (Nat.zero_le j); rw [q.start] at z; omega
  have keep (j : Nat) (ne : j≠t+1) : a j=q.a j := if_neg ne
  have shift : a (t+1)=2*q.a t := if_pos rfl
  have sameP (j : Nat) (n₁ : j≠t) (n₂ : j≠t+1) (b : Bool) : p j b=q.p j b := by
    simp [p,shiftedParents,n₁,n₂]
  have at₁ (b : Bool) : (p t b).val=t := by simp [p,shiftedParents]
  have at₂ : (p (t+1) false).val=t+1 ∧ (p (t+1) true).val=i := by
    simp [p,shiftedParents,Nat.min_eq_left (show i≤t+1 by omega)]
  have inc : StrictMono a := by
    apply strictMono_nat_of_lt_succ
    intro j
    by_cases one : j=t
    · subst j; rw [shift,keep _ (by omega)]; have := pos t; omega
    by_cases two : j=t+1
    · subst j; rw [shift,keep (t+2) (by omega),jump,first]; have := pos i; omega
    rw [keep _ two,keep _ (by omega)]
    exact q.increasing (Nat.lt_succ_self _)
  have gates (j : Nat) (jl : j<L) : a (j+1)=a (p j false)+a (p j true) := by
    by_cases one : j=t
    · subst j; rw [shift,at₁,at₁,keep _ (by omega)]; omega
    by_cases two : j=t+1
    · subst j
      rw [keep _ (by omega),at₂.1,at₂.2,shift,keep i (by omega),jump,first]
      omega
    have safe (b : Bool) : (q.p j b).val≠t+1 := by
      by_cases earlier : j≤t
      · have := (q.p j b).isLt; omega
      · exact unused j (by omega) jl b
    rw [sameP _ one two false,sameP _ one two true,keep _ (by omega),keep _ (safe false),
      keep _ (safe true),q.gate j jl]
  have count (v : Nat) : holes p v=holes q.p v := by
    induction v with
    | zero => rfl
    | succ j ih =>
      simp only [holes,ih]
      by_cases one : j=t
      · subst j; simp [at₁,chron₁]
      by_cases two : j=t+1
      · subst j; simp [at₂.1,chron₂]
      rw [sameP _ one two false,sameP _ one two true]
  exact ⟨⟨a,p,(keep 0 (by omega)).trans q.start,inc,gates,(count L).trans q.count,
    by rw [keep _ (by omega)];exact q.bad⟩,rfl,rfl,count⟩

theorem absorb_cut {L h i t u : Nat} {q : Program L h}
    (m : Minimal (i:=i) q) (cut : KS.PhysicalInlet.Cut q i t u)
    (extra : ∃ b, (q.p (t+1) b).val=t) :
    ∃ c : Program L h, c.a=shiftedValue q.a t ∧ c.p=shiftedParents q.p i t ∧
      ∀ v, holes c.p v=holes q.p v := by
  have it := cut.tLate; have tu := extra_requires_double m cut extra; have ul := cut.finalUse
  have same := injection_eq m cut t (.inl rfl)
  have jump := sum_with m (by omega : i<t+1) (by omega : t+1<L) (Nat.lt_succ_self t) extra
  apply absorb q it (by omega) same jump (m.1.laterStar t it (by omega)) (m.1.laterStar (t+1) (by omega) (by omega))
  intro j early jl b
  by_cases before : j<u
  · have g := (minimal_gates m cut).2.2 j (by omega) before (by omega) b
    omega
  by_cases sameJ : j=u
  · subst j
    obtain ⟨bb,dd,_,read,_⟩ := cut.wiring
    have chr := m.1.laterStar u (by omega) ul
    cases b <;> cases dd <;> omega
  by_cases touch : j=u+1
  · subst j; intro e; have lk := return_parent m cut jl b (by omega)
    omega
  have tail := (minimal_gates m cut).1 j (by omega) jl
  cases b <;> omega

end KS.PhysicalRight
