import PhysicalRightGates

/-! Which earlier value is available on the sole immediate return?
The exact full coefficient of a returned input must equal that of the
second marker. Thus it belongs to the same plateau. -/
namespace KS.PhysicalRight
open KS.Crossings KS.PhysicalCrossingBounds KS.PhysicalMinimal KS.PhysicalObstruction

theorem single_input (p : Parents) {r s L l : Nat} (rs : r≤s) (sl : s<L) (ls : l<s)
    (pair : ((p s false).val=s ∧ (p s true).val=l) ∨ ((p s true).val=s ∧ (p s false).val=l))
    (tail : ∀ j, s<j → j<L → s≤(p j false).val ∧ s≤(p j true).val) :
    paths p r L≤(paths p r s+paths p r l)*paths p s L := by
  let A := paths p r s+paths p r l
  have all (j : Nat) : s≤j → j≤L → paths p r j≤A*paths p s j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro sj jl
      by_cases start : j=s
      · subst j; rw [self_paths,Nat.mul_one]; exact Nat.le_add_right _ _
      cases j with
      | zero => omega
      | succ i =>
        have fr : paths p r (i+1)=paths p r (p i false)+paths p r (p i true) := by rw [paths,if_neg (by omega)]
        have sr : paths p s (i+1)=paths p s (p i false)+paths p s (p i true) := by rw [paths,if_neg (by omega)]
        by_cases atS : i=s
        · subst i
          have old := paths_before p s l ls
          rcases pair with ⟨x,y⟩|⟨x,y⟩ <;> rw [fr,sr,x,y,self_paths,old] <;> simp [A,Nat.add_comm]
        · have post := tail i (by omega) (by omega)
          rw [fr,sr,Nat.mul_add]
          exact Nat.add_le_add (ih _ (p i false).isLt post.1 (by have := (p i false).isLt;omega))
            (ih _ (p i true).isLt post.2 (by have := (p i true).isLt;omega))
  exact all L sl.le le_rfl

/-- If a parent of the gate immediately after the second injection is
older than that injection, it is its predecessor. The only other possible
label is the preceding injection's predecessor when the two uses are consecutive. -/
theorem return_parent_of_route {L h i t u : Nat} {q : Program L h}
    (m : Route q i u) (cut : KS.PhysicalInlet.Cut q i t u) (next : u+1<L)
    (b : Bool) (old : (q.p (u+1) b).val<u+1) :
    (q.p (u+1) b).val=u ∨ (u=t+1 ∧ (q.p (u+1) b).val=t) := by
  let s := u+1
  let r := i+1
  let k := (q.p s b).val
  let B := paths q.p r s
  let C := paths q.p r L
  let T := paths q.p s L
  let P := paths q.p r k
  let H := tally (missed q.p r s)
  let I := tally (inner q.p r)
  have it := cut.tLate; have tu := cut.ordered
  have rs : r≤s := by dsimp [r,s]; omega
  have sl : s<L := next
  have ks : k<s := old
  obtain ⟨tail,exact_,_⟩ := minimal_gates_of_route m cut
  have pair : ((q.p s false).val=s ∧ (q.p s true).val=k) ∨
      ((q.p s true).val=s ∧ (q.p s false).val=k) := by
    have prior := m.old (j:=s) (by dsimp [s];omega) sl (b:=b) (Nat.le_of_lt_succ old)
    cases b <;> dsimp only [k] at ks ⊢ <;> omega
  have innerS := inner_of_other_of_route m cut s (by dsimp [s];omega) sl (by dsimp [s];omega) (by dsimp [s];omega)
  have inactive : active q.p s s=false := by
    have z := paths_before q.p s k ks
    cases b <;> dsimp only [k] at z <;> simp [active,z]
  have missedS : missed q.p r s s=true := by simp [missed,show inner q.p r s=true from innerS,inactive]
  have bump : H s<H L := tally_lt_of_hit (Nat.le_refl s) sl missedS
  have localB : B=2^(H s) := by
    rw [show H s=I s from missed_before q.p (Nat.le_refl s)]
    exact exact_ s rs le_rfl
  have boost : 2*B≤2^(H L) := by
    rw [localB,Nat.mul_comm,←pow_succ]; exact Nat.pow_le_pow_right (by decide) bump
  have heavy := KS.PhysicalInlet.right_ratio_of_access m.access cut u (.inr rfl)
  change 3*2^(H L)*T<4*C at heavy
  have comp : C≤(B+P)*T := single_input q.p rs sl ks pair tail
  have substantial : B<2*P := by
    apply Nat.lt_of_mul_lt_mul_right (a:=T)
    have lb := Nat.mul_le_mul_right T (Nat.mul_le_mul_left 3 boost)
    have ub := Nat.mul_le_mul_left 4 comp
    simp only [Nat.mul_assoc,Nat.add_mul,Nat.mul_add] at ub lb heavy ⊢
    omega
  have rk : r≤k := by by_contra! early; have z := paths_before q.p r k early; change P=0 at z; omega
  have oldP : P=2^(I k) := exact_ k rk ks.le
  have topP : B=2^(I s) := exact_ s rs le_rfl
  have no (v : Nat) (kv : k≤v) (vs : v<s) : inner q.p r v≠true := by
    intro hit
    have up : I k<I s := tally_lt_of_hit kv vs hit
    have neq : 2*P≤B := by
      rw [oldP,topP,Nat.mul_comm,←pow_succ]
      exact Nat.pow_le_pow_right (by decide) up
    omega
  have oldAt (v : Nat) (kv : k≤v) (vs : v<s) : v=t ∨ v=u := by
    by_contra! neither
    exact no v kv vs (inner_of_other_of_route m cut v (by dsimp [r] at rk;omega) (by omega) neither.1 neither.2)
  have pos₁ := oldAt k le_rfl ks
  by_cases eq : k=u
  · exact Or.inl eq
  have pos₂ := oldAt (u-1) (by dsimp [s] at ks;omega) (by dsimp [s];omega)
  right
  exact ⟨by omega,by change k=t; omega⟩

theorem return_parent {L h i t u : Nat} {q : Program L h}
    (m : Minimal (i:=i) q) (cut : KS.PhysicalInlet.Cut q i t u) (next : u+1<L)
    (b : Bool) (old : (q.p (u+1) b).val<u+1) :
    (q.p (u+1) b).val=u ∨ (u=t+1 ∧ (q.p (u+1) b).val=t) :=
  return_parent_of_route (Route.of_last m) cut next b old

end KS.PhysicalRight
