import PhysicalObstruction

/-! Refine the two standard minima by the position of the last nonstar
gate. Deleting a skipped entry and restoring it later can lower this
position without decreasing length or the total number of holes. -/
namespace KS.PhysicalMinimal
open KS.Crossings KS.PhysicalObstruction KS.Endpoint

def Minimal {L h i : Nat} (b : Program L h) : Prop :=
  Obstruction L h b i ∧ ∀ (c : Program L h) j, j<L → Hole c.p j →
    (∀ k, j<k → k<L → (c.p k false).val=k ∨ (c.p k true).val=k) → i≤j

theorem target_iff : Target ↔ ¬∃ (L h i : Nat) (b : Program L h), Minimal (i:=i) b := by
  classical
  constructor
  · intro ht ⟨L,h,i,b,m⟩
    exact (PhysicalObstruction.target_iff.mp ht) ⟨L,h,b,i,m.1⟩
  · intro none
    by_contra fail
    obtain ⟨L,h,shorter,fewer,⟨b⟩⟩ := least_program fail
    let achieves (i : Nat) := ∃ c : Program L h, i<L ∧ Hole c.p i ∧
      ∀ j, i<j → j<L → (c.p j false).val=j ∨ (c.p j true).val=j
    obtain ⟨j,hj,skip,last⟩ := last_hole b
    have nonempty : ∃ i, achieves i := ⟨j,b,hj,skip,last⟩
    obtain ⟨c,ci,missing,tail⟩ := Nat.find_spec nonempty
    exact none ⟨L,h,Nat.find nonempty,c,of_last c shorter fewer ci missing tail,
      fun d k hk hole rest => Nat.find_min' nonempty ⟨d,hk,hole,rest⟩⟩

theorem no_earlier {L h i} {b : Program L h} (m : Minimal (i:=i) b)
    {k : Nat} (c : Program L k) (le : k≤h)
    (rest : ∀ j, i≤j → j<L → (c.p j false).val=j ∨ (c.p j true).val=j) : False := by
  rcases lt_or_eq_of_le le with low|eq
  · exact m.1.fewer _ low ⟨c⟩
  · subst k
    obtain ⟨j,jL,jh,last⟩ := last_hole c
    have ij := m.2 c j jL jh last
    obtain ⟨f,t⟩ := jh
    rcases rest j ij jL with a|a <;> omega

end KS.PhysicalMinimal
