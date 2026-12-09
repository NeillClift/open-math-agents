import PhysicalPieces
import PhysicalMinimal

/-! Process a difficult program from the right. The protected portion is
recorded by its actual physical gate positions, two live input indices,
and the equations of each normalized fork and ordinary piece. -/
namespace KS.PhysicalPeeling
open KS.Blocks KS.PhysicalPieces KS.PhysicalObstruction KS.PhysicalMinimal KS.Endpoint

/-- A suffix from the inlet (s,o) to the physical endpoint L. The other
boundary value may be the input itself or the predecessor at a marked end. -/
inductive Tail (a : Nat → Nat) : Nat → Nat → Nat → Prop
  | empty (L o : Nat) : Tail a L o L
  | fork {s o n L} (f : Fork) (ok : ForkAt a s o f)
      (ordinary : Slice a (exitIndex s f) n (exitIndex s f-1)) (b : Bool)
      (mark : CanMark a (exitIndex s f) n b)
      (later : Tail a (exitIndex s f+n) (back (exitIndex s f) n b true) L) :
      Tail a s o L

theorem Tail.attach {a s o L} (t : Tail a s o L) (prefix_ : Cover a s o) :
    ∃ u, Cover a L u := by
  induction t with
  | empty => exact ⟨_,prefix_⟩
  | fork f ok sl b mark rest ih => exact ih (.next prefix_ f ok sl b mark)

def Boundary (a : Nat → Nat) (s o : Nat) := o=s ∨ (s=o+1 ∧ a s≠2*a o)

private theorem initial {L h} (q : Program L h) {s o : Nat} (sL : s≤L) (ports : Boundary q.a s o)
    (chron : ∀ j<s, (q.p j false).val=j ∨ (q.p j true).val=j) : Cover q.a s o := by
  have sl : Slice q.a 0 s 0 := by
    intro j js
    obtain left|right := chron j js
    · refine ⟨(q.p j true).val,by simpa using Nat.le_of_lt_succ (q.p j true).isLt,?_,Or.inl (Nat.zero_le _)⟩
      simpa [left] using q.gate j (by omega)
    · refine ⟨(q.p j false).val,by simpa using Nat.le_of_lt_succ (q.p j false).isLt,?_,Or.inl (Nat.zero_le _)⟩
      rw [Nat.zero_add,Nat.zero_add,q.gate j (by omega),right,Nat.add_comm]
  rcases ports with e|⟨e,nd⟩
  · subst o
    simpa [back] using Cover.first sl false (by simp [CanMark])
  · have valid : CanMark q.a 0 s true := fun _ => ⟨o,e,by simpa using nd⟩
    simpa [back,e] using Cover.first sl true valid

/-- A protected suffix whose remaining prefix is chronological cannot be
a counterexample, including at a coincident or an empty port. -/
theorem unprocessed_hole {L h s o} (q : Program L h) (sL : s≤L) (ports : Boundary q.a s o)
    (t : Tail q.a s o L) : ∃ j<s, Hole q.p j := by
  by_contra! none
  have chron (j : Nat) (js : j<s) : (q.p j false).val=j ∨ (q.p j true).val=j := by
    have small := none j js
    have f := (q.p j false).isLt
    have tt := (q.p j true).isLt
    unfold Hole at small; omega
  obtain ⟨u,cover⟩ := t.attach (initial q sL ports chron)
  exact Nat.not_lt_of_ge (covered_chain (labelled_site q.a q.p L q.start q.gate) cover) q.bad

/-- The least unresolved inlet over all programs with minimum length and
minimum hole count. The protected suffix may be arbitrarily long. -/
structure Frontier (L h s o : Nat) (q : Program L h) : Prop where
  shorter : KS.PhysicalCrossingBounds.Shorter L
  fewer : ∀ k<h, ¬Nonempty (Program L k)
  bound : s≤L
  ports : Boundary q.a s o
  tail : Tail q.a s o L
  least : ∀ (v : Program L h) k u, k≤L → Boundary v.a k u → Tail v.a k u L → s≤k

def CoveredFailure : Prop := ∃ (L h s o : Nat) (q : Program L h),
  Frontier L h s o q ∧ ∃ j<s, Hole q.p j

/-- It suffices to move the inlet to an earlier gate of any equal-rank bad
physical program, or discharge it by a smaller construction. The witness
is obtained by minimizing a natural index after the two program minima. -/
theorem target_iff : Target ↔ ¬CoveredFailure := by
  classical
  constructor
  · rintro target ⟨L,h,s,o,q,_,_⟩
    have site := labelled_site q.a q.p L q.start q.gate
    exact Nat.not_lt_of_ge (target _ (entry_bounds site L le_rfl).1 L _ site) q.bad
  · intro clear
    by_contra failed
    obtain ⟨L,h,shorter,fewer,⟨b⟩⟩ := least_program failed
    let loc (s : Nat) := ∃ (c : Program L h) (o : Nat), s≤L ∧ Boundary c.a s o ∧ Tail c.a s o L
    have existsLoc : ∃ s,loc s := ⟨L,b,L,le_rfl,.inl rfl,.empty L L⟩
    obtain ⟨q,o,le,ports,tail⟩ := Nat.find_spec existsLoc
    exact clear ⟨L,h,Nat.find existsLoc,o,q,⟨shorter,fewer,le,ports,tail,
      fun v k u kL bd tl => Nat.find_min' existsLoc ⟨v,u,kL,bd,tl⟩⟩,
      unprocessed_hole q le ports tail⟩

end KS.PhysicalPeeling
