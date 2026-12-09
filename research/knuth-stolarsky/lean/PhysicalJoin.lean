import PhysicalProtect
import PhysicalPorts

/-! Eliminate the least unresolved cut using only its actual inlet,
two live exits and the gate count between them. -/
namespace KS.PhysicalJoin
open KS.Blocks KS.PhysicalPieces KS.PhysicalPeeling KS.PhysicalFrontier
open KS.PhysicalObstruction KS.PhysicalInlet KS.PhysicalPorts

theorem exit_before {L h s o i t u} {w : Program L h} (m : Candidate L h s o i w)
    (cut : Cut w i t u) : u+1≤o := by
  obtain ⟨b,d,_,second,_⟩ := cut.wiring
  by_contra! late
  have := (sealed m).2 u (by omega) cut.finalUse d
  omega

theorem close {L h s o i t u} {w : Program L h} (m : Minimal L h s o i w)
    (cut : Cut w i t u) {Q d : Nat} (long : 2≤Q) (after : 0<d)
    (index : i+Q+1+d=u)
    (X : w.a u=2^d*(2^Q*w.a (i-1)+w.a i))
    (V : w.a (u+1)=w.a u+w.a i)
    (reads : ∀ j, u+1≤j → j<s → ∀ b, u+1≤(w.p j b).val ∨ (j=u+1 ∧ (w.p j b).val=u)) :
    False := by
  obtain ⟨k,older,e,entr⟩ := entrance (KS.PhysicalIngress.Ranked.mk (access m) m.fewer)
  let f : Fork := ⟨e,Q,d,entr.pos,long,after⟩
  have here := entr.index
  have pred : i-1=k+e := by omega
  have exit : exitIndex k f=u+1 := by dsimp [exitIndex,f]; omega
  have prec : exitIndex k f-1=u := by omega
  have physical : ForkAt w.a k older f := by
    change w.a (exitIndex k f-1)=2^d*(2^Q*(2^e*w.a k)+(2^e*w.a k+w.a older)) ∧
      w.a (exitIndex k f)=w.a (exitIndex k f-1)+(2^e*w.a k+w.a older)
    rw [prec,exit,←entr.power,←entr.saved]
    exact ⟨by simpa only [pred] using X,V⟩
  have boundary := exit_before m.toCandidate cut
  apply KS.PhysicalProtect.no_canonical m f (by have := m.index;omega) entr.ports physical
    (by rwa [exit])
  · intro j vj js
    exact m.between j (by have := cut.tLate; have := cut.ordered; omega) js
  · intro j vj js b
    simpa [exit] using reads j (by omega) js b
  · exact entr.shield

end KS.PhysicalJoin
