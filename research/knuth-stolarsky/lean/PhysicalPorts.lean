import PhysicalIngress
import PhysicalFrontier

/-! Actual older and full input labels for a normalized fork. When the
optional addition doubles, absorb it into the fork's initial power and
choose one common port; a nondoubling retains two distinct input ports. -/
namespace KS.PhysicalPorts
open KS.PhysicalIngress KS.PhysicalLayers KS.PhysicalPeeling KS.PhysicalFrontier
open KS.PhysicalObstruction KS.PhysicalInlet

structure Entrance {L h : Nat} (q : Program L h) (i s o e : Nat) : Prop where
  pos : 0<e
  index : s+e+1=i
  ports : Boundary q.a s o
  shield : Shield q.p s o L
  power : q.a (s+e)=2^e*q.a s
  saved : q.a i=q.a (s+e)+q.a o
  doubled : q.a (i+1)=2*q.a (s+e)

/-- Choose the inlet and cover its entire remaining right side using
the original parent labels, including any later protected holes. -/
theorem of_block {L h i k j w : Nat} {q : Program L h} (m : Ranked q i)
    (f : LeftBlock q.p q.a i k j w) :
    ∃ s e, Entrance q i s j e := by
  let a := q.a
  have kL : k<L := by have := m.1.atGate; have := f.next; omega
  have closed := beyond_saved m f.next (by have := f.distance; omega)
    f.savedParents.1 f.savedParents.2 f.headParents.1 f.headParents.2 f.doubling
  have first : q.a i=q.a k+q.a j := by
    rw [f.next,q.gate k kL,←split_pair,f.savedParents.1,f.savedParents.2]
  have second : q.a (i+1)=2*q.a k := by
    rw [q.gate i m.1.atGate,←split_pair,f.headParents.1,f.headParents.2]; omega
  by_cases pure : w=j
  · have firstDouble : q.a (j+1)=2*q.a j := by rw [f.entryValue,pure]; omega
    have jj := endpoint_doubles j (by have := f.distance; omega) firstDouble
    refine ⟨j,k-j,?_⟩
    have atK : j+(k-j)=k := by have := f.distance; omega
    refine ⟨by have := f.distance; omega,by rw [atK,←f.next],Or.inl rfl,?_,?_,by rw [atK,first],by rw [atK,second]⟩
    · refine ⟨?_,fun no => False.elim (by omega)⟩
      intro d past dL b
      by_cases dj : d=j
      · subst d; rw [jj]
      · exact closed d (by omega) dL b
    · have e : k-j=(k-(j+1))+1 := by have := f.distance; omega
      rw [atK,f.growth,firstDouble,e,pow_succ,Nat.mul_assoc]
  · have wj := lt_of_le_of_ne f.older pure
    have proper : q.a (j+1)≠2*q.a j := by have := q.increasing wj; rw [f.entryValue]; omega
    have atK : j+1+(k-(j+1))=k := by have := f.distance; omega
    refine ⟨j+1,k-(j+1),?_⟩
    refine ⟨by have := f.distance; omega,by rw [atK,←f.next],Or.inr ⟨rfl,proper⟩,?_,
      by rw [atK,f.growth],by rw [atK,first],by rw [atK,second]⟩
    refine ⟨fun d start dL b => closed d (by omega) dL b,?_⟩
    intro _ d before hole b
    have old : d<w := by
      by_contra! dw
      have step := f.chronology d dw (by have := f.distance; omega)
      have l := hole.1
      have r := hole.2
      dsimp [big] at step; omega
    have minor := f.entryParents.2
    cases b <;> dsimp [side] at minor <;> omega

theorem entrance {L h i : Nat} {q : Program L h} (m : Ranked q i) :
    ∃ s o e, Entrance q i s o e := by
  obtain ⟨k,j,w,block⟩ := block_of_access m
  obtain ⟨s,e,ok⟩ := of_block m block
  exact ⟨s,j,e,ok⟩

end KS.PhysicalPorts
