import PhysicalFive
import PhysicalMinimal
import PhysicalTopSplit
import PhysicalLayers

/-! At the last hole of a counterexample minimizing length, number of holes,
and last-hole position, exactly two later gates read the immediately bypassed
value. No other pre-hole parent is read across this cut. -/
namespace KS.PhysicalFour
open KS.Crossings KS.PhysicalObstruction KS.PhysicalCrossingBounds KS.PhysicalMinimal

theorem twice {L h i} {q : Program L h} (m : Minimal (i:=i) q) :
    ∃ t<L, ∃ u<L, i<t ∧ t<u ∧ ∃ b d : Bool, (q.p t b).val=i ∧ (q.p u d).val=i := by
  have ob := m.1
  obtain ⟨t,tL,b,read⟩ := has_read q.a q.p q.start q.gate ob.shorter q.bad i
    (Nat.zero_lt_of_lt ob.skip.1) ob.atGate
  have later (j : Nat) (c : Bool) (eq : (q.p j c).val=i) : i<j := by
    have sz := (q.p j c).isLt
    have non : i≠j := by intro z; subst j; cases c <;> obtain ⟨a,b⟩ := ob.skip <;> omega
    omega
  have atT := later t b read
  by_cases other : ∃ u<L, u≠t ∧ ∃ d, (q.p u d).val=i
  · obtain ⟨u,uL,ne,d,eq⟩ := other
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact ⟨u,uL,t,tL,later _ _ eq,lt,d,b,eq,read⟩
    · exact ⟨t,tL,u,uL,atT,gt,b,d,read,eq⟩
  · cases i with
    | zero => exact False.elim (Nat.not_lt_zero _ ob.skip.1)
    | succ i =>
      have only (j : Nat) (c : Bool) (_ : i+1<j) (end_ : j<L) (eq : (q.p j c).val=i+1) : j=t := by
        by_contra ne
        exact other ⟨j,end_,ne,c,eq⟩
      obtain ⟨v,p,one,inc,fin,gates,le,star⟩ := KS.PhysicalTopSplit.split q.a q.p q.start q.increasing
        q.gate ob.skip atT tL ob.laterStar ⟨b,read⟩ only
      exact False.elim (no_earlier m ⟨v,p,one,inc,gates,rfl,fin ▸ q.bad⟩
        (q.count ▸ le) (fun j aj jL => .inl (star j aj jL)))

private theorem member {L h i} {q : Program L h} (ob : Obstruction L h q i)
    {t : Nat} {b : Bool} (past : i<t) (tL : t<L) (read : (q.p t b).val=i) :
    (t,b) ∈ cutSet q.p (i+1) L := by
  apply List.mem_toFinset.mpr
  apply List.count_pos_iff.mp
  rw [occurrence_count q.p (i+1) (t,b) ⟨by change (q.p t b).val<i+1; omega,by dsimp; omega⟩ L]
  exact ob.live _ (by dsimp; omega) (by dsimp; omega)

theorem exactly_four {L h i} {q : Program L h} (m : Minimal (i:=i) q) :
    (cutSet q.p (i+1) L).card=4 := by
  rcases KS.PhysicalSurplus.four_or_five m.1 with four|five
  · exact four
  · obtain ⟨t,tL,u,uL,it,tu,b,d,xt,xu⟩ := twice m
    have absurd := KS.PhysicalFive.increasing_sources m.1 five (member m.1 it tL xt)
      (member m.1 (it.trans tu) uL xu) it tu
    change (q.p t b).val<(q.p u d).val at absurd
    omega

/-- Every potential obstruction reduces to a single skipped entry, whose
two future reads exhaust the entire cut together with the two hole operands. -/
theorem shape {L h i} {q : Program L h} (m : Minimal (i:=i) q) :
    KS.PhysicalLayers.big q.p i+1=i ∧
    ∃ t<L, ∃ u<L, i<t ∧ t<u ∧ ∃ b d : Bool, (q.p t b).val=i ∧ (q.p u d).val=i ∧
      cutSet q.p (i+1) L={(i,false),(i,true),(t,b),(u,d)} := by
  have o := m.1
  have four := exactly_four m
  have width : i-KS.PhysicalLayers.big q.p i≤1 := by
    by_contra! ge
    exact Nat.not_lt_of_ge (KS.PhysicalLayers.four_skip_two q.a q.p o.atGate
      (labelled_site q.a q.p L q.start q.gate) o.shorter q.increasing q.gate ge o.laterStar
      four.le) q.bad
  have low : KS.PhysicalLayers.big q.p i<i := max_lt o.skip.1 o.skip.2
  obtain ⟨t,tL,u,uL,it,tu,b,d,xt,xu⟩ := twice m
  exact ⟨by omega,t,tL,u,uL,it,tu,b,d,xt,xu,
    KS.PhysicalThree.four_cut_shape q.p o.atGate tL uL it (it.trans tu) tu.ne b d xt xu.le o.live four⟩

end KS.PhysicalFour
