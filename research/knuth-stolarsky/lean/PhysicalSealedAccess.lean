import PhysicalHoleProfile
import PhysicalInlet

/-! All numeric replay inequalities for the four-slot inlet apply to any
chronologically accessible hole with a sealed suffix in the same minimal
program. -/
namespace KS.PhysicalSealedAccess
open KS.Crossings KS.PhysicalObstruction KS.PhysicalCrossingBounds KS.PhysicalFiveSealed
open KS.PhysicalLayers

theorem of_sealed {L h i u} {w : Program L h} (m : KS.PhysicalHoleProfile.Minimal w)
    (cut : i<L) (skip : Hole w.p i) (chron : Chron w.p i u L) (sealed : Sealed w.p i u L) :
    KS.PhysicalInlet.Access w i := by
  have live := all_live w.a w.p w.start w.gate m.shorter w.bad
  have before (e : Edge) (mem : e∈cutSet w.p (i+1) L) (j : Nat) (ij : i<j) (je : j≤e.1) :
      (w.p j false).val=j ∨ (w.p j true).val=j := by
    have tl := (frontier_crosses w.p (i+1) L (List.mem_toFinset.mp mem)).2
    exact chron j ij (je.trans (before_boundary sealed mem (by omega))) (by omega)
  obtain ⟨four,wiring⟩ := KS.PhysicalHoleProfile.four m cut skip chron sealed
  have chain := labelled_site w.a w.p L w.start w.gate
  have major : big w.p i+1=i := by
    have past : big w.p i<i := max_lt skip.1 skip.2
    by_contra! ne
    have width : 2≤i-big w.p i := by omega
    by_cases three : 3≤i-big w.p i
    · exact Nat.not_lt_of_ge (skip_three w.a w.p cut chain m.shorter w.increasing w.gate three) w.bad
    have dom (e : Edge) (mem : e∈cutSet w.p (i+1) L) : paths w.p (e.1+1) L≤paths w.p (i+1) L := by
      have cr := (frontier_crosses w.p (i+1) L (List.mem_toFinset.mp mem)).1
      apply paths_dominate
      exact KS.PhysicalFive.reaches_through (q:=w) (i:=i) (u:=e.1+1)
        (fun j ij je => before e mem j ij (by omega)) (by omega) _ cr.2 le_rfl
    have factor := four_factor_of_dominance w.a w.p cut past chain w.increasing w.gate rfl
      (live _ (by omega) cut) dom four.le
    have size : i-big w.p i=2 := by omega
    exact Nat.not_lt_of_ge (collapse_bound w.a w.p (e:=1) cut past chain m.shorter w.increasing
      w.gate rfl factor (by rw [size]; decide)) w.bad
  exact ⟨m.shorter,cut,skip,live,one_inlet chron sealed,four,major,wiring,before,
    fun _ he eLate => no_full w m.shorter m.fewer skip chron sealed he eLate⟩

end KS.PhysicalSealedAccess
