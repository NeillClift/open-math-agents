import PhysicalFive
import PhysicalAttach

/-! Five-occurrence cuts with a sealed suffix. The chronological gates
need only extend through the last use of an old-side operand. -/
namespace KS.PhysicalFiveSealed
open KS.Crossings KS.PhysicalObstruction KS.PhysicalSix KS.PhysicalFive KS.PhysicalAttach
open KS.PhysicalCrossingBounds

def Chron (p : Parents) (i u L : Nat) : Prop :=
  ∀ j, i<j → j≤u → j<L → (p j false).val=j ∨ (p j true).val=j

def Sealed (p : Parents) (i u L : Nat) : Prop :=
  ∀ j, i<j → u<j → j<L → ∀ b, i<(p j b).val

theorem before_boundary {L i u} {p : Parents} (sealed : Sealed p i u L)
    {e : Edge} (he : e∈cutSet p (i+1) L) (after : i<e.1) : e.1≤u := by
  obtain ⟨cr,tl⟩ := frontier_crosses p (i+1) L (List.mem_toFinset.mp he)
  by_contra! beyond
  have low := cr.1
  have hi := sealed e.1 after beyond tl e.2
  change (p e.1 e.2).val<i+1 at low
  omega

theorem one_inlet {p : Parents} {i u L} (chron : Chron p i u L) (sealed : Sealed p i u L) :
    OneInlet p (i+1) L := by
  intro j ij jl
  by_cases old : j≤u
  · rcases chron j ij old jl with a|a
    · exact Or.inl (by rw [a]; exact ij)
    · exact Or.inr (by rw [a]; exact ij)
  · exact Or.inl (sealed j ij (by omega) jl false)

theorem no_full {L h i u : Nat} (w : Program L h) (shorter : Shorter L)
    (fewer : ∀ k<h, ¬Nonempty (Program L k)) (skip : Hole w.p i)
    (chron : Chron w.p i u L) (sealed : Sealed w.p i u L)
    {e : Edge} (mem : e∈cutSet w.p (i+1) L) (after : i<e.1) : ¬Full w.p i L e := by
  rcases e with ⟨t,b⟩
  intro full
  have tl := (frontier_crosses w.p (i+1) L (List.mem_toFinset.mp mem)).2
  change t+1≤L at tl
  have boundary : t≤u := before_boundary sealed mem after
  have live := all_live w.a w.p w.start w.gate shorter w.bad
  obtain ⟨v,q,one,S,less⟩ := surplus_under_suffix w.a w.p b w.start w.increasing w.gate skip
    after tl (fun j ij jt => chron j ij (jt.trans boundary) (by omega)) full
    (fun j tj jl => live j (by omega) jl)
  have size : t+1+(L-(t+1))=L := by omega
  have end_ := S.suffixVal (L-(t+1))
  have gate := S.gate
  rw [size] at end_ gate
  exact fewer _ (less.trans_le w.count.le) ⟨⟨S.val,S.parents,(S.prefVal 0 (by omega)).trans one,
    S.inc,gate,rfl,end_ ▸ w.bad⟩⟩

theorem sealed_increasing_sources {L h i u} (w : Program L h) (shorter : Shorter L)
    (fewer : ∀ k<h, ¬Nonempty (Program L k)) (cut : i<L) (skip : Hole w.p i)
    (chron : Chron w.p i u L) (sealed : Sealed w.p i u L)
    (card : (cutSet w.p (i+1) L).card=5) {e f : Edge}
    (he : e∈cutSet w.p (i+1) L) (hf : f∈cutSet w.p (i+1) L) (late : i<e.1)
    (order : e.1<f.1) : source w.p e < source w.p f := by
  have live := all_live w.a w.p w.start w.gate shorter w.bad
  have route := one_inlet chron sealed
  apply increasing_sources_of_cut (q:=w) (i:=i) ?_ card he hf late order
  refine ⟨cut,skip,shorter,live,?_,route,fun _ h l => no_full w shorter fewer skip chron sealed h l,?_⟩
  · intro m hm
    by_contra! low
    have v := four_to_six w.a w.p (labelled_site w.a w.p L w.start w.gate) shorter
      (fun _ _ le _ => w.increasing.monotone le) w.gate cut skip (live _ (by omega) cut) route
      (by omega) (by omega) hm (by simpa [card] using low)
    exact Nat.not_lt_of_ge v w.bad
  · intro e _ f mf ie ef
    have end_ := (frontier_crosses w.p (i+1) L (List.mem_toFinset.mp mf)).2
    have bound := before_boundary sealed mf (ie.trans ef)
    exact reaches_through (q:=w) (u:=f.1+1) (fun j ij jf => chron j ij (by omega) (by omega))
      (by omega) _ (by omega) le_rfl

end KS.PhysicalFiveSealed
