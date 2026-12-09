import PhysicalBypass
import PhysicalCrossingBounds

/-! Exactly three live crossing occurrences at the last nonstar gate force
a single later chronological use of its skipped predecessor. -/
namespace KS.PhysicalThree
open KS.Crossings KS.PhysicalBypass KS.PhysicalCrossingBounds
noncomputable section
open Classical

private def orient (p : Parents) : Parents := fun i b =>
  if (p i true).val ≤ (p i false).val then p i b else p i (!b)

private theorem orient_sides (p : Parents) (i : Nat) :
    ((orient p i false = p i false) ∧ (orient p i true=p i true)) ∨
    ((orient p i false = p i true) ∧ (orient p i true=p i false)) := by
  by_cases h : (p i true).val ≤ (p i false).val <;> simp [orient,h]

private theorem ordered (p : Parents) (i : Nat) :
    (orient p i true).val ≤ (orient p i false).val := by
  by_cases h : (p i true).val ≤ (p i false).val
  · simpa [orient,h] using h
  · simp [orient,h]; omega

private theorem cnt (p : Parents) (L : Nat) : holes (orient p) L = holes p L := by
  induction L with
  | zero => rfl
  | succ i ih =>
    simp only [holes,ih]
    rcases orient_sides p i with ⟨x,y⟩|⟨x,y⟩ <;> simp only [x,y,or_comm]

private theorem edge_mem (p : Parents) {r L : Nat} {e : Edge}
    (c : crossing p r e) (active : 0<paths p (e.1+1) L) : e∈cutSet p r L := by
  apply List.mem_toFinset.mpr
  exact List.count_pos_iff.mp (by rwa [occurrence_count p r e c L])

/-- No extra length and one fewer hole whenever a last nonstar edge cut
has exactly three live crossings in an increasing labelled addition chain.
Both slots of a doubled parent count separately, regardless of ordering. -/
theorem three_reduces (a : Nat→Nat) (p : Parents) {L r : Nat}
    (start : a 0=1) (inc : StrictMono a)
    (gates : ∀ i<L, a (i+1)=a (p i false)+a (p i true))
    (cut : r<L) (skip : (p r false).val<r ∧ (p r true).val<r)
    (read : ∃ i<L, ∃ b, (p i b).val=r)
    (live : ∀ j, 0<j → j≤L → 0<paths p j L)
    (last : ∀ i, r<i → i<L → (p i false).val=i ∨ (p i true).val=i)
    (size : (cutSet p (r+1) L).card=3) :
    ∃ (d : Nat) (x : Nat→Nat) (q : Parents), d≤L ∧ holes q d<holes p L ∧ x 0=1 ∧
      StrictMono x ∧ x d=a L ∧ ∀ i<d, x (i+1)=x (q i false)+x (q i true) := by
  obtain ⟨t,tL,b,uses⟩ := read
  have later : r<t := by
    have lim := (p t b).isLt
    have ne : r≠t := by intro eq; subst t; cases b <;> obtain ⟨hx,hy⟩ := skip <;> omega
    omega
  have inlet (e) : (r,e)∈cutSet p (r+1) L :=
    edge_mem p (show crossing p (r+1) (r,e) from ⟨(p r e).isLt,le_rfl⟩)
      (live _ (by omega) (by omega))
  have outlet : (t,b)∈cutSet p (r+1) L :=
    edge_mem p (show crossing p (r+1) (t,b) from ⟨by simp [source,uses],by dsimp; omega⟩)
      (live _ (by omega) (by omega))
  let E : Finset Edge := {(r,false),(r,true),(t,b)}
  have mem : E ⊆ cutSet p (r+1) L := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact inlet _
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact inlet _
    obtain rfl := Finset.mem_singleton.mp hx
    exact outlet
  have eq : E=cutSet p (r+1) L := by
    apply Finset.eq_of_subset_of_card_le mem
    simp [size,E,show r≠t by omega]
  let p' := orient p
  let k := (p' r false).val
  have smaller : k<r := by
    rcases orient_sides p r with ⟨x,y⟩|⟨x,y⟩ <;> dsimp [k,p'] <;> rw [x] <;> omega
  have sums (i) (hi : i<L) : a (i+1)=a (p' i false)+a (p' i true) := by
    rcases orient_sides p i with ⟨x,y⟩|⟨x,y⟩ <;> simp only [p',x,y] <;> rw [gates i hi] <;> omega
  have recv0 : (p' t false).val=t ∧ (p' t true).val=r := by
    have max := ordered p t
    have l₀ := (orient p t false).isLt
    have pair := last t later tL
    rcases orient_sides p t with ⟨x,y⟩|⟨x,y⟩ <;> cases b <;>
      simp only [p',x,y] at max l₀ ⊢ <;> omega
  have others (i) (ri : r<i) (iL : i<L) (it : i≠t) (d) : r<(p' i d).val := by
    suffices both : ∀ f, r<(p i f).val by
      rcases orient_sides p i with ⟨x,y⟩|⟨x,y⟩ <;> cases d <;> simp only [p',x,y] <;> exact both _
    intro f
    by_contra! past
    have counted := edge_mem p (show crossing p (r+1) (i,f) from ⟨by simp [source]; omega,by dsimp; omega⟩)
      (live _ (by omega) (by omega))
    rw [←eq] at counted
    simp only [E,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at counted
    omega
  obtain ⟨d,x,q,len,rank,one,strict,en,s⟩ := single_exit_rewrite a p' start inc sums smaller later tL
    rfl (ordered p r) recv0.1 (recv0.2 ▸ smaller) (recv0.2 ▸ le_rfl) (fun i ri iL it d => Or.inr (others i ri iL it d))
  exact ⟨d,x,q,len,by simpa only [p',cnt] using rank,one,strict,en,s⟩

/-- Once a last hole survives single-exit rewrites, the cut has at least
two later reads of the skipped block, at distinct chronological gates.
This holds regardless of the number of other earlier-index crossings. -/
theorem two_receivers_or_rewrite (a : Nat→Nat) (p : Parents) {L r : Nat}
    (start : a 0=1) (inc : StrictMono a)
    (gates : ∀ i<L, a (i+1)=a (p i false)+a (p i true))
    (skip : (p r false).val<r ∧ (p r true).val<r)
    (read : ∃ i<L, ∃ b, (p i b).val=r)
    (last : ∀ i, r<i → i<L → (p i false).val=i ∨ (p i true).val=i) :
    (∃ t<L, ∃ u<L, r<t ∧ r<u ∧ t≠u ∧
      (∃ b, (p t b).val=r) ∧ (∃ b, max (p r false).val (p r true).val < (p u b).val ∧ (p u b).val≤r)) ∨
    (∃ (d : Nat) (x : Nat→Nat) (q : Parents), d≤L ∧ holes q d<holes p L ∧ x 0=1 ∧
      StrictMono x ∧ x d=a L ∧ ∀ i<d, x (i+1)=x (q i false)+x (q i true)) := by
  obtain ⟨t,tL,b,uses⟩ := read
  have later : r<t := by
    have lim := (p t b).isLt
    have ne : r≠t := by intro eq; subst t; cases b <;> obtain ⟨hx,hy⟩ := skip <;> omega
    omega
  let k := max (p r false).val (p r true).val
  by_cases repeated : ∃ u<L, r<u ∧ t≠u ∧ ∃ d, k<(p u d).val ∧ (p u d).val≤r
  · obtain ⟨u,ul,ru,ne,d,ku,ur⟩ := repeated
    exact Or.inl ⟨t,tL,u,ul,later,ru,ne,⟨b,uses⟩,⟨d,ku,ur⟩⟩
  right
  let p' := orient p
  have head : (p' r false).val=k := by
    by_cases h : (p r true).val ≤ (p r false).val <;> simp [p',orient,k,h] <;> omega
  have smaller : k<r := max_lt skip.1 skip.2
  have sums (i) (hi : i<L) : a (i+1)=a (p' i false)+a (p' i true) := by
    rcases orient_sides p i with ⟨x,y⟩|⟨x,y⟩ <;> simp only [p',x,y] <;> rw [gates i hi] <;> omega
  have recv : (p' t false).val=t ∧ (p' t true).val=r := by
    have max := ordered p t
    have l₀ := (orient p t false).isLt
    have pair := last t later tL
    rcases orient_sides p t with ⟨x,y⟩|⟨x,y⟩ <;> cases b <;>
      simp only [p',x,y] at max l₀ ⊢ <;> omega
  have other (i) (ri : r<i) (iL : i<L) (it : i≠t) (d) : (p' i d).val≤k ∨ r<(p' i d).val := by
    have both (b) : (p i b).val≤k ∨ r<(p i b).val := by
      by_contra! h
      exact repeated ⟨i,iL,ri,Ne.symm it,b,h⟩
    rcases orient_sides p i with ⟨x,y⟩|⟨x,y⟩ <;> cases d <;> simp only [p',x,y] <;> exact both _
  obtain ⟨d,x,q,len,rank,one,strict,en,s⟩ := single_exit_rewrite a p' start inc sums smaller later tL
    head (head ▸ ordered p r) recv.1 (recv.2 ▸ smaller) (recv.2 ▸ le_rfl) other
  exact ⟨d,x,q,len,by simpa only [p',cnt] using rank,one,strict,en,s⟩

/-- At exactly four crossings, the two bypass injections account for the
entire rest of the live cut. In particular when the bypass consists of
one entry, both ordered additions must use precisely that entry. -/
theorem four_cut_shape (p : Parents) {r L t u : Nat} (cut : r<L) (tL : t<L) (uL : u<L)
    (rt : r<t) (ru : r<u) (ne : t≠u) (b d : Bool) (tb : (p t b).val=r)
    (ub : (p u d).val≤r) (live : ∀ j, 0<j → j≤L → 0<paths p j L)
    (size : (cutSet p (r+1) L).card=4) :
    cutSet p (r+1) L = {(r,false),(r,true),(t,b),(u,d)} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro e h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> apply edge_mem p
    · exact ⟨(p r false).isLt,le_rfl⟩
    · exact live _ (by dsimp; omega) (by dsimp; omega)
    · exact ⟨(p r true).isLt,le_rfl⟩
    · exact live _ (by dsimp; omega) (by dsimp; omega)
    · exact ⟨by simp [source,tb],by dsimp; omega⟩
    · exact live _ (by dsimp; omega) (by dsimp; omega)
    · exact ⟨by simp [source]; omega,by dsimp; omega⟩
    · exact live _ (by dsimp; omega) (by dsimp; omega)
  · simp [size,ne,show r≠t by omega,show r≠u by omega]

end
end KS.PhysicalThree
