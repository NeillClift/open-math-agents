import PhysicalPeeling
import PhysicalSealedAccess

/-! A cut usable inside an arbitrary protected suffix. All additions through
the first live interface are chronological after the active hole. The
optional marked inlet protects its earlier operand as well as its
predecessor, so splitting a read cannot separate that inlet. -/
namespace KS.PhysicalFrontier
open KS.Crossings KS.PhysicalPieces KS.PhysicalPeeling KS.PhysicalObstruction KS.Endpoint
open KS.PhysicalCrossingBounds
noncomputable section
open Classical

def Chron (p : Parents) (j : Nat) := (p j false).val=j ∨ (p j true).val=j

/-- Labelled conditions at the inlet U=s and older live value u=o.
For a pure inlet they coincide. On an optional inlet U immediately follows
u, and an unprocessed hole cannot intervene between the older parent of U
and U. Every operand of the protected core from U onward is at least u. -/
structure Shield (p : Parents) (s o L : Nat) : Prop where
  core : ∀ j, s≤j → j<L → ∀ b, o≤(p j b).val
  inlet : o<s → ∀ i<s, Hole p i → ∀ b, i+1≤(p o b).val

structure Candidate (L h s o i : Nat) (q : Program L h) : Prop where
  bound : s≤L
  ports : Boundary q.a s o
  covered : Tail q.a s o L
  shield : Shield q.p s o L
  index : i<s
  hole : Hole q.p i
  between : ∀ j, i<j → j<s → Chron q.p j

private theorem last_before {L h s} {q : Program L h}
    (existsHole : ∃ j<s, Hole q.p j) : ∃ i<s, Hole q.p i ∧ ∀ j, i<j → j<s → Chron q.p j := by
  let misses := (Finset.range s).filter (Hole q.p)
  obtain ⟨r,rs,rh⟩ := existsHole
  have has : misses.Nonempty := ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr rs,rh⟩⟩
  let i := misses.max' has
  have im := Finset.mem_filter.mp (Finset.max'_mem misses has)
  refine ⟨i,Finset.mem_range.mp im.1,im.2,?_⟩
  intro j past js
  by_contra! failed
  have a := (q.p j false).isLt
  have b := (q.p j true).isLt
  have jh : Hole q.p j := by unfold Chron at failed; constructor <;> omega
  have ji := Finset.le_max' misses j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr js,jh⟩)
  change j≤i at ji
  omega

/-- Minimize the length of the part still to classify, then its final-hole
position, after minimizing total gate count and hole count. -/
structure Minimal (L h s o i : Nat) (q : Program L h) : Prop extends Candidate L h s o i q where
  shorter : Shorter L
  fewer : ∀ k<h, ¬Nonempty (Program L k)
  ranked : KS.PhysicalHoleProfile.Minimal q
  first : ∀ (v : Program L h) s' o' i', KS.PhysicalHoleProfile.profile v.p L ≤ KS.PhysicalHoleProfile.profile q.p L → Candidate L h s' o' i' v → s≤s'
  second : ∀ (v : Program L h) o' i', KS.PhysicalHoleProfile.profile v.p L ≤ KS.PhysicalHoleProfile.profile q.p L → Candidate L h s o' i' v → i≤i'

theorem target_iff : Target ↔ ¬∃ (L h s o i : Nat) (q : Program L h), Minimal L h s o i q := by
  constructor
  · rintro solved ⟨L,h,s,o,i,q,_⟩
    have site := labelled_site q.a q.p L q.start q.gate
    exact Nat.not_lt_of_ge (solved _ (entry_bounds site L le_rfl).1 L _ site) q.bad
  · intro clear
    by_contra failed
    have ex := mt KS.PhysicalHoleProfile.target_iff.mpr failed
    push Not at ex
    obtain ⟨L,h,b,bmin⟩ := ex
    let loc (s : Nat) := ∃ (v : Program L h) (o i : Nat), KS.PhysicalHoleProfile.Minimal v ∧ Candidate L h s o i v
    obtain ⟨i,iL,hole,chron⟩ := last_hole b
    have initial : ∃ s,loc s := ⟨L,b,L,i,bmin,le_rfl,.inl rfl,.empty L L,
      ⟨fun _ past end_ => False.elim (by omega),fun no => False.elim (by omega)⟩,iL,hole,chron⟩
    let s := Nat.find initial
    let pos (j : Nat) := ∃ (v : Program L h) (o : Nat), KS.PhysicalHoleProfile.Minimal v ∧ Candidate L h s o j v
    obtain ⟨v,o,j,mv,here⟩ := Nat.find_spec initial
    have atS : ∃ j,pos j := ⟨j,v,o,mv,here⟩
    obtain ⟨q,o',mq,cq⟩ := Nat.find_spec atS
    have good (v : Program L h) (eq : KS.PhysicalHoleProfile.profile v.p L ≤ KS.PhysicalHoleProfile.profile q.p L) :
        KS.PhysicalHoleProfile.Minimal v := ⟨mq.shorter,mq.fewer,fun x => eq.trans (mq.least x)⟩
    exact clear ⟨L,h,s,o',Nat.find atS,q,cq,mq.shorter,mq.fewer,mq,
      fun v t u j eq c => Nat.find_min' initial ⟨v,u,j,good v eq,c⟩,
      fun v u j eq c => Nat.find_min' atS ⟨v,u,good v eq,c⟩⟩


/-- A shorter protected inlet is an immediate descent, including after
a rewrite that changes the numerical endpoint or the parent assignment. -/
theorem no_earlier_port {L h s o i} {q : Program L h} (m : Minimal L h s o i q)
    (v : Program L h) {k u} (early : k<s) (bd : Boundary v.a k u)
    (tl : Tail v.a k u L) (sh : Shield v.p k u L)
    (rank : KS.PhysicalHoleProfile.profile v.p L ≤ KS.PhysicalHoleProfile.profile q.p L) : False := by
  have kL := early.le.trans m.bound
  obtain ⟨j,jk,hole,chron⟩ := last_before (unprocessed_hole v kL bd tl)
  exact Nat.not_le_of_gt early (m.first v k u j rank ⟨kL,bd,tl,sh,jk,hole,chron⟩)

theorem below_older {L h s o i} {q : Program L h} (m : Candidate L h s o i q) : i<o := by
  rcases m.ports with e|⟨e,_⟩
  · rw [e]; exact m.index
  · have high := m.shield.inlet (by omega) i m.index m.hole false
    have earlier := (q.p o false).isLt
    omega

/-- Every injection from at or below the skipped predecessor occurs
strictly before the older live inlet value. All the later protected holes
have both parents on the new side of this cut. -/
theorem sealed {L h s o i} {q : Program L h} (m : Candidate L h s o i q) :
    (∀ j, i<j → j<o → Chron q.p j) ∧
    (∀ j, o≤j → j<L → ∀ b, i+1≤(q.p j b).val) := by
  have os : o≤s := by rcases m.ports with e|⟨e,_⟩ <;> omega
  have io := below_older m
  refine ⟨fun j ij jo => m.between j ij (jo.trans_le os),?_⟩
  intro j oj jl b
  by_cases past : s≤j
  · exact io.trans_le (m.shield.core _ past jl b)
  · obtain e|⟨e,_⟩ := m.ports
    · omega
    · have oj' : o=j := by omega
      subst j
      exact m.shield.inlet (by omega) i m.index m.hole b

/-- The general cut bound still applies after an arbitrary already covered
suffix has been peeled away. -/
theorem at_most_five {L h s o i} {q : Program L h} (m : Minimal L h s o i q) :
    (cutSet q.p (i+1) L).card≤5 := by
  have loc := sealed m.toCandidate
  have io := below_older m.toCandidate
  apply KS.PhysicalAttach.sealed_at_most_five (u:=o-1) q m.shorter m.fewer (m.index.trans_le m.bound) m.hole
  · intro j ij pre _
    exact loc.1 j ij (by omega)
  · intro j _ past jl b
    exact loc.2 j (by omega) jl b

theorem access {L h s o i} {q : Program L h} (m : Minimal L h s o i q) : KS.PhysicalInlet.Access q i := by
  have loc := sealed m.toCandidate
  have io := below_older m.toCandidate
  apply KS.PhysicalSealedAccess.of_sealed (u:=o-1) m.ranked (m.index.trans_le m.bound) m.hole
  · intro j ij pre _; exact loc.1 j ij (by omega)
  · intro j _ past jl b; exact loc.2 j (by omega) jl b

end
end KS.PhysicalFrontier
