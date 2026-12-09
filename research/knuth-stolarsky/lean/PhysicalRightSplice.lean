import PhysicalRightReturn
import PhysicalRepairs

/-! Translate local chronological repairs into contradictions for the
physical minimum. A replacement need retain only the labelled inputs
which some later gate reads. -/
namespace KS.PhysicalRight
open KS.Crossings KS.PhysicalBypass KS.PhysicalAttach KS.PhysicalObstruction KS.PhysicalMinimal

theorem reject_splice_of_route {L h i t rank u : Nat} {q : Program L h} (m : Route q i u)
    (tL : t≤L) {old : List Nat} (tree : Built rank (q.a t) old)
    (size : old.length≤t) (better : rank<holes q.p t)
    (avail : ∀ j, Read q.p t L j → q.a j∈q.a t::old) : False := by
  obtain ⟨a,p,one,inc,last,gates,hh,seen⟩ := tree.realize
  obtain ⟨S⟩ := reattach q.a a q.p p tL q.increasing inc last q.gate gates
    (fun j hj => seen _ (avail j hj))
  let k := old.length+(L-t)
  have en : S.val k=q.a L := by
    have e := S.suffixVal (L-t); simpa [k,show t+(L-t)=L by omega] using e
  have st : S.val 0=1 := (S.prefVal _ (by omega)).trans one
  have endBad : L<score (S.val k) := by rw [en]; exact q.bad
  have rankLt : holes S.parents k<h := by
    have v := S.count (L-t) (by omega)
    rw [show t+(L-t)=L by omega,hh,q.count] at v
    change holes S.parents k + holes q.p t = rank+h at v
    omega
  have kL : k≤L := by dsimp [k]; omega
  rcases lt_or_eq_of_le kL with low|same
  · have bound := m.access.shorter _ k _ low (labelled_site S.val S.parents k st S.gate)
    exact Nat.not_lt_of_ge (by change score (S.val k)≤k at bound; omega) endBad
  · have g := S.gate
    change ∀ j<k, _ at g
    rw [same] at g rankLt endBad
    exact m.fewer _ rankLt ⟨⟨S.val,S.parents,st,S.inc,g,rfl,endBad⟩⟩

theorem reject_splice {L h i t rank : Nat} {q : Program L h} (m : Minimal (i:=i) q)
    (tL : t≤L) {old : List Nat} (tree : Built rank (q.a t) old)
    (size : old.length≤t) (better : rank<holes q.p t)
    (avail : ∀ j, Read q.p t L j → q.a j∈q.a t::old) : False :=
  reject_splice_of_route (Route.of_last (u:=i) m) tL tree size better avail

theorem rank_drop_of_route {L h i j t rank u : Nat} {q : Program L h} (m : Route q i u)
    (old : rank≤holes q.p j) (ji : j≤i) (it : i<t) :
    rank<holes q.p t := by
  have inc := holes_mono q.p ji
  have keep := holes_mono q.p (show i+1≤t by omega)
  have hole : ¬((q.p i false).val=i ∨ (q.p i true).val=i) := by
    have := m.access.skip.1; have := m.access.skip.2; omega
  simp only [holes,if_neg hole] at keep
  omega

theorem rank_drop {L h i j t rank : Nat} {q : Program L h} (m : Minimal (i:=i) q)
    (old : rank≤holes q.p j) (ji : j≤i) (it : i<t) :
    rank<holes q.p t :=
  rank_drop_of_route (Route.of_last (u:=i) m) old ji it

theorem injection_eq_of_route {L h i t u : Nat} {q : Program L h} (m : Route q i u)
    (cut : KS.PhysicalInlet.Cut q i t u) (j : Nat) (which : j=t ∨ j=u) :
    q.a (j+1)=q.a j+q.a i := by
  obtain ⟨b,d,et,eu,_⟩ := cut.wiring
  have it := cut.tLate; have tu := cut.ordered; have ul := cut.finalUse
  obtain ⟨a,read⟩ : ∃ a, (q.p j a).val=i := by
    rcases which with rfl|rfl <;> first | exact ⟨_,et⟩ | exact ⟨_,eu⟩
  have ij : i<j := by omega
  have jl : j<L := by omega
  have next := m.old (j:=j) ij jl (b:=a) (by omega)
  have g := q.gate j jl
  cases a <;> rcases next with x|x <;> simp_all [Nat.add_comm]

theorem injection_eq {L h i t u : Nat} {q : Program L h} (m : Minimal (i:=i) q)
    (cut : KS.PhysicalInlet.Cut q i t u) (j : Nat) (which : j=t ∨ j=u) :
    q.a (j+1)=q.a j+q.a i :=
  injection_eq_of_route (Route.of_last m) cut j which

/-- The value immediately before the first injection is 2^(t-i) times
the largest parent of the missing-predecessor gate. -/
theorem first_value_of_route {L h i t u : Nat} {q : Program L h} (m : Route q i u)
    (cut : KS.PhysicalInlet.Cut q i t u) {P : Nat} (initial : q.a (i+1)=2*P) :
    q.a t=2^(t-i)*P := by
  obtain ⟨_,_,steps⟩ := minimal_gates_of_route m cut
  have it := cut.tLate; have tu := cut.ordered; have ul := cut.finalUse
  have all (v : Nat) : i<v → v≤t → q.a v=2^(v-i)*P := by
    induction v with
    | zero => omega
    | succ v ih =>
      intro iv vt
      by_cases atI : v=i
      · subst v; simpa using initial
      have past := ih (by omega) (by omega)
      have f := steps v (by omega) (by omega) (by omega) false
      have g := steps v (by omega) (by omega) (by omega) true
      rw [q.gate v (by omega),show (q.p v false).val=v by omega,show (q.p v true).val=v by omega,
        past,show v+1-i=(v-i)+1 by omega,pow_succ]; ring
  exact all t it le_rfl

theorem first_value {L h i t u : Nat} {q : Program L h} (m : Minimal (i:=i) q)
    (cut : KS.PhysicalInlet.Cut q i t u) {P : Nat} (initial : q.a (i+1)=2*P) :
    q.a t=2^(t-i)*P :=
  first_value_of_route (Route.of_last m) cut initial

end KS.PhysicalRight
