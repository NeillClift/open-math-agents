import AnchorAdmission

/-! Any remaining positive vertices can be ordered afresh at a cut. Sort by
raw weight, then order the final pair by private weight with respect to the
already available set. The seed theorem can therefore be applied to a cut
without assuming that the verifier's light ordering propagates through it. -/

namespace KS.ProperCuts
open KS.PrefixMass KS.GradeCounts KS.AnchorAdmission
noncomputable section
open Classical

private def item (d : V) (xs : List V) (i : Nat) := xs[i]?.getD d
private def atCut (av xs : List V) (i : Nat) := (xs.take i).reverse ++ av

private structure Ordered (g : Graph V A) (av xs : List V) (d : V) : Prop where
  before : ∀ i j, i < j → j < xs.length → i+2 < xs.length →
    g.raw (item d xs i) ≤ g.raw (item d xs j)
  pair : ∀ i, i+2=xs.length →
    own g (item d xs i) (item d xs (i+1)) (atCut av xs i) ≤
    own g (item d xs (i+1)) (item d xs i) (atCut av xs i)

private theorem two_ordered (g : Graph V A) (av : List V) (d x y : V)
    (h : own g x y av ≤ own g y x av) : Ordered g av [x,y] d := by
  constructor
  · simp; omega
  · intro i hi
    have : i = 0 := by simpa using hi
    subst i; simpa [item,atCut] using h

private theorem atCut_cons (av : List V) (x : V) (xs : List V) (i : Nat) :
    atCut av (x::xs) (i+1) = atCut (x::av) xs i := by
  simp [atCut,List.append_assoc]

private theorem reorder_sorted (g : Graph V A) (d : V) (av xs : List V)
    (sorted : xs.Pairwise (fun x y => g.raw x ≤ g.raw y)) :
    ∃ ord : List V, ord.Perm xs ∧ Ordered g av ord d := by
  match xs with
  | [] => exact ⟨[],.nil,⟨by simp,by simp⟩⟩
  | [x] => exact ⟨[x],.refl _,⟨by simp,by simp⟩⟩
  | [x,y] =>
    by_cases h : own g x y av ≤ own g y x av
    · exact ⟨[x,y],.refl _,two_ordered g av d x y h⟩
    · exact ⟨[y,x],.swap _ _ _,two_ordered g av d y x (by omega)⟩
  | x::y::z::tail =>
    obtain ⟨ord,p,good⟩ := reorder_sorted g d (x::av) (y::z::tail) (List.pairwise_cons.mp sorted).2
    have len : ord.length = tail.length+2 := by simpa using p.length_eq
    refine ⟨x::ord,p.cons x,?_⟩
    constructor
    · intro i j ij bound early
      cases j with
      | zero => omega
      | succ j =>
        have jb : j < ord.length := by simpa using bound
        cases i with
        | zero =>
          have mem : ord[j] ∈ y::z::tail := p.mem_iff.mp (List.getElem_mem jb)
          simpa [item,List.getElem?_eq_getElem jb] using (List.pairwise_cons.mp sorted).1 _ mem
        | succ i =>
          apply good.before i j (by omega) jb
          simp only [List.length_cons] at early; omega
    · intro i eq
      cases i with
      | zero => simp at eq; omega
      | succ i =>
        change own g (item d ord i) (item d ord (i+1)) _ ≤ own g _ _ _
        rw [atCut_cons]; exact good.pair i (by simpa using eq)
termination_by xs.length

private theorem reorder (g : Graph V A) (d : V) (av xs : List V) :
    ∃ ord : List V, ord.Perm xs ∧ Ordered g av ord d := by
  let le := fun (x y : V) => decide (g.raw x ≤ g.raw y)
  have p := List.mergeSort_perm xs le
  have sorted := List.pairwise_mergeSort (le:=le)
    (fun a b c h k => by simpa [le] using Nat.le_trans (by simpa [le] using h) (by simpa [le] using k))
    (fun a b => by simp [le]; omega) xs
  obtain ⟨ord,q,good⟩ := reorder_sorted g d av (xs.mergeSort le) (by simpa [le] using sorted)
  exact ⟨ord,q.trans p,good⟩


private theorem split_perm (xs : List V) (i : Nat) :
    (xs.drop i ++ (xs.take i).reverse).Perm xs := by
  have h : (xs.drop i ++ (xs.take i).reverse).Perm (xs.take i ++ xs.drop i) :=
    (List.Perm.append_left _ (List.reverse_perm _)).trans List.perm_append_comm
  simpa using h

/-- This cut may have an arbitrarily long tail. The only minimality hypothesis
is that every proper subchoice of the remaining positives stays below the
final binade when adjoined to the available vertices. -/
theorem no_seed (g : Graph V A) (av xs : List V) (C : Nat)
    (nonempty : xs ≠ []) (unique : (xs++av).Nodup)
    (two : ∀ v ∈ xs, number (g.touches v) g.anchors ≤ 2)
    (proper : ∀ missing chosen : List V, (missing++chosen).Perm xs → missing ≠ [] →
      tightMass g (chosen++av) < 2^(C+cost g (chosen++av)))
    (en : 2^(C+cost g (xs++av)) ≤ tightMass g (xs++av))
    (hi : tightMass g (xs++av) < 2^(C+cost g (xs++av))+2^(C+cost g (xs++av)))
    (viol : 2^(xs.length+av.length) < KS.Propagation.population (tightMass g (xs++av)) * 2^C) :
    ¬(6≤C+cost g av ∧ (C+cost g av)*2^C ≤ 2^(av.length+1)) := by
  obtain ⟨x,mem⟩ := List.exists_mem_of_ne_nil xs nonempty
  obtain ⟨ord,perm,good⟩ := reorder g x av xs
  let last := ord.length-1
  have lengths := perm.length_eq
  have lenPos : 0 < xs.length := List.length_pos_iff.mpr nonempty
  have elen : last+1=ord.length := by dsimp [last]; omega
  let a := atCut av ord
  let v := item x ord
  have inside (i : Nat) (bound : i ≤ last) : i < ord.length := by omega
  have step (i : Nat) (_ : 0≤i) (bound : i ≤ last) : a (i+1)=v i::a i := by
    have ib := inside i bound
    change (ord.take (i+1)).reverse++av = (ord[i]?.getD x)::((ord.take i).reverse++av)
    rw [List.take_succ_eq_append_getElem ib,List.getElem?_eq_getElem ib,List.reverse_append]
    rfl
  have sub (i : Nat) : (ord.drop i ++ a i).Perm (xs++av) := by
    simpa only [a,atCut,List.append_assoc] using ((split_perm ord i).trans perm).append_right av
  have fresh_ (i : Nat) (h : 0≤i) (bound : i≤last) : v i ∉ a i := by
    have unique' := (sub (i+1)).symm.nodup unique
    have nd := (List.nodup_append.mp unique').2.1
    rw [step i h bound] at nd
    exact (List.nodup_cons.mp nd).1
  have proper' (i : Nat) (_ : 0≤i) (bound : i ≤ last) :
      tightMass g (a i) < 2^(C+cost g (a i)) := by
    apply proper (ord.drop i) (ord.take i).reverse ((split_perm ord i).trans perm)
    intro he
    have z := congrArg List.length he
    simp only [List.length_drop,List.length_nil] at z; omega
  have finalP : (a (last+1)).Perm (xs++av) := by simpa [elen] using sub (last+1)
  have F := tightMass_perm g finalP
  have K := cost_perm g finalP
  have geom := order_from_two_anchors g a v (t:=0) (last:=last) step
    (fun i _ bound => two _ (perm.mem_iff.mp (by simp [v,item,List.getElem?_eq_getElem (inside i bound)])))
    (fun i j _ ij bound head => good.before i j ij (inside j bound) (by omega))
    (fun i _ eq => by rw [←eq]; exact good.pair i (by omega))
  intro ⟨big,seed⟩
  have done_ := ordered_graph_seed g a v (C:=C) (r:=av.length) (Nat.zero_le last)
    step fresh_ proper' (by rwa [F,K]) (by rwa [F,K]) geom.1 geom.2
    (by simpa [a,atCut] using big) (by simpa [a,atCut,Nat.add_comm] using seed)
  rw [F,elen,lengths] at done_; omega

/-- From minimality over proper positive subfamilies and the two-anchor bound
for *all* positives, obtain both ProperCuts fields for the verifier's actual
light order. A different ordering may certify the seed at every cut. -/
theorem of_minimal (g : Graph V A) (light heavy rs : List V) (C : Nat)
    (unique : ((heavy++light.reverse)++rs).Nodup)
    (two : ∀ v ∈ heavy++light.reverse, number (g.touches v) g.anchors ≤ 2)
    (proper : ∀ missing chosen : List V, (missing++chosen).Perm (heavy++light.reverse) →
      missing ≠ [] → tightMass g (chosen++rs) < 2^(C+cost g (chosen++rs)))
    (en : 2^(C+cost g ((heavy++light.reverse)++rs)) ≤ tightMass g ((heavy++light.reverse)++rs))
    (hi : tightMass g ((heavy++light.reverse)++rs) < 2^(C+cost g ((heavy++light.reverse)++rs))
        + 2^(C+cost g ((heavy++light.reverse)++rs)))
    (viol : 2^(heavy.length+light.length+rs.length) <
      KS.Propagation.population (tightMass g ((heavy++light.reverse)++rs)) * 2^C) :
    AnchorAdmission.ProperCuts g light heavy rs C := by
  have shape (pre todo : List V) (split : light=pre.reverse++todo) :
      (heavy++todo.reverse)++pre = heavy++light.reverse := by
    simp [split,List.append_assoc]
  have rem (todo : List V) (nonempty : heavy≠[] ∨ todo≠[]) : heavy++todo.reverse ≠ [] := by
    simp; intro h; exact nonempty.resolve_left (by simpa using h)
  constructor
  · intro pre todo split nonempty
    exact proper (heavy++todo.reverse) pre ((shape pre todo split) ▸ List.Perm.refl _) (rem todo nonempty)
  · intro pre todo split nonempty seed
    have s := shape pre todo split
    have full : (heavy++todo.reverse)++(pre++rs) = (heavy++light.reverse)++rs := by
      rw [←List.append_assoc,s]
    have handle := no_seed g (pre++rs) (heavy++todo.reverse) C (rem todo nonempty)
      (by rwa [full]) (fun v hv => two _ (by rw [←s]; exact List.mem_append_left _ hv))
      (fun missing chosen p ne => by
        have pp : (missing++(chosen++pre)).Perm (heavy++light.reverse) := by
          rw [←s,←List.append_assoc]; exact p.append_right pre
        simpa only [List.append_assoc] using proper missing (chosen++pre) pp ne)
      (by rwa [full]) (by rwa [full])
      (by simpa [full,split,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using viol)
    exact handle (by simpa [Nat.add_comm] using seed)

end
end KS.ProperCuts
