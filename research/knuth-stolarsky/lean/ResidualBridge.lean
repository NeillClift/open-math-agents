import ZeroCore
import FactorCover
import GraphRank

/-! Link the residual count of the actual weighted graph to the packing
bound for a smallest maximizing deletion of the original zero graph. -/
namespace KS.ResidualBridge
open KS.PrefixMass KS.ZeroCore KS.FactorMap KS.ZeroPacking

variable {V A : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem recover_choice {av s : List V} (distinct : av.Nodup) (hs : s ∈ choices av) :
    av.filter (fun x => decide (x ∈ s)) = s := by
  induction av generalizing s with
  | nil => simp [choices] at hs; simp [hs]
  | cons v vs ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp distinct
    simp only [choices,List.mem_append,List.mem_map] at hs
    rcases hs with old | ⟨tail,h,rfl⟩
    · have n : v ∉ s := fun hv => fresh ((sublist_of_choice old).mem hv)
      simp [n,ih unique old]
    · simp only [List.filter_cons, List.mem_cons, true_or, decide_true, ↓reduceIte,
        List.cons.injEq,true_and]
      have same : vs.filter (fun x => decide (x ∈ v::tail)) = vs.filter (fun x => decide (x ∈ tail)) := by
        apply List.filter_congr
        intro x hx
        have ne : x ≠ v := fun eq => fresh (eq ▸ hx)
        simp [ne]
      simpa only [List.mem_cons] using same.trans (ih unique h)

omit [Fintype V] [DecidableEq V] in
private theorem choices_nodup {av : List V} (distinct : av.Nodup) : (choices av).Nodup := by
  induction av with
  | nil => simp [choices]
  | cons v vs ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp distinct
    rw [choices,List.nodup_append]
    refine ⟨ih unique, List.Nodup.map (fun {_ _} eq => (List.cons.inj eq).2) (ih unique), ?_⟩
    intro s hs t ht eq
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
    subst s
    exact fresh ((sublist_of_choice hs).mem (by simp))

/-- The only interface to the ambient weighted graph is that residual conflicts
are exactly edges of the input zero graph. Residuals may be listed in any order. -/
theorem actual_residual_bound (g : Graph V A) (N : V → Finset V)
    (symm : ∀ x y, y ∈ N x → x ∈ N y) (loopless : ∀ x, x ∉ N x)
    {S : Finset V} (opt : Optimal N S) (rs : List V) (distinct : rs.Nodup)
    (listed : rs.toFinset = residual N S)
    (edges : ∀ x ∈ rs, ∀ y ∈ rs, y ∈ N x → g.rules.conflict x y) :
    KS.GraphRank.residualCount g rs ≤ H rs.length := by
  classical
  let R := residual N S
  let M := induced N R
  let ok := fun s : List V => ∀ i ∈ s, ∀ j ∈ s, ¬g.rules.conflict i j
  let keep := (choices rs).filter (fun s => decide (ok s))
  let label := fun (s : List V) (u : R) => decide (u.val ∈ s)
  have ofkeep {s : List V} (h : s ∈ keep) : s ∈ choices rs := (List.mem_filter.mp h).1
  have range {x : V} (hx : x ∈ rs) : x ∈ R := by
    change x ∈ residual N S
    rw [←listed]; simpa using hx
  have inj : Set.InjOn label (↑keep.toFinset : Set (List V)) := by
    intro s hs t ht eq
    have hs' : s ∈ keep := by simpa using hs
    have ht' : t ∈ keep := by simpa using ht
    rw [←recover_choice distinct (ofkeep hs'),←recover_choice distinct (ofkeep ht')]
    apply List.filter_congr
    intro x hx
    exact congrFun eq ⟨x,range hx⟩
  have uniq : (keep.map label).Nodup :=
    List.Nodup.map_on (by
      intro s hs t ht eq; exact inj (by simpa using hs) (by simpa using ht) eq) ((choices_nodup distinct).filter _)
  have result := KS.FactorCover.independent_cap_of_isolated M
    (fun x y h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,symm _ _ (Finset.mem_filter.mp h).2⟩)
    (fun x h => loopless _ (Finset.mem_filter.mp h).2) (residual_criterion N symm opt)
    (keep.map label) uniq (by
      intro f hf x y near used
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hf
      have good : ok s := of_decide_eq_true (List.mem_filter.mp hs).2
      have sub := sublist_of_choice (ofkeep hs)
      have xs : x.val ∈ s := of_decide_eq_true used
      apply decide_eq_false
      intro ys
      exact good _ xs _ ys (edges _ (sub.mem xs) _ (sub.mem ys) (Finset.mem_filter.mp near).2))
  have count : KS.GraphRank.residualCount g rs = keep.length := by
    exact KS.GraphRank.residualCount_filter g rs (fun s => decide (ok s)) (fun s => by simp [ok])
  have size : Fintype.card R = rs.length := by
    rw [Fintype.card_coe,show R = rs.toFinset from listed.symm,List.toFinset_card_of_nodup distinct]
  rw [count]
  simpa [size] using result

/-- A zero-cost unconstrained residual prefix below the binade satisfies the
exact initial mass cap used in both executable scalar tests. -/
theorem initial_cap (g : Graph V A) (N : V → Finset V)
    (symm : ∀ x y, y ∈ N x → x ∈ N y) (loopless : ∀ x, x ∉ N x)
    {S : Finset V} (opt : Optimal N S) (rs : List V) (distinct : rs.Nodup)
    (listed : rs.toFinset = residual N S)
    (edges : ∀ x ∈ rs, ∀ y ∈ rs, y ∈ N x → g.rules.conflict x y)
    (C : Nat) (zero : cost g rs = 0)
    (free : ∀ x ∈ rs, ∀ y ∈ rs, ¬g.rules.requires x y)
    (proper : tightMass g rs < 2^C) :
    KS.GraphRank.residualCount g rs ≤ KS.Scalar.massFloor rs.length C := by
  apply Nat.le_min.mpr
  refine ⟨actual_residual_bound g N symm loopless opt rs distinct listed edges,?_⟩
  rw [KS.GraphRank.residualCount_mass g rs zero free]
  simp only [KS.Scalar.pow2,Nat.one_shiftLeft]
  omega

end KS.ResidualBridge
