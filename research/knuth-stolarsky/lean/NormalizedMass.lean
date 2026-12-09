import NormalizedFamilies

/-! Exact dyadic scale of the graph of a normalized physical chain. -/
namespace KS.NormalizedMass
open KS.Blocks KS.NormalizedPorts KS.NormalizedChain KS.NormalizedGraph KS.NormalizedSelection
open KS.NormalizedFamilies KS.PrefixMass
noncomputable section
open Classical

private def tagW (f : Fork) : Part→Nat
  | .root => f.q | .left => f.e | .right => f.d

private theorem tag_sum (f : Fork) (r : RootChoice) : ((tags r).map (tagW f)).sum = forkWeight f r := by
  cases r <;> simp [tags,tagW,forkWeight]
  omega

theorem selection_cost (c : Chain) (b : Bool) (x : Selection) (ok : valid c b x) :
    cost (graph c) (encode c x) = loss c x := by
  have raw (c : Chain) (y : List (Label c)) : cost (graph c) y = (y.map (w c)).sum := rfl
  induction c generalizing b x with
  | init p => cases x <;> first | contradiction | rfl
  | step c f p ih =>
    cases x with
    | init => contradiction
    | step t r s =>
      have prior := ih _ _ ok.1
      rw [raw] at prior ⊢
      let fn : Sum (Label c) (Sum Part Nat) → Nat := w (.step c f p)
      change ((concat (encode c t) (tags r) s).map fn).sum=_
      unfold concat
      rw [List.map_append,List.map_append,List.sum_append,List.sum_append,
        List.map_map,List.map_map,List.map_map]
      have et : (fn ∘ fun (u : Part) => Sum.inr (Sum.inl u))=tagW f := by
        funext u; cases u <;> rfl
      rw [et]
      change ((encode c t).map (w c)).sum + ((tags r).map (tagW f)).sum + (s.map (weight p)).sum = _
      rw [prior,tag_sum]; rfl

private theorem filter_sum (xs : List X) (p : X → Prop) (f : X → Nat) :
    (xs.map (fun x => if p x then f x else 0)).sum =
    ((xs.filter (fun x => decide (p x))).map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : p x <;> simp [h,ih]

private theorem sum_same {xs ys : List Nat} (h : xs.Perm ys) : xs.sum=ys.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

theorem graph_mass (c : Chain) (B : Nat) :
    mass (graph c) B (verts c) = ((programs c false).map (fun s => 2^(B-loss c s))).sum := by
  let g := graph c
  have iff (s : List (Label c)) : relaxed g (verts c) s ↔ Good c false s := by
    simp [Good,EndOK,g]
  have tm (s : List (Label c)) : term g B (verts c) s =
      (if Good c false s then 2^(B-cost g s) else 0) := by simp only [term,iff,KS.Propagation.units]
  change ((KS.PrefixMass.choices (verts c)).map (term g B (verts c))).sum=_
  rw [funext tm,filter_sum]
  calc
    _ = (((programs c false).map (encode c)).map (fun s => 2^(B-cost g s))).sum :=
      sum_same ((selection_perm c false).map _)
    _ = _ := by
      rw [List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro s hs
      simp [g,selection_cost c false s ((mem_programs _ _ _).mp hs)]

private theorem scaled_sum (xs : List X) (f : X → Nat) (k : Nat) :
    (xs.map (fun x => f x*k)).sum=(xs.map f).sum*k := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Nat.add_mul,ih]

/-- Cross multiplication permits an arbitrary ordering of the physical
doubling count and the sum of all interval and fork weights. -/
theorem common_scale (c : Chain) :
    tightMass (graph c) (verts c) * 2^(doublingCount c) =
      endpoint c false * 2^(cost (graph c) (verts c)) := by
  let D := doublingCount c
  let W := cost (graph c) (verts c)
  change mass (graph c) W (verts c)*2^D = endpoint c false*2^W
  rw [←mass_scale (graph c) (verts c) D (Nat.le_refl W),graph_mass,endpoint_expansion,←scaled_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s mem
  have fits := loss_fits c false s ((mem_programs _ _ _).mp mem)
  change 2^(W+D-loss c s) = 2^(doublingCount c-loss c s)*2^W
  rw [←Nat.pow_add]; congr 1; dsimp only [D]; omega

end
end KS.NormalizedMass
