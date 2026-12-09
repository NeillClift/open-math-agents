import Escape
import Simplicial
import Mathlib.Data.Finset.Dedup

/-! Construct the optimizing zero-graph decomposition of a finite ordinary
graph directly from its vertex list, conflict relation and raw weights. -/
namespace KS.OrdinarySplit
open KS.PrefixMass KS.GraphRank KS.DeletionLinks KS.FactorMap KS.ZeroCore
noncomputable section
open Classical

structure Parts (r : Rules V) (w : V → Nat) (vs u rs az : List V) : Prop where
  cover : ((u++rs)++az).Perm vs
  positive : ∀ x ∈ vs, w x ≠ 0 → x ∈ u
  residual_zero : ∀ x ∈ rs, w x=0
  anchor_zero : ∀ a ∈ az, w a=0
  independent : ∀ a ∈ az, ∀ b ∈ az, ¬r.conflict a b
  separate : ∀ x ∈ rs, ∀ a ∈ az, ¬r.conflict x a
  ne_one : rs.length ≠ 1
  packing : residualCount (KS.Simplicial.ordinary r w) rs ≤ KS.ZeroPacking.H rs.length
  three : ∀ x ∈ u, w x=0 → 3 ≤ number (r.conflict x) az

theorem exists_parts [Fintype V] [DecidableEq V] (r : Rules V) (w : V → Nat)
    (vs : List V) (distinct : vs.Nodup) : ∃ u rs az, Parts r w vs u rs az := by
  let zero := vs.toFinset.filter (fun x => w x=0)
  let N := fun x => zero.filter (fun y => x ∈ zero ∧ r.conflict x y)
  have inN {x y} : y ∈ N x ↔ y∈zero ∧ x∈zero ∧ r.conflict x y := Finset.mem_filter
  have symm (x y) (h : y∈N x) : x∈N y := by
    obtain ⟨a,b,c⟩ := inN.mp h
    exact inN.mpr ⟨b,a,r.symmetric _ _ c⟩
  obtain ⟨S,opt⟩ := exists_optimal N
  let R := residual N S
  let iso := isolated N S
  let Z := iso ∩ zero
  let U := vs.toFinset \ (R ∪ Z)
  let u := U.toList
  let rs := R.toList
  let az := Z.toList
  have inIso (x) : x ∈ iso ↔ x ∉ S ∧ N x ⊆ S := by simp [iso,isolated]
  have inR (x) : x ∈ R ↔ x ∉ S ∧ x ∉ iso := by simp [R,residual,iso]
  have rZero {x} (hx : x ∈ R) : x ∈ zero := by
    obtain ⟨hs,hi⟩ := (inR x).mp hx
    by_contra bad
    exact hi ((inIso x).mpr ⟨hs,fun y hy => (bad (inN.mp hy).2.1).elim⟩)
  have rz {x} (hx : x ∈ R) : x ∈ vs.toFinset := (Finset.mem_filter.mp (rZero hx)).1
  have azero {x} (hx : x∈Z) : x∈zero := (Finset.mem_inter.mp hx).2
  have azin {x} (hx : x∈Z) : x∈vs.toFinset := (Finset.mem_filter.mp (azero hx)).1
  have ar {x} (hx : x∈R) (hz : x∈Z) : False := ((inR x).mp hx).2 (Finset.mem_inter.mp hz).1
  have um (x) : x∈u ↔ x∈vs.toFinset ∧ x∉R ∧ x∉Z := by simp [u,U]
  have rm (x) : x∈rs ↔ x∈R := Finset.mem_toList
  have am (x) : x∈az ↔ x∈Z := Finset.mem_toList
  have nd : ((u++rs)++az).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.nodup_append.mpr ⟨U.nodup_toList,R.nodup_toList,?_⟩,Z.nodup_toList,?_⟩
    · rintro x hx _ hr rfl; exact ((um x).mp hx).2.1 ((rm x).mp hr)
    · rintro x hx _ ha rfl
      rcases List.mem_append.mp hx with hu|hr
      · exact ((um x).mp hu).2.2 ((am x).mp ha)
      · exact ar ((rm x).mp hr) ((am x).mp ha)
  have cover : ((u++rs)++az).Perm vs := by
    apply (List.perm_ext_iff_of_nodup nd distinct).mpr
    intro x
    rw [←List.mem_toFinset (l:=vs)]
    simp only [List.mem_append,um,rm,am]
    have rr := @rz x; have aa := @azin x
    tauto
  let g : Graph V V := ⟨r,w,az,r.conflict⟩
  have bounds := KS.Escape.optimized_inputs g N symm (fun x h => r.irreflexive x (inN.mp h).2.2)
    opt u rs R.nodup_toList (Finset.toList_toFinset R)
    (fun _ _ _ _ h => (inN.mp h).2.2)
    (by intro x hx h; have hzero : x∈zero := Finset.mem_filter.mpr ⟨((um x).mp hx).1,h⟩
        by_contra out
        have notIso : x∉iso := fun i => ((um x).mp hx).2.2 (Finset.mem_inter.mpr ⟨i,hzero⟩)
        exact ((um x).mp hx).2.1 ((inR x).mpr ⟨out,notIso⟩))
    (by intro x _
        refine ⟨⟨Subtype.val,Subtype.val_injective⟩,?_⟩
        intro a
        obtain ⟨i,h⟩ := Finset.mem_inter.mp a.property
        exact ⟨(am _).mpr (Finset.mem_inter.mpr ⟨i,(inN.mp h).1⟩),(inN.mp h).2.2⟩)
  have sep {x a} (hx : x ∈ zero) (out : x ∉ S) (ha : a∈Z) : ¬r.conflict x a := by
    intro h
    have inside := ((inIso a).mp (Finset.mem_inter.mp ha).1).2
    exact out (inside (inN.mpr ⟨hx,azero ha,r.symmetric _ _ h⟩))
  refine ⟨u,rs,az,cover,?_,?_,?_,?_,?_,bounds.1,bounds.2.1,bounds.2.2⟩
  · intro x hx nonzero
    exact (um x).mpr ⟨List.mem_toFinset.mpr hx,
      fun hr => nonzero (Finset.mem_filter.mp (rZero hr)).2,
      fun ha => nonzero (Finset.mem_filter.mp (azero ha)).2⟩
  · exact fun x hx => (Finset.mem_filter.mp (rZero ((rm x).mp hx))).2
  · exact fun a ha => (Finset.mem_filter.mp (azero ((am a).mp ha))).2
  · intro a ha b hb
    have azA := (am a).mp ha
    exact sep (azero azA) ((inIso a).mp (Finset.mem_inter.mp azA).1).1 ((am b).mp hb)
  · intro x hx a ha
    exact sep (rZero ((rm x).mp hx)) ((inR x).mp ((rm x).mp hx)).1 ((am a).mp ha)

end
end KS.OrdinarySplit
