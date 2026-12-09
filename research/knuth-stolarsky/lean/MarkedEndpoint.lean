import MarkedInterval

/-! The finite list of active labels can live in an infinite label type.
Rescaling its graph numerator to a physical integer preserves population. -/
namespace KS.MarkedEndpoint
open KS.PrefixMass KS.Simplicial KS.DeletionLinks KS.MarkedClass KS.PortGeometry KS.Propagation
noncomputable section
open Classical

private def pull (r : Rules V) (f : U → V) : Rules U :=
  ⟨fun x y => r.conflict (f x) (f y),fun x y => r.symmetric (f x) (f y),
   fun x => r.irreflexive (f x),fun x y => r.requires (f x) (f y)⟩

private theorem choices_map (f : U → V) (s : List U) :
    choices (s.map f) = (choices s).map (List.map f) := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [choices,ih,List.map_map,Function.comp_def]

private theorem mapped_cost (r : Rules V) (w : V → Nat) (f : U → V) (s : List U) :
    cost (ordinary r w) (s.map f) = cost (ordinary (pull r f) (w ∘ f)) s := by
  simp [cost,ordinary,number,List.map_map]

private theorem mapped_mass (r : Rules V) (w : V → Nat) (f : U → V)
    (inj : Function.Injective f) (s : List U) (B : Nat) :
    mass (ordinary r w) B (s.map f) = mass (ordinary (pull r f) (w ∘ f)) B s := by
  unfold mass
  rw [choices_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  have v : relaxed (ordinary r w) (s.map f) (t.map f) ↔
      relaxed (ordinary (pull r f) (w ∘ f)) s t := by
    simp [relaxed,ordinary,pull,inj.eq_iff]
  simp only [Function.comp_apply,term,v,mapped_cost]

theorem list_bound (p : V → P × Interval) (r : Rules V) (w : V → Nat) (vs : List V)
    (nd : vs.Nodup) (geo : Geometry r w vs)
    (rep : ∀ x∈vs, ∀ y∈vs, x≠y → (r.conflict x y ↔ locatedMeet (p x) (p y)))
    (C : Nat) (lower : 2^(C+cost (ordinary r w) vs) ≤ tightMass (ordinary r w) vs)
    (upper : tightMass (ordinary r w) vs < 2^((C+1)+cost (ordinary r w) vs)) :
    population (tightMass (ordinary r w) vs)*2^C ≤ 2^vs.length := by
  let U := {x // x ∈ vs}
  let f : U → V := Subtype.val
  let r' := pull r f
  let g' := ordinary r' (w ∘ f)
  have eqv : vs.attach.map f=vs := List.attach_map_subtype_val vs
  have inj : Function.Injective f := Subtype.val_injective
  have gc : Geometry r' (w ∘ f) vs.attach := by
    refine ⟨⟨fun x => geo.roots.isRoot (f x),?_,?_,?_⟩,?_,?_⟩
    · intro x _ hr
      have z := geo.roots.rootAt (f x) x.property hr
      exact ⟨fun y _ => z.clear _ y.property,fun y _ => z.optional _ y.property,
        fun c _ req y _ => z.childrenAreLeaves _ c.property req _ y.property⟩
    · exact fun i _ j _ => geo.roots.parent _ i.property _ j.property
    · exact fun i _ a _ b _ h k => inj (geo.unique i.property a.property b.property h k)
    · exact fun i _ a _ => geo.weights _ i.property _ a.property
    · intro x _ a _ req
      obtain ⟨m, hm⟩ := geo.port _ x.property _ a.property req
      by_cases mem : m∈vs
      · exact ⟨⟨m,mem⟩,fun y _ h => inj (hm _ y.property h)⟩
      · exact ⟨x,fun y _ h => False.elim (mem ((hm _ y.property h) ▸ y.property))⟩
  have ct : cost (ordinary r w) vs=cost g' vs.attach :=
    (congrArg (cost (ordinary r w)) eqv.symm).trans (mapped_cost r w f vs.attach)
  have mt : tightMass (ordinary r w) vs=tightMass g' vs.attach := by
    unfold tightMass
    rw [ct]
    exact (congrArg (mass (ordinary r w) _) eqv.symm).trans (mapped_mass r w f inj vs.attach _)
  have res := KS.MarkedInterval.population_bound (p ∘ f) r' (w ∘ f) vs.attach
    nd.attach gc
    (fun x _ y _ ne => rep _ x.property _ y.property (fun h => ne (inj h))) C
    (ct ▸ mt ▸ lower) (ct ▸ mt ▸ upper)
  change population (tightMass g' vs.attach)*2^C ≤ 2^vs.attach.length at res
  rw [←mt,List.length_attach] at res
  exact res

/-- Common-scale equality plus a length budget transfers the marked inequality
to the physical endpoint regardless of the number of graph labels. -/
theorem population_bound (p : V → P × Interval) (r : Rules V)
    (w : V → Nat) (vs : List V) (nd : vs.Nodup) (geo : Geometry r w vs)
    (rep : ∀ x∈vs, ∀ y∈vs, x≠y → (r.conflict x y ↔ locatedMeet (p x) (p y)))
    (N D L : Nat) (physical : tightMass (ordinary r w) vs*2^D=N*2^(cost (ordinary r w) vs))
    (budget : vs.length+D≤L) : population N ≤ 2^(L-N.log2) := by
  let W := cost (ordinary r w) vs
  let num := tightMass (ordinary r w) vs
  change num*2^D=N*2^W at physical
  have emp : 2^W ≤ num := empty_unit r w vs W
  have av : 2^D ≤ N := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos W)
    rw [←physical,Nat.mul_comm (2^D)]
    exact Nat.mul_le_mul_right _ emp
  have pos : N≠0 := by have := Nat.two_pow_pos D; omega
  let C := N.log2-D
  have logBound : D ≤ N.log2 := (Nat.le_log2 pos).mpr av
  have cd : C+D=N.log2 := by dsimp [C]; omega
  have pop : population num=population N := by
    have pr := congrArg population physical
    simpa only [Nat.mul_comm num,Nat.mul_comm N,population_scale] using pr
  have lo : 2^(C+W) ≤ num := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos D)
    rw [physical,←Nat.pow_add,show C+W+D=N.log2+W by omega,Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le pos)
  have hi : num < 2^((C+1)+W) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=2^D)
    rw [physical,←Nat.pow_add,show C+1+W+D=N.log2+1+W by omega,Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right ((Nat.log2_lt pos).mp (Nat.lt_succ_self _)) (Nat.two_pow_pos _)
  have cert := list_bound p r w vs nd geo rep C lo hi
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos C)
  rw [←pop,←Nat.pow_add]
  exact Nat.le_trans cert (Nat.pow_le_pow_right (by decide) (by omega))

end
end KS.MarkedEndpoint
