import ZeroPacking
import FactorMap

namespace KS.FactorCover

open KS.ZeroPacking

variable {V : Type} [DecidableEq V]

/-- The undirected edges supplied by a successor map. -/
def adjacent (f : V → V) (x y : V) : Prop := f x = y ∨ f y = x

def TwoToOne (f : V → V) : Prop :=
  ∀ x u v, f u = f x → f v = f x → x = u ∨ x = v ∨ u = v

def vertices (bs : List (Block V)) : List V := bs.flatMap Block.vertices

def supported (f : V → V) (bs : List (Block V)) : Prop :=
  ∀ b ∈ bs, b.supported (adjacent f)

private def points (f : V → V) : Block V → Nat
  | .edge _ _ => 4
  | .path a b c => if f a = b ∧ f c = b then 7 else 6

/-- Twice the covered cardinality plus the number of inward-facing forks. -/
private def score (f : V → V) : List (Block V) → Nat
  | [] => 0
  | b::bs => points f b + score f bs

private theorem score_perm (f : V → V) {bs cs : List (Block V)} (h : bs.Perm cs) :
    score f bs = score f cs := by
  induction h with
  | nil => rfl
  | cons _ _ h => simp only [score,h]
  | swap => simp only [score]; omega
  | trans _ _ a b => exact a.trans b

private theorem score_bound (f : V → V) (bs : List (Block V)) :
    score f bs ≤ 3*(vertices bs).length := by
  induction bs with
  | nil => simp [score,vertices]
  | cons b bs ih =>
    cases b <;> simp only [score,points,vertices,List.flatMap_cons,Block.vertices,
      List.length_append,List.length_cons,List.length_nil] at * <;> (try split) <;> omega

private theorem supported_cons :
    supported f (b :: bs) ↔ b.supported (adjacent f) ∧ supported f bs := by
  simp [supported]

private theorem grow_at (f : V → V) (hin : TwoToOne f) (x : V)
    (b : Block V) (bs : List (Block V))
    (uniq : (vertices (b::bs)).Nodup) (sup : supported f (b::bs))
    (free : x ∉ vertices (b::bs)) (hit : f x ∈ b.vertices) :
    ∃ cs : List (Block V), (vertices cs).Nodup ∧ supported f cs ∧
      score f (b::bs) < score f cs := by
  obtain ⟨hb,hr⟩ := supported_cons.mp sup
  cases b with
  | edge a c =>
    simp [vertices,Block.vertices,List.nodup_cons] at uniq free
    simp [Block.vertices] at hit
    change adjacent f a c at hb
    rcases hit with ha | hc
    · refine ⟨.path x a c :: bs, ?_, ?_, ?_⟩
      · simp [vertices,Block.vertices,List.nodup_cons]; grind
      · exact supported_cons.mpr ⟨⟨Or.inl ha,hb⟩,hr⟩
      · simp only [score,points]; split <;> omega
    · refine ⟨.path a c x :: bs, ?_, ?_, ?_⟩
      · simp [vertices,Block.vertices,List.nodup_cons]; grind
      · exact supported_cons.mpr ⟨⟨hb,Or.inr hc⟩,hr⟩
      · simp only [score,points]; split <;> omega
  | path a c d =>
    simp [vertices,Block.vertices,List.nodup_cons] at uniq free
    simp [Block.vertices] at hit
    change adjacent f a c ∧ adjacent f c d at hb
    rcases hit with ha | hc | hd
    · refine ⟨.edge x a :: .edge c d :: bs, ?_, ?_, ?_⟩
      · simp [vertices,Block.vertices,List.nodup_cons]; grind
      · exact supported_cons.mpr ⟨Or.inl ha,supported_cons.mpr ⟨hb.2,hr⟩⟩
      · simp only [score,points]; split <;> omega
    · by_cases ac : f a = c
      · have dc : f d ≠ c := by
          intro h
          have := hin x a d (ac.trans hc.symm) (h.trans hc.symm)
          grind
        refine ⟨.path a c x :: bs, ?_, ?_, ?_⟩
        · simp [vertices,Block.vertices,List.nodup_cons]; grind
        · exact supported_cons.mpr ⟨⟨hb.1, Or.inr hc⟩,hr⟩
        · simp [score,points,ac,dc,hc]
      · have dc : f d = c := by
          rcases hb with ⟨h₁,h₂⟩
          unfold adjacent at h₁ h₂
          grind
        refine ⟨.path x c d :: bs, ?_, ?_, ?_⟩
        · simp [vertices,Block.vertices,List.nodup_cons]; grind
        · exact supported_cons.mpr ⟨⟨Or.inl hc,hb.2⟩,hr⟩
        · simp [score,points,ac,dc,hc]
    · refine ⟨.edge a c :: .edge d x :: bs, ?_, ?_, ?_⟩
      · simp [vertices,Block.vertices,List.nodup_cons]; grind
      · exact supported_cons.mpr ⟨hb.1,supported_cons.mpr ⟨Or.inr hd,hr⟩⟩
      · simp only [score,points]; split <;> omega

private theorem bounded_max (P : Nat → Prop) (bound n : Nat) (hn : P n)
    (upper : ∀ j, P j → j ≤ bound) : ∃ m, P m ∧ ∀ j, P j → j ≤ m := by
  classical
  by_cases h : ∃ j, P j ∧ n < j
  · obtain ⟨j,hj,gt⟩ := h
    exact bounded_max P bound j hj upper
  · exact ⟨n,hn,fun j hj => Nat.le_of_not_gt (fun bigger => h ⟨j,hj,bigger⟩)⟩
termination_by bound-n
decreasing_by have := upper j hj; omega

/-- Every fixed-point-free map on a finite type with indegree at most two
has a disjoint spanning family of edges and three-vertex paths. -/
theorem factor_exists (vs : List V) (all : ∀ v, v ∈ vs)
    (f : V → V) (different : ∀ v, f v ≠ v) (hin : TwoToOne f) :
    ∃ bs : List (Block V), (vertices bs).Nodup ∧ supported f bs ∧
      ∀ v, v ∈ vertices bs := by
  classical
  let P := fun n => ∃ bs : List (Block V),
    (vertices bs).Nodup ∧ supported f bs ∧ score f bs = n
  have zero : P 0 := ⟨[],by simp [vertices],by simp [supported],rfl⟩
  have upper (n : Nat) (hn : P n) : n ≤ 3*vs.length := by
    obtain ⟨bs,hb,_,rfl⟩ := hn
    have h := hb.length_le_of_subset (fun x _ => all x)
    exact Nat.le_trans (score_bound f bs) (Nat.mul_le_mul_left 3 h)
  obtain ⟨max,⟨bs,uniq,sup,rfl⟩,best⟩ := bounded_max P _ 0 zero upper
  refine ⟨bs,uniq,sup,fun x => ?_⟩
  apply Classical.byContradiction
  intro free
  by_cases has : f x ∈ vertices bs
  · obtain ⟨b,hb,hit⟩ := List.mem_flatMap.mp has
    obtain ⟨front,back,eq⟩ := List.append_of_mem hb
    let rest := front++back
    have perm : bs.Perm (b::rest) := by rw [eq]; exact List.perm_middle
    have pv := List.Perm.flatMap_right Block.vertices perm
    have s : supported f (b::rest) := fun d hd => sup _ (perm.mem_iff.mpr hd)
    obtain ⟨cs,cu,cv,cg⟩ := grow_at f hin x b rest (pv.nodup uniq) s
      (fun hx => free (pv.mem_iff.mpr hx)) hit
    have hmax := best _ ⟨cs,cu,cv,rfl⟩
    rw [←score_perm f perm] at cg
    omega
  · let cs : List (Block V) := .edge x (f x) :: bs
    have cu : (vertices cs).Nodup := by
      have ne := Ne.symm (different x)
      simpa [cs,vertices,Block.vertices,List.nodup_cons] using
        (show (x ≠ f x ∧ x ∉ vertices bs) ∧ f x ∉ vertices bs ∧ (vertices bs).Nodup from
          ⟨⟨ne, free⟩, has, uniq⟩)
    have cv : supported f cs := supported_cons.mpr ⟨Or.inl rfl,sup⟩
    have hmax := best _ ⟨cs,cu,cv,rfl⟩
    simp [cs,score,points] at hmax
    omega

end KS.FactorCover

namespace KS.FactorCover

open KS.ZeroPacking
variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem length_vertices (bs : List (Block V)) :
    (vertices bs).length = 2 * edges bs + 3 * paths bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp only [vertices,List.flatMap_cons,List.length_append,Block.vertices,
      List.length_cons,List.length_nil,edges,paths] at * <;> omega

/-- Amahashi–Kano's sufficiency direction for an edge/P₃ factor, proved by
Hall's two-slot matching followed by the disjoint local replacements above. -/
theorem isolated_factor (neighbors : V → Finset V)
    (symmetric : ∀ x y, y ∈ neighbors x → x ∈ neighbors y)
    (loopless : ∀ x, x ∉ neighbors x)
    (criterion : ∀ B, (KS.FactorMap.isolated neighbors B).card ≤ 2*B.card) :
    ∃ bs : List (Block V), (vertices bs).Nodup ∧
      Fintype.card V = 2*edges bs+3*paths bs ∧
      (∀ x, ∃ b ∈ bs, x ∈ b.vertices) ∧
      ∀ b ∈ bs, b.supported (fun x y => y ∈ neighbors x) := by
  classical
  obtain ⟨f,near,cap⟩ := KS.FactorMap.bounded_neighbor_map neighbors symmetric criterion
  have different (v : V) : f v ≠ v := by
    intro eq
    have h := near v
    rw [eq] at h
    exact loopless v h
  have hin : TwoToOne f := by
    intro x u v hu hv
    by_contra bad
    push Not at bad
    have sub : ({x,u,v} : Finset V) ⊆ Finset.univ.filter (fun t => f t = f x) := by
      intro w hw
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> simp_all
    have hcard := (Finset.card_le_card sub).trans (cap (f x))
    simp [bad.1, bad.2.1,bad.2.2] at hcard
  obtain ⟨bs,uniq,sup,covers⟩ := factor_exists (Finset.univ : Finset V).toList
    (by simp) f different hin
  have size₁ := uniq.length_le_of_subset
    (show vertices bs ⊆ (Finset.univ : Finset V).toList from fun x _ => by simp)
  have size₂ := (Finset.univ : Finset V).nodup_toList.length_le_of_subset
    (show (Finset.univ : Finset V).toList ⊆ vertices bs from fun x _ => covers x)
  have size : (vertices bs).length = Fintype.card V := by
    simpa using Nat.le_antisymm size₁ size₂
  refine ⟨bs,uniq,size.symm.trans (length_vertices bs),
    fun x => List.mem_flatMap.mp (covers x), ?_⟩
  have edge (x y : V) : adjacent f x y → y ∈ neighbors x := by
    rintro (eq | eq)
    · exact eq ▸ near x
    · exact symmetric _ _ (eq ▸ near y)
  intro b hb
  have hs := sup b hb
  cases b with
  | edge a c => exact edge a c hs
  | path a c d => exact ⟨edge _ _ hs.1,edge _ _ hs.2⟩

/-- The isolated-vertex inequality alone gives the H(r) bound on any
duplicate-free list of actual independent sets of the original graph. -/
theorem independent_cap_of_isolated (neighbors : V → Finset V)
    (symmetric : ∀ x y, y ∈ neighbors x → x ∈ neighbors y)
    (loopless : ∀ x, x ∉ neighbors x)
    (criterion : ∀ B, (KS.FactorMap.isolated neighbors B).card ≤ 2*B.card)
    (sets : List (V → Bool)) (unique : sets.Nodup)
    (independent : ∀ s ∈ sets, Independent (fun x y => y ∈ neighbors x) s) :
    sets.length ≤ H (Fintype.card V) := by
  obtain ⟨bs,_,size,covers,sup⟩ := isolated_factor neighbors symmetric loopless criterion
  exact residual_count _ bs _ size covers sup sets unique independent

end KS.FactorCover
