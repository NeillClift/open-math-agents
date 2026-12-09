import OrdinaryInterval

/-! Exact restriction of a weighted selection sum after fixing a root.
All masses are evaluated on the same binary grid. -/
namespace KS.MarkedMinimal
open KS.DeletionLinks KS.PrefixMass KS.Simplicial KS.OrdinaryMinimal KS.Propagation
noncomputable section
open Classical

/-- Erase every child requiring this root. Other root constraints are retained. -/
def withoutChildren (r : Rules V) (v : V) (xs : List V) : List V :=
  xs.filter (fun c => decide (¬r.requires c v))

/-- A root has no conflict or parent. A child of this root is not itself
a prerequisite of any vertex of the graph. -/
structure RootAt (r : Rules V) (v : V) (xs : List V) : Prop where
  clear : ∀ x ∈ xs, ¬r.conflict v x
  optional : ∀ x ∈ xs, ¬r.requires v x
  childrenAreLeaves : ∀ c ∈ xs, r.requires c v → ∀ x ∈ xs, ¬r.requires x c

theorem RootAt.restrict {r : Rules V} {v : V} {xs ys : List V} (h : RootAt r v xs)
    (sub : ∀ x∈ys, x∈xs) : RootAt r v ys :=
  ⟨fun x hx => h.clear x (sub x hx),fun x hx => h.optional x (sub x hx),
    fun c hc p x hx => h.childrenAreLeaves c (sub c hc) p x (sub x hx)⟩

private theorem filtered_choices (p : V → Bool) (xs : List V) :
    choices (xs.filter p) = (choices xs).filter (fun s => s.all p) := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    by_cases h : p v = true <;>
      simp [h,choices,List.filter_map,Function.comp_def,ih]

private theorem sum_filter (p : V → Bool) (xs : List V) (f : V → Nat) :
    ((xs.filter p).map f).sum = (xs.map (fun x => if p x then f x else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h,ih]

private theorem mul_sum (xs : List V) (f : V → Nat) (t : Nat) :
    t * (xs.map f).sum = (xs.map (fun x => t * f x)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Nat.mul_add,ih]

/-- Fix the root absent or selected in the actual graph. Forbidding it
erases all of its children. Selecting it frees them at their original weights.
The identity counts all subsets, even when two children share a neighbor. -/
theorem root_split (r : Rules V) (w : V → Nat) (v : V) (xs : List V) {B : Nat}
    (fresh : v ∉ xs) (root : RootAt r v (v::xs))
    (fit : cost (ordinary r w) (v::xs) ≤ B) :
    2^(w v) * mass (ordinary r w) B (v::xs) =
      2^(w v) * mass (ordinary r w) B (withoutChildren r v xs) +
        mass (ordinary r w) B xs := by
  let g := ordinary r w
  let p := fun x => decide (¬r.requires x v)
  have excluded (s) (hs : s∈choices xs) :
      term g B (v::xs) s =
        (if s.all p then term g B (withoutChildren r v xs) s else 0) := by
    have inc := (sublist_of_choice hs).subset
    have ex : v ∉ s := fun h => fresh (inc h)
    have spec : s.all p = true ↔ ∀ i∈s, ¬r.requires i v := by simp [p,List.all_eq_true]
    by_cases ok : s.all p = true
    · have iff : relaxed g (v::xs) s ↔ relaxed g (withoutChildren r v xs) s := by
        refine ⟨fun z => ⟨z.1,fun i hi j hj => z.2 i hi j
          (List.mem_cons_of_mem _ (List.mem_filter.mp hj).1)⟩,?_⟩
        intro z
        refine ⟨z.1,?_⟩
        intro i hi j hj h
        rcases List.mem_cons.mp hj with rfl|hj
        · exact False.elim (spec.mp ok i hi h)
        · by_cases req : r.requires j v
          · exact False.elim (root.childrenAreLeaves j (by simp [hj]) req i (by simp [inc hi]) h)
          · exact z.2 i hi j (List.mem_filter.mpr ⟨hj,by simpa using req⟩) h
      simp only [term,iff,ok,if_true]
    · have bad : ¬relaxed g (v::xs) s := by
        intro z
        apply ok
        exact spec.mpr (fun i hi h => ex (z.2 i hi v (by simp) h))
      simp [term,bad,ok]
  have keep (s) (hs : s∈choices xs) :
      2^(w v) * term g B (v::xs) (v::s) = term g B xs s := by
    have inc := (sublist_of_choice hs).subset
    have iff : relaxed g (v::xs) (v::s) ↔ relaxed g xs s := by
      constructor
      · intro z
        refine ⟨fun i hi j hj => z.1 i (by simp [hi]) j (by simp [hj]),?_⟩
        intro i hi j hj req
        exact (List.mem_cons.mp (z.2 i (by simp [hi]) j (by simp [hj]) req)).resolve_left
          (fun e => fresh (e ▸ hj))
      · intro z
        constructor
        · intro i hi j hj
          rcases List.mem_cons.mp hi with rfl|inI <;> rcases List.mem_cons.mp hj with rfl|inJ
          · exact r.irreflexive _
          · exact root.clear j (by simp [inc inJ])
          · exact fun h => root.clear i (by simp [inc inI]) (r.symmetric i _ h)
          · exact z.1 i inI j inJ
        · intro i hi j hj req
          rcases List.mem_cons.mp hi with rfl|hi
          · exact False.elim (root.optional j hj req)
          · rcases List.mem_cons.mp hj with rfl|hj
            · simp
            · exact List.mem_cons_of_mem _ (z.2 i hi j hj req)
    have room := Nat.le_trans (cost_mono g ((sublist_of_choice hs).cons_cons v)) fit
    simp only [term,iff]
    split
    · simp only [cost,g,ordinary,number,List.map_cons,List.sum_cons,Nat.add_zero,units] at room ⊢
      rw [← Nat.pow_add]; congr 1; omega
    · simp
  simp only [mass,choices,List.map_append,List.sum_append,Nat.mul_add,List.map_map]
  congr 1
  · apply congrArg (2^(w v)*·)
    rw [withoutChildren,filtered_choices,sum_filter]
    apply congrArg List.sum
    exact List.map_congr_left excluded
  · rw [mul_sum]
    apply congrArg List.sum
    exact List.map_congr_left keep

private theorem at_lower {f B m c : Nat} (good : Holds f B m) (lo : 2^(B+c) ≤ m) :
    population m * 2^c ≤ 2^f := by
  have nz : m≠0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) lo)
  have le := (Nat.le_log2 nz).mpr lo
  let k := m.log2 - B
  have eq : B+k=m.log2 := by dsimp [k]; omega
  have pos := good k (eq ▸ Nat.log2_self_le nz) ((Nat.log2_lt nz).mp (by omega))
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : c≤k))) pos

/-- Entering the binade with a list of prerequisite roots missing bounds the
population after putting them all back, if the induced branches on the remaining
labels satisfy the inductive bound. This induction fixes roots in the actual
selection sum. It permits any number of children, even with shared neighbors. -/
theorem missing_roots (r : Rules V) (w : V → Nat) (rs core : List V) {B c : Nat}
    (nd : (rs++core).Nodup) (roots : ∀ v∈rs, RootAt r v (rs++core))
    (fit : cost (ordinary r w) (rs++core) ≤ B)
    (good : ∀ ys : List V, ys.Sublist core →
      Holds ys.length B (mass (ordinary r w) B ys))
    (lo : 2^(B+c) ≤ mass (ordinary r w) B core) :
    population (mass (ordinary r w) B (rs++core)) * 2^c ≤ 2^(rs.length+core.length) := by
  let g := ordinary r w
  induction rs generalizing core c with
  | nil => simpa using at_lower (good core (List.Sublist.refl core)) lo
  | cons v vs ih =>
    let er := core.filter (fun x => decide (r.requires x v))
    let keep := withoutChildren r v core
    have part : (er++keep).Perm core := by
      simpa only [er,keep,withoutChildren,decide_not] using
        List.filter_append_perm (fun x => decide (r.requires x v)) core
    have sizes := part.length_eq
    rw [List.length_append] at sizes
    have sc : keep.Sublist core := List.filter_sublist
    have sub : (vs++core).Sublist ((v::vs)++core) := List.sublist_cons_self ..
    have cf := Nat.le_trans (cost_mono g (List.sublist_append_right (v::vs) core)) fit
    have ndc := (List.sublist_append_right (v::vs) core).nodup nd
    have proj := projection g er keep (B := B) (part.nodup_iff.mpr ndc)
      (by rw [KS.GradeCounts.cost_perm g part]; exact cf)
    rw [mass_perm g part cf] at proj
    have kLo : 2^(B+(c-er.length)) ≤ mass g B keep := by
      by_cases e : er.length≤c
      · apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos er.length)
        rw [←Nat.pow_add, show er.length+(B+(c-er.length))=B+c by omega]
        exact Nat.le_trans lo proj
      · simpa only [Nat.sub_eq_zero_of_le (by omega : c≤er.length),Nat.add_zero] using
          empty_unit r w keep B
    have rest (u) (hu : u∈vs) := roots u (List.mem_cons_of_mem _ hu)
    have selected := ih core (sub.nodup nd) (fun u hu => (rest u hu).restrict sub.subset)
      (Nat.le_trans (cost_mono g sub) fit) good lo
    have small : (vs++keep).Sublist ((v::vs)++core) := (sc.append_left vs).trans sub
    have excluded := ih keep (small.nodup nd) (fun u hu => (rest u hu).restrict small.subset)
      (Nat.le_trans (cost_mono g small) fit) (fun ys h => good ys (h.trans sc)) kLo
    let gain := min c er.length
    have sum : c-er.length+gain=c := by dsimp [gain]; omega
    have budget : vs.length+keep.length+gain ≤ vs.length+core.length := by dsimp [gain]; omega
    have ex := Nat.mul_le_mul_right (2^gain) excluded
    rw [Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add,sum] at ex
    have ex' := Nat.le_trans ex (Nat.pow_le_pow_right (by decide) budget)
    have f : withoutChildren r v (vs++core) = vs++keep := by
      have keepRoots : vs.filter (fun x => decide (¬r.requires x v)) = vs := by
        apply List.filter_eq_self.mpr
        exact fun x hx => decide_eq_true <| (rest x hx).optional v (by simp)
      simp only [withoutChildren,List.filter_append,keepRoots,keep]
    have eq := root_split r w v (vs++core) (List.nodup_cons.mp nd).1 (roots v (by simp)) fit
    rw [f] at eq
    have pop := population_add_le (2^(w v) * mass g B (vs++keep)) (mass g B (vs++core))
    rw [←eq,population_scale,population_scale] at pop
    have all := Nat.mul_le_mul_right (2^c) pop
    rw [Nat.add_mul] at all
    rw [List.length_cons,show vs.length+1+core.length=(vs.length+core.length)+1 by omega,Nat.pow_succ]
    change population (mass g B (v::(vs++core))) * 2^c ≤ _
    change population (mass g B (vs++keep)) * 2^c ≤ _ at ex'
    change population (mass g B (vs++core)) * 2^c ≤ _ at selected
    apply Nat.le_trans all
    omega

/-- With every prerequisite root missing, the remaining core and each induced
branch have ordinary interval conflicts. Consequently no proper prefix
omitting every root can reach the binade of a violating full graph. -/
theorem all_roots_missing_clip [Fintype V] [DecidableEq V]
    (p : V → P × KS.PortGeometry.Interval) (r : Rules V) (w : V → Nat)
    (rs core : List V) {B c : Nat}
    (nd : (rs++core).Nodup) (roots : ∀ v∈rs, RootAt r v (rs++core))
    (fit : cost (ordinary r w) (rs++core) ≤ B) (free : NoReq r core)
    (rep : ∀ x∈core, ∀ y∈core, x≠y →
      (r.conflict x y ↔ KS.PortGeometry.locatedMeet (p x) (p y)))
    (bad : 2^(rs.length+core.length) < population (mass (ordinary r w) B (rs++core))*2^c) :
    mass (ordinary r w) B core < 2^(B+c) := by
  apply Nat.lt_of_not_ge
  intro lo
  apply Nat.not_lt_of_ge (missing_roots r w rs core nd roots fit (fun ys sub => ?_) lo) bad
  refine grid_good _ _ (Nat.le_trans (cost_mono _ (sub.trans (List.sublist_append_right rs core))) fit) ?_
  intro i h₀ h₁
  apply KS.OrdinaryInterval.population_bound p r w ys
    ((sub.trans (List.sublist_append_right rs core)).nodup nd) (free.restrict sub.subset)
    (fun x hx y hy => rep x (sub.mem hx) y (sub.mem hy)) i
  · simpa only [Nat.add_comm i] using h₀
  · simpa only [Nat.add_comm (i+1)] using h₁

/-- Labels still available after fixing an entire compatible block selected. -/
def outside (r : Rules V) (f xs : List V) := xs.filter (fun j =>
  decide (∀ i∈f, ¬r.conflict i j))

private theorem selected_block (r : Rules V) (w : V → Nat) (f xs : List V) {B : Nat}
    (apart : ∀ x∈xs, x∉f)
    (indep : ∀ i∈f, ∀ j∈f, ¬r.conflict i j)
    (closed : ∀ i∈f, ∀ j∈xs, ¬r.requires i j)
    (parentClear : ∀ i∈xs, ∀ j∈xs, r.requires i j → ∀ a∈f, ¬r.conflict a j)
    (fit : cost (ordinary r w) (f++xs) ≤ B) :
    2^(f.map w).sum * ((choices xs).map (fun s =>
      term (ordinary r w) B (f++xs) (f++s))).sum = mass (ordinary r w) B (outside r f xs) := by
  let g := ordinary r w
  let keep := fun j => decide (∀ i∈f, ¬r.conflict i j)
  rw [mul_sum,mass,outside,filtered_choices,sum_filter]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  have inc := (sublist_of_choice hs).subset
  have ok_iff : s.all keep = true ↔ ∀ j∈s, ∀ i∈f, ¬r.conflict i j := by
    simp [keep,List.all_eq_true]
  change 2^(f.map w).sum * term g B (f++xs) (f++s) =
    if s.all keep then term g B (outside r f xs) s else 0
  by_cases ok : s.all keep = true
  · have eq : relaxed g (f++xs) (f++s) ↔ relaxed g (outside r f xs) s := by
      constructor
      · intro z
        refine ⟨fun i hi j hj => z.1 i (List.mem_append_right _ hi) j (List.mem_append_right _ hj),?_⟩
        intro i hi j hj h
        have mem := (List.mem_filter.mp hj).1
        exact (List.mem_append.mp (z.2 i (List.mem_append_right _ hi) j (List.mem_append_right _ mem) h)).resolve_left
          (apart j mem)
      · intro z
        constructor
        · intro i hi j hj
          rcases List.mem_append.mp hi with hf|hs <;> rcases List.mem_append.mp hj with hg|ht
          · exact indep _ hf _ hg
          · exact ok_iff.mp ok j ht i hf
          · exact fun h => ok_iff.mp ok i hs j hg (r.symmetric _ _ h)
          · exact z.1 i hs j ht
        · intro i hi j hj h
          rcases List.mem_append.mp hj with fixed|outside
          · exact List.mem_append_left _ fixed
          · rcases List.mem_append.mp hi with fi|si
            · exact False.elim (closed i fi j outside h)
            · apply List.mem_append_right
              exact z.2 i si j (List.mem_filter.mpr ⟨outside,
                decide_eq_true <| parentClear i (inc si) j outside h⟩) h
    have wide := Nat.le_trans (cost_mono g ((sublist_of_choice hs).append_left f)) fit
    simp only [term,ok,eq,if_true]
    split
    · simp only [cost,ordinary,number,g,List.map_append,List.sum_append,Nat.add_zero,units] at wide ⊢
      rw [←Nat.pow_add]; congr 1; omega
    · simp
  · have bad : ¬ relaxed g (f++xs) (f++s) := fun h => ok (ok_iff.mpr <|
        fun j hj i hi => h.1 i (List.mem_append_left _ hi) j (List.mem_append_right _ hj))
    simp [term,bad,ok]

private theorem absent_term (r : Rules V) (w : V → Nat) (v : V) (xs s : List V) {B : Nat}
    (sub : s ⊆ xs) (leaf : ∀ i∈xs, ¬r.requires i v) :
    term (ordinary r w) B (v::xs) s = term (ordinary r w) B xs s := by
  let g := ordinary r w
  have iff : relaxed g (v::xs) s ↔ relaxed g xs s := by
    refine ⟨fun z => ⟨z.1,fun i hi j hj => z.2 i hi j (List.mem_cons_of_mem _ hj)⟩,?_⟩
    refine fun z => ⟨z.1,?_⟩
    intro i hi j hj req
    rcases List.mem_cons.mp hj with rfl|hj
    · exact False.elim (leaf i (sub hi) req)
    · exact z.2 i hi j hj req
  change term g B (v::xs) s = term g B xs s
  simp only [term,iff]

private theorem absent_mass (r : Rules V) (w : V → Nat) (v : V) (xs : List V) (B : Nat)
    (leaf : ∀ i∈xs, ¬r.requires i v) :
    ((choices xs).map (term (ordinary r w) B (v::xs))).sum = mass (ordinary r w) B xs := by
  apply congrArg List.sum
  exact List.map_congr_left (fun s hs => absent_term r w v xs s (sublist_of_choice hs).subset leaf)

/-- An ordinary gate may be adjacent to children of different roots. The
selected link removes all and only its conflicting labels. -/
theorem ordinary_split (r : Rules V) (w : V → Nat) (v : V) (xs : List V) {B : Nat}
    (fresh : v∉xs) (unrequired : ∀ i∈xs, ¬r.requires i v)
    (optional : ∀ j∈xs, ¬r.requires v j)
    (clear : ∀ i∈xs, ∀ j∈xs, r.requires i j → ¬r.conflict v j)
    (fit : cost (ordinary r w) (v::xs) ≤ B) :
    2^(w v) * mass (ordinary r w) B (v::xs) = 2^(w v) * mass (ordinary r w) B xs +
      mass (ordinary r w) B (outside r [v] xs) := by
  have sel := selected_block r w [v] xs (by
    intro x hx h; obtain rfl := List.mem_singleton.mp h; exact fresh hx)
    (by simpa using r.irreflexive v) (by simpa using optional)
    (by simpa using clear) fit
  calc
    _ = 2^(w v) * (((choices xs).map (term (ordinary r w) B (v::xs))).sum +
      ((choices xs).map (fun s => term (ordinary r w) B (v::xs) (v::s))).sum) := by
      simp [mass,choices,List.map_map,Function.comp_def]
    _ = _ := by rw [Nat.mul_add,absent_mass r w v xs B unrequired]; simpa using
                  congrArg (2^(w v)*mass (ordinary r w) B xs + ·) sel

/-- Selecting a child forces its parent into the same monomial. Removing both
activities leaves the induced link with the child's neighbors erased, while
the other child is freely available. -/
theorem child_split (r : Rules V) (w : V → Nat) (v root : V) (xs : List V) {B : Nat}
    (nd : (v::root::xs).Nodup) (req : r.requires v root)
    (unrequired : ∀ i∈root::xs, ¬r.requires i v)
    (other : ∀ j∈xs, ¬r.requires v j) (rootAt : RootAt r root (v::root::xs))
    (clear : ∀ i∈xs, ∀ j∈xs, r.requires i j → ¬r.conflict v j)
    (fit : cost (ordinary r w) (v::root::xs) ≤ B) :
    2^(w v+w root) * mass (ordinary r w) B (v::root::xs) =
      2^(w v+w root) * mass (ordinary r w) B (root::xs) +
      mass (ordinary r w) B (outside r [v,root] xs) := by
  let g := ordinary r w
  obtain ⟨vnew,nd'⟩ := List.nodup_cons.mp nd
  have rootNew := (List.nodup_cons.mp nd').1
  have vNew := fun hx : v∈xs => vnew (List.mem_cons_of_mem _ hx)
  have edge := rootAt.clear v (by simp)
  have sel := selected_block r w [v,root] xs (by
    intro x hx h; simp at h; rcases h with rfl|rfl <;> contradiction)
    (by simp [r.irreflexive,edge,show ¬r.conflict v root from fun h => edge (r.symmetric _ _ h)])
    (by
      intro i hi j hj; simp at hi; rcases hi with rfl|rfl
      · exact other j hj
      · exact rootAt.optional j (by simp [hj]))
    (by
      intro i hi j hj h a ha; simp at ha; rcases ha with rfl|rfl
      · exact clear i hi j hj h
      · exact rootAt.clear j (by simp [hj])) fit
  have mixed (s) (hs : s∈choices xs) : term g B (v::root::xs) (v::s)=0 := by
    apply if_neg
    intro z
    have must := z.2 v (by simp) root (by simp) req
    rcases List.mem_cons.mp must with h|h
    · exact vnew (by simp [←h])
    · exact rootNew ((sublist_of_choice hs).mem h)
  have zeros : ((choices xs).map (fun s => term g B (v::root::xs) (v::s))).sum = 0 := by
    apply List.sum_eq_zero_iff_forall_eq_nat.mpr
    intro a ha
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
    exact mixed s hs
  have step : mass g B (v::root::xs) = mass g B (root::xs) +
      ((choices xs).map (fun s => term g B (v::root::xs) (v::root::s))).sum := by
    change ((choices (v::root::xs)).map _).sum = _
    rw [choices,List.map_append,List.sum_append,absent_mass r w v _ B unrequired]
    simp only [choices,List.map_append,List.sum_append,List.map_map,Function.comp_def,zeros,Nat.zero_add]
    rfl
  change 2^(w v+w root) * mass g B (v::root::xs) = _
  rw [step,Nat.mul_add]
  exact congrArg (2^(w v+w root)*mass g B (root::xs)+·) (by simpa using sel)

private theorem cut_clip (r : Rules V) (w : V → Nat) (v : V) (xs cut : List V)
    {B c shift : Nat} (nd : (v::xs).Nodup)
    (fit : cost (ordinary r w) (v::xs) ≤ B) (sub : cut.Sublist xs)
    (eqn : 2^shift * mass (ordinary r w) B (v::xs) = 2^shift * mass (ordinary r w) B xs +
        mass (ordinary r w) B cut)
    (good : ∀ ys, ys.Sublist xs → Holds ys.length B (mass (ordinary r w) B ys))
    (bad : 2^(xs.length+1) < population (mass (ordinary r w) B (v::xs))*2^c) :
    mass (ordinary r w) B xs < 2^(B+c) := by
  let g := ordinary r w
  apply Nat.lt_of_not_ge
  intro reached
  obtain ⟨er, pm₀⟩ := sub.exists_perm_append
  have pm := (pm₀.trans List.perm_append_comm).symm
  have room := Nat.le_trans (cost_mono g (List.sublist_cons_self v xs)) fit
  have proj := projection g er cut (B := B) (pm.nodup_iff.mpr (List.nodup_cons.mp nd).2)
    (by rw [KS.GradeCounts.cost_perm g pm]; exact room)
  rw [mass_perm g pm room] at proj
  have sizes := pm.length_eq
  rw [List.length_append] at sizes
  have cutLo : 2^(B+(c-er.length)) ≤ mass g B cut := by
    by_cases h : er.length ≤ c
    · apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos er.length)
      rw [←Nat.pow_add,show er.length+(B+(c-er.length))=B+c by omega]
      exact Nat.le_trans reached proj
    · simpa only [Nat.sub_eq_zero_of_le (by omega : c≤er.length),Nat.add_zero] using empty_unit r w cut B
  have link := at_lower (good cut sub) cutLo
  let d := min c er.length
  have level : c-er.length+d = c := by dsimp [d]; omega
  have len : cut.length+d ≤ xs.length := by dsimp [d]; omega
  have z := Nat.mul_le_mul_right (2^d) link
  rw [Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add,level] at z
  have h₁ := Nat.le_trans z (Nat.pow_le_pow_right (by decide) len)
  have h₂ := at_lower (good xs (List.Sublist.refl _)) reached
  have pop := population_add_le (2^shift*mass (ordinary r w) B xs) (mass (ordinary r w) B cut)
  rw [←eqn,population_scale,population_scale] at pop
  have both := Nat.mul_le_mul_right (2^c) pop
  rw [Nat.add_mul] at both
  rw [Nat.pow_succ] at bad
  omega

/-- The forbidden ordinary vertex cannot retain the old binade. The
induction budget is needed solely on genuine induced graphs. -/
theorem ordinary_clip (r : Rules V) (w : V → Nat) (v : V) (xs : List V) {B c : Nat}
    (nd : (v::xs).Nodup) (leaf : ∀ i∈xs, ¬r.requires i v) (optional : ∀ j∈xs, ¬r.requires v j)
    (clear : ∀ i∈xs, ∀ j∈xs, r.requires i j → ¬r.conflict v j)
    (fit : cost (ordinary r w) (v::xs) ≤ B)
    (good : ∀ ys, ys.Sublist xs → Holds ys.length B (mass (ordinary r w) B ys))
    (bad : 2^(xs.length+1) < population (mass (ordinary r w) B (v::xs))*2^c) :
    mass (ordinary r w) B xs < 2^(B+c) :=
  cut_clip r w v xs (outside r [v] xs) nd fit List.filter_sublist
    (ordinary_split r w v xs (List.nodup_cons.mp nd).1 leaf optional clear fit) good bad

/-- The forbidden child cannot retain the old binade, including when
its conflicting ordinary vertex also blocks another root's child. -/
theorem child_clip (r : Rules V) (w : V → Nat) (v root : V) (xs : List V) {B c : Nat}
    (nd : (v::root::xs).Nodup) (req : r.requires v root)
    (leaf : ∀ i∈root::xs, ¬r.requires i v)
    (other : ∀ j∈xs, ¬r.requires v j) (rootAt : RootAt r root (v::root::xs))
    (clear : ∀ i∈xs, ∀ j∈xs, r.requires i j → ¬r.conflict v j)
    (fit : cost (ordinary r w) (v::root::xs) ≤ B)
    (good : ∀ ys, ys.Sublist (root::xs) → Holds ys.length B (mass (ordinary r w) B ys))
    (bad : 2^((root::xs).length+1) < population (mass (ordinary r w) B (v::root::xs))*2^c) :
    mass (ordinary r w) B (root::xs) < 2^(B+c) :=
  cut_clip r w v (root::xs) (outside r [v,root] xs) nd fit (List.filter_sublist.cons _)
    (child_split r w v root xs nd req leaf other rootAt clear fit) good bad

/-- Partition hypotheses on the labelled prerequisite relation. Each child
has at most one parent and only roots can be required. -/
structure RootSystem (r : Rules V) (xs : List V) where
  isRoot : V → Prop
  rootAt : ∀ v∈xs, isRoot v → RootAt r v xs
  parent : ∀ i∈xs, ∀ j∈xs, r.requires i j → isRoot j
  uniqueParent : ∀ i∈xs, ∀ u∈xs, ∀ v∈xs, r.requires i u → r.requires i v → u=v

def RootSystem.restrict {r : Rules V} {xs ys : List V} (s : RootSystem r xs) (inc : ys⊆xs) :
    RootSystem r ys where
  isRoot := s.isRoot
  rootAt := fun v hv root => (s.rootAt v (inc hv) root).restrict (fun _ h => inc h)
  parent := fun i hi j hj req => s.parent i (inc hi) j (inc hj) req
  uniqueParent := fun i hi u hu v hv => s.uniqueParent i (inc hi) u (inc hu) v (inc hv)

private theorem monotone_nonroots (r : Rules V) (w : V → Nat) (more core : List V) (B : Nat)
    (leaf : ∀ j∈more, ∀ i∈more++core, ¬r.requires i j) :
    mass (ordinary r w) B core ≤ mass (ordinary r w) B (more++core) := by
  induction more with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    have earlier := ih (fun j hj i hi => leaf j (List.mem_cons_of_mem _ hj) i (List.mem_cons_of_mem _ hi))
    have z := absent_mass r w v (vs++core) B (fun i hi =>
      leaf v (by simp) i (List.mem_cons_of_mem _ hi))
    apply Nat.le_trans earlier
    change _ ≤ ((choices (v::(vs++core))).map _).sum
    simp only [List.cons_append,choices,List.map_append,List.sum_append,z]
    omega

/-- In a least violating marked graph, every proper relaxed subfamily lies
below the full binade as soon as every actual smaller induced graph satisfies
its own population inequality. Restrictions can contain a child but omit its
parent. No monotonicity through insertion of a root is assumed. -/
theorem proper_subfamily (r : Rules V) (w : V → Nat) (vs : List V) {B c : Nat}
    (nd : vs.Nodup) (sys : RootSystem r vs) (fit : cost (ordinary r w) vs ≤ B)
    (smaller : ∀ ys : List V, ys.Nodup → ys⊆vs → ys.length<vs.length →
      Holds ys.length (cost (ordinary r w) ys) (tightMass (ordinary r w) ys))
    (bad : 2^vs.length < population (mass (ordinary r w) B vs)*2^c)
    (missing chosen : List V) (order : (missing++chosen).Perm vs) (ne : missing≠[]) :
    mass (ordinary r w) B chosen < 2^(B+c) := by
  let g := ordinary r w
  let rs := missing.filter (fun x => decide (sys.isRoot x))
  let rest := missing.filter (fun x => decide (¬sys.isRoot x))
  have part : (rs++rest).Perm missing := by
    simpa only [rs,rest,decide_not] using List.filter_append_perm (fun x => decide (sys.isRoot x)) missing
  have pm : (rs++(rest++chosen)).Perm vs := by
    simpa only [List.append_assoc] using (part.append_right chosen).trans order
  have frame := pm.nodup_iff.mpr nd
  have cap : cost g (rs++(rest++chosen)) ≤ B := by rw [KS.GradeCounts.cost_perm g pm]; exact fit
  have bigger (as : List V) (inc : as.Sublist (rs++(rest++chosen))) :
      as.Nodup ∧ as⊆vs ∧ cost g as ≤ B := ⟨inc.nodup frame,
        fun x hx => pm.mem_iff.mp (inc.mem hx), Nat.le_trans (cost_mono g inc) cap⟩
  have mono (xs : List V) (isNon : ∀ x∈xs, ¬sys.isRoot x) (incl : xs++chosen ⊆ vs) :=
    monotone_nonroots r w xs chosen B (fun j hj i hi req =>
      isNon j hj (sys.parent i (incl hi) j (incl (List.mem_append_left _ hj)) req))
  have noRoots : ∀ x∈rest, ¬sys.isRoot x := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have coreInc := List.sublist_append_right rs (rest++chosen)
  by_cases nonempty : rs≠[]
  · have len₀ : 0<rs.length := List.length_pos_iff.mpr nonempty
    have len := pm.length_eq
    rw [List.length_append] at len
    have bound := missing_roots r w rs (rest++chosen) (c:=c) frame
      (fun v hv => (sys.rootAt v (pm.mem_iff.mp (List.mem_append_left _ hv))
        (of_decide_eq_true (List.mem_filter.mp hv).2)).restrict (fun _ hx => pm.mem_iff.mp hx))
      cap (fun ys sub => by
        have incl := bigger ys (sub.trans coreInc)
        exact grid_good g ys incl.2.2 (smaller ys incl.1 incl.2.1 (by have := sub.length_le; omega)))
    apply Nat.lt_of_le_of_lt (mono rest noRoots (bigger _ coreInc).2.1)
    apply Nat.lt_of_not_ge
    intro h
    have got := bound h
    rw [mass_perm g pm fit,len] at got
    exact (Nat.not_lt_of_ge got) bad
  · have eq := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => nonempty (List.ne_nil_of_mem hx))
    have reduced : (rest++chosen).Perm vs := by simpa only [eq,List.nil_append] using pm
    have rne : rest ≠ [] := by
      intro h
      have z := part.length_eq
      simp only [eq,h,List.nil_append,List.length_nil] at z
      exact ne (List.length_eq_zero_iff.mp z.symm)
    cases rr : rest with
    | nil => exact False.elim (rne rr)
    | cons v tail =>
      let rem := tail++chosen
      have seq : (v::rem).Perm vs := by simpa only [rr,List.cons_append] using reduced
      have uniq := seq.nodup_iff.mpr nd
      have incl (i) (hi : i∈rem) : i∈vs := seq.mem_iff.mp (List.mem_cons_of_mem _ hi)
      have vmem : v∈vs := seq.mem_iff.mp (by simp)
      have leaf (i) (hi : i∈rem) : ¬r.requires i v := fun req =>
        noRoots v (rr ▸ List.Mem.head _) (sys.parent i (incl i hi) v vmem req)
      have links (i) (hi : i∈rem) (j) (hj : j∈rem) (req : r.requires i j) : ¬r.conflict v j :=
        fun h => (sys.rootAt j (incl j hj) (sys.parent i (incl i hi) j (incl j hj) req)).clear v vmem (r.symmetric _ _ h)
      have cap' : cost g (v::rem) ≤ B := by rw [KS.GradeCounts.cost_perm g seq]; exact fit
      have bad' : 2^(rem.length+1) < population (mass g B (v::rem))*2^c := by
        have n := seq.length_eq
        rw [mass_perm g seq fit,show rem.length+1=vs.length from n]
        exact bad
      have properOK (ys : List V) (h : ys.Sublist rem) : Holds ys.length B (mass g B ys) := by
        have total := seq.length_eq
        simp only [List.length_cons] at total
        exact grid_good g ys (Nat.le_trans (cost_mono g (h.cons v)) cap') (smaller ys
          (h.nodup (List.nodup_cons.mp uniq).2) (fun _ hx => incl _ (h.mem hx)) (by have := h.length_le; omega))
      apply Nat.lt_of_le_of_lt (mono tail (fun i hi => noRoots i (rr ▸ List.mem_cons_of_mem _ hi)) (fun _ h => incl _ h))
      by_cases child : ∃ j∈rem, r.requires v j
      · obtain ⟨parent,hp,req⟩ := child
        let xs := rem.erase parent
        have perm : (parent::xs).Perm rem := (List.perm_cons_erase hp).symm
        have arr := (perm.cons v).trans seq
        have fit' : cost g (v::parent::xs) ≤ B := by rw [KS.GradeCounts.cost_perm g arr]; exact fit
        have sub (i) (hi : i∈xs) := perm.mem_iff.mp (List.mem_cons_of_mem _ hi)
        have z := child_clip r w v parent xs (arr.nodup_iff.mpr nd) req
          (fun i h => leaf i (perm.mem_iff.mp h))
          (fun j hj q => (List.nodup_cons.mp (perm.nodup_iff.mpr (List.nodup_cons.mp uniq).2)).1
            ((sys.uniqueParent v vmem j (incl j (sub j hj)) parent (incl _ hp) q req) ▸ hj))
          ((sys.rootAt parent (incl _ hp) (sys.parent v vmem parent (incl _ hp) req)).restrict
            (fun _ hx => arr.mem_iff.mp hx))
          (fun i hi j hj => links i (sub i hi) j (sub j hj)) fit' (fun ys h => by
            have ndp := h.nodup (perm.nodup_iff.mpr (List.nodup_cons.mp uniq).2)
            have b := arr.length_eq
            simp only [List.length_cons] at b
            exact grid_good g ys (Nat.le_trans (cost_mono g (h.cons v)) fit') (smaller ys ndp
              (fun _ hx => incl _ (perm.mem_iff.mp (h.mem hx))) (by have := h.length_le; simp only [List.length_cons] at this; omega)))
          (by rw [mass_perm g arr fit,show (parent::xs).length+1=vs.length from arr.length_eq]; exact bad)
        rw [mass_perm g perm (Nat.le_trans (cost_mono g (List.sublist_cons_self ..)) cap')] at z
        exact z
      · exact ordinary_clip r w v rem uniq leaf
          (fun j hj h => child ⟨j,hj,h⟩) links cap' properOK bad'

/-- Tight-grid version for the absorbed-layout and saturation reductions. -/
theorem proper_tight (r : Rules V) (w : V → Nat) (vs : List V) {C : Nat}
    (nd : vs.Nodup) (sys : RootSystem r vs)
    (smaller : ∀ ys : List V, ys.Nodup → ys⊆vs → ys.length<vs.length →
      Holds ys.length (cost (ordinary r w) ys) (tightMass (ordinary r w) ys))
    (bad : 2^vs.length < population (tightMass (ordinary r w) vs)*2^C)
    (missing chosen : List V) (order : (missing++chosen).Perm vs) (ne : missing≠[]) :
    tightMass (ordinary r w) chosen < 2^(C+cost (ordinary r w) chosen) := by
  let g := ordinary r w
  let B := cost g vs
  have below := proper_subfamily r w vs nd sys (Nat.le_refl _) smaller bad missing chosen order ne
  change mass g B chosen < 2^(B+C) at below
  have equalCost := KS.GradeCounts.cost_perm g order
  have fit : cost g chosen ≤ B := (cost_mono g (List.sublist_append_right missing chosen)).trans equalCost.le
  let k := B - cost g chosen
  have eq : cost g chosen + k = B := by dsimp [k]; omega
  have eqMass := mass_scale g chosen (B:=cost g chosen) k (Nat.le_refl _)
  rw [eq] at eqMass
  rw [eqMass,show B+C = C+cost g chosen+k by omega,Nat.pow_add] at below
  exact (Nat.mul_lt_mul_right (Nat.two_pow_pos k)).mp below

end
end KS.MarkedMinimal
