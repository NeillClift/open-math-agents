import NormalizedSelection
import Mathlib.Data.List.Nodup

/-! Bijection between the physical fork/interval records and the labelled
independent, prerequisite-closed subsets of the global marked graph. -/
namespace KS.NormalizedFamilies
open KS.Blocks KS.NormalizedPorts KS.NormalizedChain KS.NormalizedGraph KS.NormalizedSelection KS.PrefixMass
noncomputable section
open Classical

def tags : RootChoice → List Part
  | .absent => []
  | .alone => [.root]
  | .left => [.root,.left]
  | .right => [.root,.right]
  | .both => [.root,.left,.right]

theorem tags_spec (r : RootChoice) : (tags r).Sublist partList ∧ partOK (tags r) ∧
    (tags r).contains .left=leftChosen r ∧ (tags r).contains .right=rightChosen r := by
  cases r <;> unfold partOK <;> decide

theorem tags_inj : Function.Injective tags := by intro r s; cases r <;> cases s <;> decide

private theorem untag (t : List Part) (sub : t.Sublist partList) (ok : partOK t) :
    ∃ r, tags r=t := by
  have sel := NormalizedPieceGraph.choice_iff.mpr sub
  simp [partList,KS.PrefixMass.choices] at sel
  rcases sel with q|q|q|q|q|q|q|q <;> subst t
  all_goals first
    | exact ⟨.absent,rfl⟩ | exact ⟨.alone,rfl⟩ | exact ⟨.left,rfl⟩
    | exact ⟨.right,rfl⟩ | exact ⟨.both,rfl⟩ | exact False.elim ((by unfold partOK; decide : ¬partOK _) ok)

def encode : (c : Chain) → Selection → List (Label c)
  | .init _,.init s => s
  | .step c _ _,.step t r s => concat (encode c t) (tags r) s
  | _,_ => []

private theorem concat_inj {c : Chain} {a a' : List (Label c)} {t t' : List Part} {s s' : List Nat}
    (eq : concat a t s=concat a' t' s') : a=a' ∧ t=t' ∧ s=s' := by
  let abs (x : Sum (Label c) (Sum Part Nat)) := match x with | .inl v => some v | _ => none
  let tag (x : Sum (Label c) (Sum Part Nat)) := match x with | .inr (.inl z) => some z | _ => none
  let gate (x : Sum (Label c) (Sum Part Nat)) := match x with | .inr (.inr i) => some i | _ => none
  refine ⟨?_,?_,?_⟩
  · simpa [concat,abs,List.filterMap_map,Function.comp_def] using congrArg (List.filterMap abs) eq
  · simpa [concat,tag,List.filterMap_map,Function.comp_def] using congrArg (List.filterMap tag) eq
  · simpa [concat,gate,List.filterMap_map,Function.comp_def] using congrArg (List.filterMap gate) eq

private theorem concat_sub {c : Chain} {a a' : List (Label c)} {ps ps' : List Part} {s s' : List Nat}
    (o : a.Sublist a') (k : ps.Sublist ps') (v : s.Sublist s') :
    (concat a ps s).Sublist (concat a' ps' s') := ((o.map _).append (k.map _)).append (v.map _)

private theorem split_sub {c : Chain} {old : List (Label c)} {parts : List Part} {gates : List Nat}
    {x : List (Sum (Label c) (Sum Part Nat))} (sub : x.Sublist (concat old parts gates)) :
    ∃ a t s, x=concat a t s ∧ a.Sublist old ∧ t.Sublist parts ∧ s.Sublist gates := by
  obtain ⟨lhs,gs,rfl,ol,mg⟩ := List.sublist_append_iff.mp sub
  obtain ⟨as,ps,rfl,ma,mp⟩ := List.sublist_append_iff.mp ol
  obtain ⟨a,sa,rfl⟩ := List.sublist_map_iff.mp ma
  obtain ⟨t,st,rfl⟩ := List.sublist_map_iff.mp mp
  obtain ⟨s,ss,rfl⟩ := List.sublist_map_iff.mp mg
  exact ⟨a,t,s,rfl,sa,st,ss⟩

private theorem valid_init (p : Piece) (b : Bool) (s : List Nat) :
    Good (.init p) b s ↔ NormalizedPieceGraph.independent p s ∧
       ∀ i∈s, NormalizedPieceGraph.allow p false b i := by
  change ((NormalizedPieceGraph.independent p s ∧ _) ∧ _) ↔ _
  simp only [EndOK,NormalizedPieceGraph.allow,Bool.false_eq_true,false_implies,true_and,
    trailing,terminal]
  have one (i : Nat) : (b=true → ¬(p.reuseLast=true ∧ i+1=p.length)) ↔
      ((b && p.reuseLast)=true → i≠p.length-1) := by
    by_cases yes : p.reuseLast=true
    · obtain ⟨n,sz,_⟩ := p.reuseValid yes
      simp [yes,sz]
    · simp [yes]
  constructor
  · rintro ⟨⟨ind,_⟩,end_⟩
    exact ⟨ind,fun i hi => (one i).mp (end_ _ hi)⟩
  · rintro ⟨ind,end_⟩
    exact ⟨⟨ind,fun _ _ _ _ req => False.elim req⟩,fun i hi => (one i).mpr (end_ _ hi)⟩

private theorem local_masks (p : Piece) (l b : Bool) (s : List Nat) :
    s∈selections p l b ↔ s.Sublist (gates p p.length) ∧
      NormalizedPieceGraph.independent p s ∧ ∀ i∈s, NormalizedPieceGraph.allow p l b i := by
  rw [←(NormalizedPieceGraph.selections_perm p l b).mem_iff]
  simp only [NormalizedPieceGraph.masks,List.mem_filter,decide_eq_true_eq,NormalizedPieceGraph.choice_iff]

theorem encoded (c : Chain) (b : Bool) (rec : Selection) (h : valid c b rec) :
    (encode c rec).Sublist (verts c) ∧ Good c b (encode c rec) := by
  induction c generalizing b rec with
  | init p =>
    cases rec with
    | init s =>
      obtain ⟨sub,ok⟩ := (local_masks _ _ _ _).mp h
      exact ⟨sub,(valid_init _ _ _).mpr ok⟩
    | step => contradiction
  | step c f p ih =>
    cases rec with
    | init => contradiction
    | step t r s =>
      obtain ⟨old,okay⟩ := ih _ _ h.1
      obtain ⟨lg,ind,allow⟩ := (local_masks _ _ _ _).mp h.2
      obtain ⟨st,ok,l,right⟩ := tags_spec r
      refine ⟨concat_sub old st lg,(good_step _ _ _ _ _ _ _).mpr ⟨ok,?_,ind,?_⟩⟩
      · simpa only [l] using okay
      · simpa only [right] using allow

theorem decode (c : Chain) (b : Bool) (x : List (Label c)) (sub : x.Sublist (verts c))
    (good : Good c b x) : ∃ rec, valid c b rec ∧ encode c rec=x := by
  induction c generalizing b with
  | init p =>
    exact ⟨.init x,(local_masks _ _ _ _).mpr ⟨sub,(valid_init p b x).mp good⟩,rfl⟩
  | step c f p ih =>
    obtain ⟨old,ts,gs,eq,so,st,sg⟩ := split_sub sub
    subst x
    obtain ⟨o,prior,ind,allow⟩ := (good_step _ _ _ _ _ _ _).mp good
    obtain ⟨r,rfl⟩ := untag ts st o
    have ⟨_,_,left,right⟩ := tags_spec r
    rw [left] at prior; rw [right] at allow
    obtain ⟨t,ok,eq⟩ := ih _ _ so prior
    exact ⟨.step t r gs,⟨ok,(local_masks p (rightChosen r) b gs).mpr ⟨sg,ind,allow⟩⟩,
      congrArg (fun vs => concat (c:=c) vs (tags r) gs) eq⟩

private theorem enc_inj (c : Chain) (b b' : Bool) (x y : Selection) (ok : valid c b x)
    (ok' : valid c b' y) (eq : encode c x=encode c y) : x=y := by
  induction c generalizing x y b b' with
  | init p => cases x <;> cases y <;> first | contradiction | exact congrArg _ eq
  | step c f p ih =>
    cases x with
    | init => contradiction
    | step t r s =>
      cases y with
      | init => contradiction
      | step t' r' s' =>
        obtain ⟨old,tg,gs⟩ := concat_inj eq
        have ht := ih _ _ _ _ ok.1 ok'.1 old
        exact Selection.step.injEq .. |>.mpr ⟨ht,tags_inj tg,gs⟩

private theorem concat_nodup {c : Chain} {a : List (Label c)} {t : List Part} {s : List Nat}
    (old : a.Nodup) (parts : t.Nodup) (gs : s.Nodup) : (concat a t s).Nodup := by
  have sa : (a.map (Sum.inl : Label c → Sum (Label c) (Sum Part Nat))).Nodup :=
    old.map Sum.inl_injective
  have st : (t.map (fun v => (Sum.inr (Sum.inl v) : Sum (Label c) (Sum Part Nat)))).Nodup :=
    parts.map (fun _ _ e => Sum.inl.inj (Sum.inr.inj e))
  have sg : (s.map (fun v => (Sum.inr (Sum.inr v) : Sum (Label c) (Sum Part Nat)))).Nodup :=
    gs.map (fun _ _ e => Sum.inr.inj (Sum.inr.inj e))
  simp only [concat,List.nodup_append,sa,st,sg,true_and]
  constructor
  · intro x hx y hy
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    simp
  · intro x hx y hy
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    rcases List.mem_append.mp hx with h|h <;> obtain ⟨u,_,rfl⟩ := List.mem_map.mp h <;> simp

theorem verts_nodup (c : Chain) : (verts c).Nodup := by
  induction c with
  | init p => exact (NormalizedPieceGraph.desc p p.length).imp (fun h => Nat.ne_of_gt h)
  | step c f p ih =>
    exact concat_nodup ih (by decide : partList.Nodup)
      ((NormalizedPieceGraph.desc p p.length).imp (fun h => Nat.ne_of_gt h))

private theorem programs_nodup (c : Chain) (b : Bool) : (programs c b).Nodup := by
  induction c generalizing b with
  | init p => exact (families_nodup p false (p.outputIndex b)).map (fun _ _ eq => Selection.init.inj eq)
  | step c f p ih =>
    have rs : NormalizedChain.choices.Nodup := by decide
    apply List.nodup_flatMap.mpr
    refine ⟨?_,rs.imp (fun {r a} ne z hr ha => ?_)⟩
    · intro r _
      apply List.nodup_flatMap.mpr
      refine ⟨fun t _ => (families_nodup _ _ _).map (fun _ _ e => (Selection.step.inj e).2.2),?_⟩
      apply (ih _).imp
      rintro o o' neq x h h'
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      obtain ⟨_,_,e⟩ := List.mem_map.mp h'
      exact neq (Selection.step.inj e).1.symm
    · obtain ⟨t,_,hs⟩ := List.mem_flatMap.mp hr
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hs
      obtain ⟨s,_,hs'⟩ := List.mem_flatMap.mp ha
      obtain ⟨_,_,eq⟩ := List.mem_map.mp hs'
      exact ne (Selection.step.inj eq).2.1.symm

def graphSelections (c : Chain) (b : Bool) :=
  (KS.PrefixMass.choices (verts c)).filter (fun s => decide (Good c b s))

/-- Permutation, rather than mere set coincidence: every physical selection
and every feasible labelled graph row is counted with its true multiplicity. -/
theorem selection_perm (c : Chain) (b : Bool) :
    (graphSelections c b).Perm ((programs c b).map (encode c)) := by
  have n₁ := (NormalizedPieceGraph.choice_nodup (verts_nodup c)).filter (fun s => decide (Good c b s))
  have n₂ := (programs_nodup c b).map_on (fun x hx y hy eq =>
    enc_inj c b b x y ((mem_programs _ _ _).mp hx) ((mem_programs _ _ _).mp hy) eq)
  apply (List.perm_ext_iff_of_nodup n₁ n₂).mpr
  intro s
  change s ∈ graphSelections c b ↔ _
  rw [graphSelections,List.mem_map,List.mem_filter,decide_eq_true_eq,NormalizedPieceGraph.choice_iff]
  constructor
  · rintro ⟨sub,h⟩
    obtain ⟨x,ok,eq⟩ := decode c b s sub h
    exact ⟨x,(mem_programs _ _ _).mpr ok,eq⟩
  · rintro ⟨x,h,rfl⟩; exact encoded c b x ((mem_programs _ _ _).mp h)


end
end KS.NormalizedFamilies
