import LayoutDescent

/-! The branch determined by inserting one actual positive vertex. -/
namespace KS.LayoutStep
open KS.PrefixMass KS.LayoutDescent KS.LayoutTerms KS.LayoutLabels
noncomputable section
open Classical

private theorem masks_congr (s : List V) {a b : V → Nat} (eq : ∀ v ∈ s, a v=b v) :
    unionMask a s=unionMask b s := by
  induction s with
  | nil => rfl
  | cons x xs ih => simp only [unionMask,eq x (by simp),ih (fun v hv => eq v (by simp [hv]))]

private theorem prefix_stable (g : Graph V A) (idx : V → Nat) (pre rs : List V) (old : List A) (v : V) :
    prefixTerms g idx pre (old++newly g (pre++rs) v) = prefixTerms g idx pre old := by
  unfold prefixTerms terms
  apply List.map_congr_left
  intro s hs
  have sub := sublist_of_choice (List.mem_filter.mp hs).1
  simp only [termOf]
  rw [masks_congr s (fun x hx => old_mask g (pre++rs) old v (List.mem_append_left _ (sub.mem hx)))]

/-- Pick the shared mask by testing the actual old anchors, and the clash
mask by testing older vertices in chronological order. -/
theorem children [DecidableEq V] (g : Graph V A) (light rs : List V) (nd : light.Nodup)
    (two : ∀ v ∈ light, number (g.touches v) g.anchors ≤ 2) :
    Children g (fun v => light.idxOf v) light rs := by
  intro pre v tail split old ok
  let av := pre++rs
  let shared := code (g.touches v) old
  let clashes := code (g.rules.conflict v) pre.reverse
  have distinct := split ▸ nd
  have nv : v ∉ pre.reverse :=
    fun mem => (List.nodup_append.mp distinct).2.2 _ mem _ (List.mem_cons_self) rfl
  have idx : light.idxOf v = pre.length := by simp [split,List.idxOf_append_of_notMem nv]
  have edges (x) (hx : x ∈ pre) : clashes.testBit (light.idxOf x) = true ↔ g.rules.conflict v x := by
    have h : x ∈ pre.reverse := by simpa using hx
    rw [split,List.idxOf_append_of_mem h]
    simp [clashes,code_at _ h]
  have near := new_mask g av old v
  have enter := terms_cons g (fun x => light.idxOf x) (fun x => code (g.touches x) (old++newly g av v))
    pre v pre.length old.length (fresh g v av) shared clashes idx near edges
  refine ⟨shared,clashes,code_lt _ _,?_,by simpa [clashes] using code_lt (g.rules.conflict v) pre.reverse,?_⟩
  · exact (shared_plus_fresh g av old v ok) ▸ two v (by simp [split])
  · change prefixTerms g _ (v::pre) (old++newly g av v) = _
    simpa only [nextTerms, prefix_stable g (fun x => light.idxOf x) pre rs old v, av] using enter

end
end KS.LayoutStep
