import LayoutVerdict
import LayoutLabels
import LayoutTerms

/-! Follow the actual graph inside a checked tree. The layout path can choose
different anchor labels and clash masks at each prefix. A least violation would
make every verdict on that path fail, contrary to the checked root. -/
namespace KS.LayoutDescent
open KS.PrefixMass KS.Propagation KS.Layouts KS.LayoutLabels KS.AnchorAdmission
noncomputable section
open Classical

/-- Literal successor multiset of terms in `Layouts.tree`. -/
def nextTerms (terms : List Term) (depth D w b shared clashes : Nat) : List Term :=
  terms ++ ((terms.filter (fun t => (t.used &&& clashes) == 0)).map
    (fun t => { used := t.used ||| (1 <<< depth),
                anchors := t.anchors ||| (((2^b-1) <<< D) ||| shared),
                raw := t.raw+w }))

abbrev prefixTerms (g : Graph V A) (idx : V → Nat) (pre : List V) (old : List A) : List Term :=
  KS.LayoutTerms.terms g idx (fun v => code (g.touches v) old) pre

def Numerators (g : Graph V A) (idx : V → Nat) (light rs : List V) (rows : List Nat) : Prop :=
  ∀ pre todo : List V, light=pre.reverse++todo → ∀ old : List A, Seen g (pre++rs) old →
    value rows (rawWeight g pre+old.length) (prefixTerms g idx pre old) = tightMass g (pre++rs)

def Children (g : Graph V A) (idx : V → Nat) (light rs : List V) : Prop :=
  ∀ (pre : List V) (v : V) (tail : List V), light=pre.reverse++(v::tail) →
    ∀ old : List A, Seen g (pre++rs) old → ∃ shared clashes : Nat,
      shared < 2^old.length ∧ population shared + fresh g v (pre++rs) ≤ 2 ∧ clashes < 2^pre.length ∧
      prefixTerms g idx (v::pre) (old++newly g (pre++rs) v) =
        nextTerms (prefixTerms g idx pre old) pre.length old.length (g.raw v) (fresh g v (pre++rs)) shared clashes

private theorem seed_seen (g : Graph V A) (rs : List V) (hz : cost g rs=0) : Seen g rs [] := by
  have h : number (hit g rs) g.anchors=0 := by unfold cost at hz; omega
  rw [number_length] at h
  unfold Seen
  rw [List.length_eq_zero_iff.mp h]

theorem prefix_precision (g : Graph V A) (pre rs : List V) (old : List A)
    (seen : Seen g (pre++rs) old) (hz : cost g rs=0) : rawWeight g pre+old.length=cost g (pre++rs) := by
  have z : (rs.map g.raw).sum=0 := by unfold cost at hz; omega
  simp only [rawWeight,seen_length _ _ _ seen,cost,List.map_append,List.sum_append,z,Nat.add_zero]

private theorem checked_child (rows : List Nat) {r c depth W D w b : Nat} {terms : List Term}
    {later : List (Nat×Nat)} (parent : tree rows r c depth W D terms ((w,b)::later)=true)
    (bad : verdict rows r c depth W D terms ((w,b)::later) ≠ some true)
    (shared clashes : Nat) (hs : shared < 2^D) (hb : population shared+b ≤ 2)
    (hc : clashes < 2^depth) :
    tree rows r c (depth+1) (W+w) (D+b) (nextTerms terms depth D w b shared clashes) later=true := by
  rw [tree] at parent
  cases e : verdict rows r c depth W D terms ((w,b)::later) with
  | some x => cases x <;> simp_all
  | none =>
    simp only [e] at parent
    have hit := List.all_eq_true.mp parent shared (List.mem_range.mpr hs)
    rw [if_neg (Nat.not_lt.mpr hb)] at hit
    exact List.all_eq_true.mp hit clashes (List.mem_range.mpr hc)

/-- The checked root excludes a least graph violation if the masks enumerate
its exact prefix masses and the graph next-vertex transition is represented.
The two representation hypotheses are independent of the truth values of the
checker and all numerical cutoffs. -/
theorem close (g : Graph V A) (idx : V → Nat) (light heavy rs : List V) {C : Nat}
    (rows : List Nat) (hz : cost g rs=0)
    (nd : ((heavy++light.reverse)++rs).Nodup)
    (cuts : ProperCuts g light heavy rs C)
    (entry : 2^(C+cost g ((heavy++light.reverse)++rs)) ≤ tightMass g ((heavy++light.reverse)++rs))
    (viol : 2^(heavy.length+light.length+rs.length) <
      population (tightMass g ((heavy++light.reverse)++rs))*2^C)
    (cap : 50*rawProduct g heavy ≤ 51*2^rawWeight g heavy)
    (numerators : Numerators g idx light rs rows) (children : Children g idx light rs)
    (checked : tree rows rs.length C 0 0 0 [⟨0,0,0⟩] (placements g rs light)=true) : False := by
  have descend (todo pre : List V) (split : light=pre.reverse++todo) (old : List A)
      (seen : Seen g (pre++rs) old)
      (node : tree rows rs.length C pre.length (rawWeight g pre) old.length (prefixTerms g idx pre old)
        (placements g (pre++rs) todo)=true) : False := by
    have no := KS.LayoutVerdict.actual_prefix g light heavy rs nd cuts entry viol cap pre todo split
      rows (prefixTerms g idx pre old) (rawWeight g pre) old.length
      (prefix_precision g pre rs old seen hz) (numerators pre todo split old seen)
    induction todo generalizing pre old with
    | nil =>
      rw [placements,tree] at node
      cases e : verdict rows rs.length C pre.length (rawWeight g pre) old.length (prefixTerms g idx pre old) [] with
      | none => simp [e] at node
      | some b => cases b <;> simp_all [placements]
    | cons v tail ih =>
      obtain ⟨shared,clashes,hs,hb,hc,next⟩ := children pre v tail split old seen
      let av := pre++rs
      have child := checked_child rows node no shared clashes hs hb hc
      have nextSeen := seen_step g av old v seen
      have nextSplit : light=(v::pre).reverse++tail := by simpa [List.append_assoc] using split
      have nextNode : tree rows rs.length C (v::pre).length (rawWeight g (v::pre))
          (old++newly g av v).length (prefixTerms g idx (v::pre) (old++newly g av v)) (placements g ((v::pre)++rs) tail)=true := by
        simp only [List.length_cons,List.length_append,fresh_length,rawWeight,List.map_cons,List.sum_cons]
        rw [Nat.add_comm (g.raw v),next]
        exact child
      apply ih (v::pre) nextSplit (old++newly g av v) nextSeen nextNode
      exact KS.LayoutVerdict.actual_prefix g light heavy rs nd cuts entry viol cap (v::pre) tail nextSplit
        rows _ _ _ (prefix_precision g _ _ _ nextSeen hz) (numerators _ _ nextSplit _ nextSeen)
  apply descend light [] (by simp) [] (by simpa using seed_seen g rs hz)
  simpa [prefixTerms,rawWeight] using checked

end
end KS.LayoutDescent
