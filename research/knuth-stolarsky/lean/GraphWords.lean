import AnchorAdmission
import WeightAdmission

/-! The ordered raw weights of an actual graph satisfy the outer scalar
search's rank, mass and prefix population tests. -/
namespace KS.GraphWords
open KS.Propagation (population)
open KS.PrefixMass KS.GraphRank KS.WeightAdmission KS.Scalar KS.Marked

private theorem prefix_violation (g : Graph V A) (u rs : List V) (C j : Nat)
    (viol : 2^(u.length+rs.length) < population (tightMass g (u++rs))*2^C) :
    2^((u.drop j).length+(u.take j).length+rs.length) <
      population (tightMass g (u.drop j ++ (u.take j ++ rs)))*2^C := by
  have perm : u.Perm (u.drop j ++ u.take j) := by
    have h := List.perm_append_comm (l₁ := u.take j) (l₂ := u.drop j)
    rwa [List.take_append_drop] at h
  have full := KS.GradeCounts.tightMass_perm g (perm.append_right rs)
  have len := perm.length_eq
  simp only [List.length_append,List.append_assoc] at len full
  rwa [←full,←len]

/-- For every index, take precisely the indices up to and including it as the
light set in equation (7). This holds at heavy indices as well. -/
theorem rank_all (g : Graph V A) (u rs : List V) {C : Nat}
    (hz : cost g rs=0) (hM : residualCount g rs ≤ massFloor rs.length C)
    (positive : ∀ v ∈ u, 1 ≤ g.raw v)
    (ordered : (u.map g.raw).Pairwise (· ≤ ·))
    (two : ∀ v ∈ u, number (g.touches v) g.anchors ≤ 2)
    (viol : 2^(u.length+rs.length) < population (tightMass g (u++rs))*2^C)
    (i : Nat) (hi : i < (u.map g.raw).length) :
    rankBound rs.length C (i+1) ≤ (u.map g.raw)[i] := by
  have h : i < u.length := by simpa using hi
  have len : (u.take (i+1)).length = i+1 := by simp; omega
  have raw (v) (hv : v ∈ u.take (i+1)) : g.raw v ≤ (u.map g.raw)[i] := by
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hv
    have below : j≤i := by omega
    have jfit : j < (u.map g.raw).length := by omega
    have eq' : (u.map g.raw)[j] = g.raw v := by
      rw [List.getElem_map]; simpa only [List.getElem_take] using congrArg g.raw eq
    rw [←eq']
    rcases Nat.lt_or_eq_of_le below with earlier|rfl
    · exact List.pairwise_iff_getElem.mp ordered j i jfit hi earlier
    · exact Nat.le_refl _
  have b := rankBound_of_violation g (u.drop (i+1)) (u.take (i+1)) rs hz
    (w := (u.map g.raw)[i]) (by simpa only [List.getElem_map] using positive u[i] (List.getElem_mem _))
    (by omega) raw (fun v hv => two v (List.mem_of_mem_take hv)) hM
    (prefix_violation g u rs C (i+1) viol)
  simpa only [len] using b

private theorem enough_mono {b d r t c : Nat} (le : b ≤ d)
    (old : enoughOnes b r t c=true) : enoughOnes d r t c=true := by
  apply (enoughOnes_spec ..).mpr
  have mono : (b+1).log2 ≤ (d+1).log2 := (Nat.le_log2 (by omega)).mpr
    (Nat.le_trans (Nat.log2_self_le (by omega)) (by omega))
  have prev := (enoughOnes_spec ..).mp old
  simp only [Nat.shiftLeft_eq] at prev ⊢
  exact Nat.lt_of_lt_of_le prev (Nat.mul_le_mul_right _ mono)

/-- Prefix product using the actual weights. Each prefix can have its own
complement, since its conditional-population bound is permutation invariant. -/
theorem enough_prefix (g : Graph V A) (u rs : List V) {C : Nat}
    (hz : cost g rs=0) (hM : residualCount g rs ≤ massFloor rs.length C)
    (two : ∀ v ∈ u, number (g.touches v) g.anchors ≤ 2)
    (viol : 2^(u.length+rs.length) < population (tightMass g (u++rs))*2^C)
    (j : Nat) (hj : j ≤ u.length) :
    enoughOnes ((massFloor rs.length C * num ((u.map g.raw).take j)) <<< (2*j))
      rs.length j C = true := by
  let pre := u.take j
  have len : pre.length = j := by simp [pre,Nat.min_eq_left hj]
  have touch : touched g pre ≤ 2*j := len ▸ anchor_cap g pre (fun v hv => two v (List.mem_of_mem_take hv))
  have test := enoughOnes_of_violation g (u.drop j) pre rs hz hM (prefix_violation g u rs C j viol)
  rw [len] at test
  apply enough_mono _ test
  have le := Nat.mul_le_mul_left (massFloor rs.length C * num (pre.map g.raw))
    (Nat.pow_le_pow_right (n:=2) (by decide) touch)
  simpa only [pre,num,List.map_take,List.map_map,Function.comp_def,Nat.shiftLeft_eq,
    Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using le

private theorem rank14 {r c : Nat} (mem : (r,c) ∈ bins) : 8 ≤ rankBound r c 14 := by
  obtain ⟨rmem,can⟩ := List.mem_filter.mp mem
  obtain ⟨a,ha,hc⟩ := List.mem_flatMap.mp rmem
  obtain ⟨b,hb,hab⟩ := List.mem_map.mp hc
  cases hab
  obtain ⟨ra,ne⟩ := List.mem_filter.mp ha
  exact (light_length_cutoff (List.mem_range.mp ra) (by simpa using ne)
    (List.mem_range.mp hb) can).1

/-- All outer search guards follow from the raw graph. The remaining
membership hypothesis singles out the witness produced by the anchor search. -/
theorem graph_word_survives (g : Graph V A) (light heavy rs : List V) {C : Nat}
    (mem : (rs.length,C) ∈ bins) (hz : cost g rs=0)
    (hM : residualCount g rs ≤ massFloor rs.length C)
    (free : ∀ x ∈ rs, ∀ y ∈ rs, ¬g.rules.requires x y)
    (nd : ((light++heavy)++rs).Nodup)
    (pos : ∀ v ∈ light++heavy, 1 ≤ g.raw v)
    (sorted : ((light++heavy).map g.raw).Pairwise (· ≤ ·))
    (small : ∀ v ∈ light, g.raw v < 8) (high : ∀ v ∈ heavy, 8 ≤ g.raw v)
    (two : ∀ v ∈ light++heavy, number (g.touches v) g.anchors ≤ 2)
    (en : 2^(C+cost g ((light++heavy)++rs)) ≤ tightMass g ((light++heavy)++rs))
    (viol : 2^((light++heavy).length+rs.length) < population (tightMass g ((light++heavy)++rs))*2^C)
    (t : Trace)
    (anchor : t ∈ anchorSearch rs.length C (massFloor rs.length C) (num (light.map g.raw))
      (light.map g.raw).sum (tailBound rs.length C light.length) (light.map g.raw)
      [] 0 0 1 0 (massFloor rs.length C) C) : t ∈ survivors rs.length C := by
  let u := light++heavy
  let ws := light.map g.raw
  let hs := heavy.map g.raw
  have ranks (i) (hi : i < (ws++hs).length) :
      rankBound rs.length C (i+1) ≤ (ws++hs)[i] := by
    simpa only [u,ws,hs,List.map_append] using rank_all g u rs hz hM pos sorted two viol i
      (by simpa only [u,List.map_append] using hi)
  have len : ws.length ≤ 13 := by
    apply Classical.byContradiction
    intro neg
    have bad : 13 < ws.length := by omega
    have index : 13 < (ws++hs).length := by simp; omega
    have cut := Nat.le_trans (rank14 mem) (ranks 13 index)
    rw [List.getElem_append_left bad] at cut
    have ⟨v,hv,hval⟩ := List.mem_map.mp (List.getElem_mem (l:=ws) (n:=13) bad)
    have lt := small v hv
    omega
  have prod := KS.AnchorAdmission.suffix_product_needed g u rs C nd en
  have old := (residualCount_mass g rs hz free).symm ▸ hM
  have reachable : 2^C * den (ws++hs) ≤ massFloor rs.length C * num (ws++hs) := by
    have b := Nat.le_trans prod (Nat.mul_le_mul_right (KS.AnchorAdmission.rawProduct g u) old)
    simpa only [hz,Nat.add_zero,den,num,KS.AnchorAdmission.rawWeight,KS.AnchorAdmission.rawProduct,
      u,ws,hs,List.map_append,List.map_map,Function.comp_def] using b
  apply word_reaches_survivors mem t ws hs len
  · intro w hw; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw; exact small v hv
  · intro w hw; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw; exact high v hv
  · intro w hw; have h : w ∈ u.map g.raw := by simpa only [u,List.map_append] using hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h; exact pos v hv
  · exact (List.pairwise_append.mp (by simpa only [List.map_append] using sorted)).1
  · exact ranks
  · exact reachable
  · intro j hj
    have fit : j+1 ≤ ws.length := by omega
    have test := enough_prefix g u rs hz hM two viol (j+1) (by simp [u,ws] at *; omega)
    simp only [u,List.map_append] at test
    change enoughOnes ((massFloor rs.length C * num ((ws++hs).take (j+1))) <<< (2*(j+1)))
      rs.length (j+1) C = true at test
    rwa [List.take_append_of_le_length fit] at test
  · simpa [ws] using anchor

end KS.GraphWords
