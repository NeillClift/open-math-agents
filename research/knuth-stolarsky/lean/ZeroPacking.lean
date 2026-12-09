import Std

/-!
# Independent sets of a graph covered by edges and three-vertex paths

The proof accepts a supplied covering family. Each independent set is injected
into the product of the three possible edge traces and five possible path
traces. Extra graph edges can only remove traces. A disjoint spanning factor
on r vertices has r = 2e + 3t. Existence of the factor from the isolated-vertex
criterion of Amahashi–Kano is a separate theorem.
-/

namespace KS.ZeroPacking

inductive Block (V : Type) where
  | edge (x y : V)
  | path (x y z : V)

def Block.vertices : Block V → List V
  | .edge x y => [x,y]
  | .path x y z => [x,y,z]

def Block.supported (g : V → V → Prop) : Block V → Prop
  | .edge x y => g x y
  | .path x y z => g x y ∧ g y z

def Independent (g : V → V → Prop) (s : V → Bool) : Prop :=
  ∀ x y, g x y → s x = true → s y = false

def Block.bits (s : V → Bool) (b : Block V) := b.vertices.map s

def Block.localChoices : Block V → List (List Bool)
  | .edge _ _ => [[false,false],[true,false],[false,true]]
  | .path _ _ _ => [[false,false,false],[false,false,true],[false,true,false],
      [true,false,false],[true,false,true]]

theorem Block.bits_allowed (b : Block V) (g : V → V → Prop) (s : V → Bool)
    (hs : Independent g s) (hb : b.supported g) : b.bits s ∈ b.localChoices := by
  cases b with
  | edge x y =>
    have h := hs x y hb
    cases hx : s x <;> cases hy : s y <;> simp_all [bits,vertices,localChoices]
  | path x y z =>
    have h₁ := hs x y hb.1
    have h₂ := hs y z hb.2
    cases hx : s x <;> cases hy : s y <;> cases hz : s z <;>
      simp_all [bits,vertices,localChoices]

def code (bs : List (Block V)) (s : V → Bool) := bs.map (Block.bits s)

def allCodes : List (Block V) → List (List (List Bool))
  | [] => [[]]
  | b :: bs => b.localChoices.flatMap (fun localBits => (allCodes bs).map (List.cons localBits))

theorem code_allowed (bs : List (Block V)) (g : V → V → Prop) (s : V → Bool)
    (hi : Independent g s) (hs : ∀ b ∈ bs, b.supported g) :
    code bs s ∈ allCodes bs := by
  induction bs with
  | nil => simp [code,allCodes]
  | cons b bs ih =>
    apply List.mem_flatMap_of_mem (b.bits_allowed g s hi (hs b (by simp)))
    apply List.mem_map.mpr
    exact ⟨code bs s, ih (fun c hc => hs c (by simp [hc])), rfl⟩

theorem code_injective (bs : List (Block V))
    (covers : ∀ i, ∃ b ∈ bs, i ∈ b.vertices)
    (s t : V → Bool) (same : code bs s = code bs t) : s = t := by
  funext i
  obtain ⟨b,hb,hi⟩ := covers i
  have h := List.map_inj_left.mp same b hb
  exact List.map_inj_left.mp h i hi

def edges : List (Block V) → Nat
  | [] => 0
  | .edge _ _ :: bs => edges bs + 1
  | .path _ _ _ :: bs => edges bs

def paths : List (Block V) → Nat
  | [] => 0
  | .edge _ _ :: bs => paths bs
  | .path _ _ _ :: bs => paths bs + 1

theorem count_codes (bs : List (Block V)) :
    (allCodes bs).length = 3^(edges bs) * 5^(paths bs) := by
  induction bs with
  | nil => simp [allCodes,edges,paths]
  | cons b bs ih =>
    cases b with
    | edge x y =>
      simp [allCodes, Block.localChoices, paths, edges, ih, Nat.pow_succ]
      rw [Nat.mul_right_comm (3^edges bs) 3]
      omega
    | path x y z =>
      simp [allCodes, Block.localChoices, paths, edges, ih, Nat.pow_succ]
      rw [←Nat.mul_assoc]
      omega

/-- The input list can enumerate all independent sets, or only those remaining
after some additional vertices have been forbidden. -/
theorem independent_count (bs : List (Block V)) (g : V → V → Prop)
    (covers : ∀ i, ∃ b ∈ bs, i ∈ b.vertices)
    (supported : ∀ b ∈ bs, b.supported g)
    (sets : List (V → Bool)) (unique : sets.Nodup)
    (independent : ∀ s ∈ sets, Independent g s) :
    sets.length ≤ 3^(edges bs) * 5^(paths bs) := by
  have uniqueCodes : (sets.map (code bs)).Nodup :=
    unique.map (code bs) (fun s t h eq => h (code_injective bs covers s t eq))
  have sub : sets.map (code bs) ⊆ allCodes bs := by
    intro c hc
    obtain ⟨s,hmem,rfl⟩ := List.mem_map.mp hc
    exact code_allowed bs g s (independent s hmem) supported
  simpa [count_codes] using uniqueCodes.length_le_of_subset sub

def H (r : Nat) : Nat :=
  if r % 2 = 0 then 3^(r/2) else 5*3^((r-3)/2)

private theorem H_six (r : Nat) (hr : r ≠ 1) : H (r+6) = H r * 27 := by
  have same : (r+6)%2 = r%2 := by omega
  by_cases even : r%2=0
  · simp only [H,same,even,if_true]
    rw [show (r+6)/2=r/2+3 by omega, Nat.pow_add]
  · simp only [H,same,even,if_false]
    rw [show (r+6-3)/2=(r-3)/2+3 by omega, Nat.pow_add]
    ac_rfl

theorem packing_cap (e t : Nat) : 3^e * 5^t ≤ H (2*e + 3*t) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    match t with
    | 0 =>
      have hm : (2*e)%2=0 := by omega
      have hd : (2*e)/2=e := by omega
      simp [H,hm,hd]
    | 1 =>
      simp [H, Nat.mul_comm]
    | t+2 =>
      have h := ih t (by omega)
      rw [show 2*e + 3*(t+2) = (2*e+3*t)+6 by omega,
          H_six _ (by omega), Nat.pow_add, ←Nat.mul_assoc]
      exact Nat.mul_le_mul h (by decide)

theorem residual_count (r : Nat) (bs : List (Block V)) (g : V → V → Prop)
    (size : r = 2 * edges bs + 3 * paths bs)
    (covers : ∀ i, ∃ b ∈ bs, i ∈ b.vertices) (supported : ∀ b ∈ bs, b.supported g)
    (sets : List (V → Bool)) (unique : sets.Nodup)
    (independent : ∀ s ∈ sets, Independent g s) : sets.length ≤ H r := by
  rw [size]
  exact Nat.le_trans (independent_count bs g covers supported sets unique independent) (packing_cap _ _)

end KS.ZeroPacking
