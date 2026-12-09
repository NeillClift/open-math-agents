import OMAStatements.S_oeis_a003313

/-! A geometric and a structural subproblem for the Knuth--Stolarsky inequality.
A port cover starts with chronological additions. It can extend by a two-port
fork followed by a chronological piece. The predicate below is its ordinary
induction principle, closing under precisely those two constructors.
H1 bounds covered endpoints. H2 says every counterexample would force
a counterexample in this subclass, through the physical four-cut descent. -/
namespace OMA.R_oeis_a003313_R2
open OMA.S_oeis_a003313

def H1 : Prop :=
  let covered (a : ℕ → ℕ) (L o : ℕ) : Prop :=
    let piece (s n u : ℕ) := ∀ j < n, ∃ v ≤ s+j,
      a (s+(j+1)) = a (s+j)+a v ∧ (s ≤ v ∨ (j = 0 ∧ v = u))
    let mark (s n : ℕ) (b : Bool) := b = true → ∃ i, n = i+1 ∧ a (s+n) ≠ 2*a (s+i)
    let back (s n : ℕ) (b : Bool) := s + (if b then n-1 else n)
    ∀ T : ℕ → ℕ → Prop,
      (∀ n b, piece 0 n 0 → mark 0 n b → T n (back 0 n b)) →
      (∀ s o e q d n b, T s o → 0 < e → 2 ≤ q → 0 < d →
        let x := (s+e+1+q+1)+d+1
        let p := 2^e*a s
        let z := p+a o
        (a (x-1) = 2^d*(2^q*p+z) ∧ a x = a (x-1)+z) →
        piece x n (x-1) → mark x n b → T (x+n) (back x n b)) →
      T L o
  ∀ n L a o, IsAdditionChain n L a → covered a L o →
    Nat.log 2 n + Nat.clog 2 (binaryWeight n) ≤ L

def H2 : Prop :=
  let covered (a : ℕ → ℕ) (L o : ℕ) : Prop :=
    let piece (s n u : ℕ) := ∀ j < n, ∃ v ≤ s+j,
      a (s+(j+1)) = a (s+j)+a v ∧ (s ≤ v ∨ (j = 0 ∧ v = u))
    let mark (s n : ℕ) (b : Bool) := b = true → ∃ i, n = i+1 ∧ a (s+n) ≠ 2*a (s+i)
    let back (s n : ℕ) (b : Bool) := s + (if b then n-1 else n)
    ∀ T : ℕ → ℕ → Prop,
      (∀ n b, piece 0 n 0 → mark 0 n b → T n (back 0 n b)) →
      (∀ s o e q d n b, T s o → 0 < e → 2 ≤ q → 0 < d →
        let x := (s+e+1+q+1)+d+1
        let p := 2^e*a s
        let z := p+a o
        (a (x-1) = 2^d*(2^q*p+z) ∧ a x = a (x-1)+z) →
        piece x n (x-1) → mark x n b → T (x+n) (back x n b)) →
      T L o
  ∀ n L a, IsAdditionChain n L a → L < Nat.log 2 n + Nat.clog 2 (binaryWeight n) →
    ∃ m r b o, IsAdditionChain m r b ∧ covered b r o ∧
      r < Nat.log 2 m + Nat.clog 2 (binaryWeight m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a003313.main := by
  intro bound descend n _ L a chain
  by_contra! bad
  obtain ⟨m, r, b, o, hc, cv, bad'⟩ := descend n L a chain bad
  exact (Nat.not_lt_of_ge (bound m r b o hc cv)) bad'

end OMA.R_oeis_a003313_R2
