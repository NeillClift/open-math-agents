import Roles
import Propagation

/-!
# Residual independent sets as rows of blocked positive positions

Fix a residual independent set. Its only effect on the light positives is
the bit mask of those it blocks. The empty residual choice always supplies a
zero mask. This over-enumerates the possible residual graphs. At the packing
maximum on five or six residual vertices one extra condition is needed:
blocking a single positive removes either zero or at least three rows.
-/
namespace KS.Layouts
open KS.Marked
open KS.Propagation (population)

structure Term where
  used : Nat
  anchors : Nat
  raw : Nat

def packing (r : Nat) : Nat := if r%2 == 0 then 3^(r/2) else 5*3^((r-3)/2)

/-- Number of residual choices compatible with a selected positive subset. -/
def allowed (rows : List Nat) (selected : Nat) : Nat :=
  (rows.filter (fun row => row &&& selected == 0)).length

def value (rows : List Nat) (e : Nat) (terms : List Term) : Nat :=
  (terms.map (fun t => allowed rows t.used <<< (e-t.raw-population t.anchors))).sum

def factor (ls : List (Nat × Nat)) : Nat × Nat :=
  ls.foldr (fun (w,b) (u,v) => ((2^(w+b)+1)*u, 2^(w+b)*v)) (51,50)

/-- Check the arithmetic alternatives at a prefix and recursively consider
every legal choice of old anchor incidences and positive clashes. Numerators
have denominator 2^(W+D), with W the accumulated raw weight and D the number
of distinct anchors touched. -/
def verdict (rows : List Nat) (r c depth W D : Nat) (terms : List Term)
    (ls : List (Nat × Nat)) : Option Bool :=
    let e := W+D
    let num := value rows e terms
    let threshold := 2^(e+c)
    if num ≥ threshold then
      some (!ls.isEmpty || decide ((population num <<< c) ≤ 2^(r+depth)))
    else if 6 ≤ e+c && ((e+c) <<< c) ≤ 2^(r+depth+1) then some true
    else if num*(factor ls).1 < threshold*(factor ls).2 then some true
    else none

def tree (rows : List Nat) (r c depth W D : Nat) (terms : List Term) :
    List (Nat × Nat) → Bool
  | [] => (verdict rows r c depth W D terms []).getD false
  | (w,b)::later =>
    match verdict rows r c depth W D terms ((w,b)::later) with
    | some x => x
    | none =>
        (List.range (2^D)).all fun shared =>
          if population shared + b > 2 then true else
          let anchors := (((2^b-1) <<< D) ||| shared)
          (List.range (2^depth)).all fun clashes =>
            let extra := (terms.filter (fun t => (t.used &&& clashes) == 0)).map fun t =>
              { used := t.used ||| (1 <<< depth), anchors := t.anchors ||| anchors, raw := t.raw+w }
            tree rows r c (depth+1) (W+w) (D+b) (terms++extra) later

def extremal (r m : Nat) : Bool := (r == 5 && m == 15) || (r == 6 && m == 27)

def extremalOK (t : Trace) (rows : List Nat) : Bool :=
  !extremal t.residual rows.length || (List.range t.light.length).all fun i =>
    let hits := rows.length - allowed rows (1 <<< i)
    hits == 0 || decide (3 ≤ hits)

def rowCase (t : Trace) (extra : List Nat) : Bool :=
  let rows := 0 :: extra
  !extremalOK t rows || tree rows t.residual t.binade 0 0 0 [⟨0,0,0⟩] t.light

/-- All nondecreasing words with the specified length and entries in [lo,hi). -/
def words (hi lo : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (List.range (hi-lo)).flatMap fun k =>
      (words hi (lo+k) n).map (fun xs => (lo+k)::xs)

/-- A graph's nonempty residual choices give exactly such a word after its
blocked masks are sorted; repeated masks count distinct independent sets. -/
theorem mem_words {xs : List Nat} {lo hi n : Nat} :
    xs ∈ words hi lo n ↔ xs.length = n ∧ xs.Pairwise (· ≤ ·) ∧
      ∀ x ∈ xs, lo ≤ x ∧ x < hi := by
  induction n generalizing xs lo with
  | zero => cases xs <;> simp [words]
  | succ n ih =>
    cases xs with
    | nil => simp [words]
    | cons a rest =>
      simp only [words, List.mem_flatMap, List.mem_range, List.mem_map,
        List.cons.injEq, List.length_cons, Nat.succ.injEq, List.pairwise_cons,
        List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨k,hk,b,hb,eq,rfl⟩
        obtain ⟨hl,hs,hr⟩ := ih.mp hb
        subst a
        exact ⟨hl,⟨fun x hx => (hr x hx).1, hs⟩,⟨by omega,by omega⟩,
          fun x hx => ⟨by have := (hr x hx).1; omega,(hr x hx).2⟩⟩
      · rintro ⟨hn,⟨ha,hs⟩,⟨hlo,hhi⟩,hr⟩
        refine ⟨a-lo,by omega,rest,ih.mpr ⟨hn,hs,?_⟩,by omega,rfl⟩
        intro x hx
        exact ⟨by have := ha x hx; omega,(hr x hx).2⟩

def traceCheck (t : Trace) : Bool :=
  let maximum := min (packing t.residual) (2^t.binade-1)
  (List.range maximum).all (fun n =>
    (words (2^t.light.length) 0 n).all (rowCase t))

theorem eligible_tree {t : Trace} (check : traceCheck t = true)
    {xs : List Nat} (size : xs.length < min (packing t.residual) (2^t.binade-1))
    (sorted : xs.Pairwise (· ≤ ·)) (masks : ∀ x ∈ xs, x < 2^t.light.length)
    (special : extremalOK t (0::xs) = true) :
    tree (0::xs) t.residual t.binade 0 0 0 [⟨0,0,0⟩] t.light = true := by
  have h := List.all_eq_true.mp check xs.length (List.mem_range.mpr size)
  have hmem : xs ∈ words (2^t.light.length) 0 xs.length :=
    mem_words.mpr ⟨rfl,sorted,fun x hx => ⟨Nat.zero_le _,masks x hx⟩⟩
  simpa [rowCase,special] using List.all_eq_true.mp h xs hmem

/-- Independent subsets of a labelled spanning factor, before adding any
extra residual edges. The masks for the five- and six-vertex factors are
K2+P3, three K2s, and two P3s. -/
def factorSets (r : Nat) (edges : List Nat) : List Nat :=
  (List.range (2^r)).filter fun s => edges.all (fun e => s &&& e != e)

def robust (r : Nat) (sets : List Nat) : Bool :=
  (List.range (2^r)).all fun blocked =>
    let hits := sets.length - allowed sets blocked
    hits == 0 || decide (3 ≤ hits)

theorem maximal_factors :
    (factorSets 5 [3,12,24]).length = 15 ∧ robust 5 (factorSets 5 [3,12,24]) = true ∧
    (factorSets 6 [3,12,48]).length = 27 ∧ robust 6 (factorSets 6 [3,12,48]) = true ∧
    (factorSets 6 [3,6,24,48]).length = 25 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem all_traces_checked : traces.all traceCheck = true := by decide +kernel

theorem all_eligible_trees {t : Trace} (ht : t ∈ traces)
    {xs : List Nat} (size : xs.length < min (packing t.residual) (2^t.binade-1))
    (sorted : xs.Pairwise (· ≤ ·)) (masks : ∀ x ∈ xs, x < 2^t.light.length)
    (special : extremalOK t (0::xs) = true) :
    tree (0::xs) t.residual t.binade 0 0 0 [⟨0,0,0⟩] t.light = true :=
  eligible_tree (List.all_eq_true.mp all_traces_checked t ht) size sorted masks special

end KS.Layouts
