import PhysicalAttach

/-! Physical repairs for the exceptional adjacent uses of the skipped input.
All the additions here use their immediate predecessor. The results list
which older boundary values survive for an arbitrary labelled continuation. -/
namespace KS.PhysicalRepairs
open KS.PhysicalBypass

private theorem positive {h top old} (t : Built h top old) : ∀ x∈top::old, 0<x := by
  induction t with
  | start => simp
  | add _ hx _ inc ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl|e
    · omega
    · exact ih _ e

private theorem grow {h top old x} (t : Built h top old) (hx : x∈top::old) :
    Built h (top+x) (top::old) := by
  have pos := positive t x hx
  simpa using Built.add t (List.Mem.head _) hx (show top<top+x by omega)

theorem doubles {h P old} (t : Built h P old) (q : Nat) :
    ∃ more, Built h (2^q*P) more ∧ more.length=old.length+q ∧
      (∀ j≤q, 2^j*P∈(2^q*P)::more) ∧ (∀ x∈P::old, x∈(2^q*P)::more) := by
  induction q with
  | zero => exact ⟨old,by simpa using t,by simp,by simp,by simp⟩
  | succ q ih =>
    obtain ⟨s,hist,sz,known,saved⟩ := ih
    have eq : 2^(q+1)*P=2^q*P+2^q*P := by rw [pow_succ]; ring
    refine ⟨2^q*P::s,eq ▸ grow hist (List.Mem.head _),by simp [sz,Nat.add_assoc],?_,?_⟩
    · intro j lim; rcases eq_or_lt_of_le lim with rfl|lt
      · exact List.Mem.head _
      · exact List.mem_cons_of_mem _ (known _ (by omega))
    · exact fun x hx => List.mem_cons_of_mem _ (saved x hx)

/-- With adjacent uses, recover both Z and V in the available budget.
This also handles a following return to Z. -/
theorem adjacent {h P old u} (t : Built h P old) (known : u∈P::old) {q : Nat} (q1 : 1≤q) :
    let Z := 2^q*P
    let V := Z+2*(P+u)
    ∃ more, Built h V more ∧ more.length=old.length+q+3 ∧ Z∈V::more := by
  obtain ⟨s,d,sz,ds,keep⟩ := doubles t q
  have twice : 2*P∈(2^q*P)::s := by simpa using ds 1 q1
  have us := keep _ known
  obtain ⟨v,b,lv,kept⟩ := append_values d [2*P,u,u] (by simpa using And.intro twice us)
  have eq : 2^q*P+([2*P,u,u] : List Nat).sum=2^q*P+2*(P+u) := by simp; omega
  exact ⟨v,eq ▸ b,by simpa [sz] using lv,eq ▸ kept _ (List.Mem.head _)⟩

/-- If the gate just after the adjacent uses needs T=Z+z, recover the
pair V,Y=V+T at the original length. -/
theorem adjacent_return {h P old u} (t : Built h P old) (known : u∈P::old) (q : Nat) :
    let Z := 2^(q+1)*P
    let z := P+u
    let V := Z+2*z
    ∃ more, Built h (V+(Z+z)) more ∧ more.length=old.length+(q+1)+4 ∧
      V∈(V+(Z+z))::more := by
  let D := 2^q*P
  obtain ⟨s,d,sz,_,keep⟩ := doubles t q
  obtain ⟨es,b,len,hold⟩ := append_values d [P,u] (by simpa using And.intro (keep _ (List.Mem.head _)) (keep _ known))
  let E := D+P+u
  have eqE : D+([P,u] : List Nat).sum=E := by simp [E,Nat.add_assoc]
  have eBuilt : Built h E es := eqE ▸ b
  have dMem : D∈E::es := eqE ▸ hold _ (List.Mem.head _)
  have vBuilt := grow eBuilt (List.Mem.head _)
  have wBuilt := grow vBuilt (List.mem_cons_of_mem _ (List.Mem.head (a:=E) es))
  have yBuilt := grow wBuilt (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ dMem))
  have eqV : E+E=2^(q+1)*P+2*(P+u) := by simp [E,D,pow_succ]; ring
  have eqY : E+E+E+D=(2^(q+1)*P+2*(P+u))+(2^(q+1)*P+(P+u)) := by simp [E,D,pow_succ]; ring
  refine ⟨_,eqY ▸ yBuilt,?_,?_⟩
  · simp at len ⊢; omega
  · simp [←eqV]

/-- One intervening ordinary jump W=T+Z gives V=2T. The first repair
saves one gate when only V is needed. If the next gate returns to W,
the second repair retains V and that next value at the original cost. -/
theorem single_jump {h P old u} (t : Built h P old) (known : u∈P::old) (q : Nat) :
    let Z := 2^q*P
    let T := Z+(P+u)
    let V := 2*T
    (∃ more, Built h V more ∧ more.length=old.length+q+3) ∧
    (∃ more, Built h (V+(T+Z)) more ∧ more.length=old.length+q+5 ∧ V∈(V+(T+Z))::more) := by
  let Z := 2^q*P
  obtain ⟨s,d,sz,_,keep⟩ := doubles t q
  obtain ⟨ts,b,len,hold⟩ := append_values d [P,u] (by simpa using And.intro (keep _ (List.Mem.head _)) (keep _ known))
  let T := Z+(P+u)
  have eq : Z+([P,u] : List Nat).sum=T := by simp [T,Z]
  have tb : Built h T ts := eq ▸ b
  have zMem : Z∈T::ts := eq ▸ hold _ (List.Mem.head _)
  have vb := grow tb (List.Mem.head _)
  have wb := grow vb (List.mem_cons_of_mem _ (List.Mem.head (a:=T) ts))
  have yb := grow wb (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ zMem))
  have ev : T+T=2*T := by omega
  have ey : T+T+T+Z=2*T+(T+Z) := by omega
  refine ⟨⟨_,ev ▸ vb,?_⟩,⟨_,ey ▸ yb,?_,?_⟩⟩
  · simp at len ⊢; omega
  · simp at len ⊢; omega
  · change 2*T ∈ _ :: _ :: (T+T) :: _
    rw [←ev]; simp

/-- If there is only one doubling to Z, forming z+p then adding p
preserves z and T=2p+z while making the entire fork entrance chronological. -/
theorem short_entrance {h P old u} (b : Built h P old) (mem : u∈P::old) :
    let z := P+u
    ∃ vals, Built h (2*P+z) vals ∧ vals.length=old.length+3 ∧ z∈(2*P+z)::vals := by
  have z := grow b mem
  have t := grow z (List.mem_cons_of_mem _ (List.Mem.head _))
  have v := grow t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.Mem.head _)))
  have eq : P+u+P+P=2*P+(P+u) := by omega
  exact ⟨_,eq ▸ v,by simp,by simp⟩

end KS.PhysicalRepairs
