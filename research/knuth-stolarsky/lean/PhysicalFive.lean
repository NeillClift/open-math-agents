import PhysicalSurplus

/-! At a five-occurrence cut in the high binade, a nested pair of later
injections has a single physical replay. Its cost pays for the one additional
gate, even when the remaining third term is below the reference binade. -/
namespace KS.PhysicalFive
open KS.Crossings KS.PhysicalCrossingBounds KS.PhysicalObstruction KS.PhysicalSix KS.Propagation
noncomputable section
open Classical

theorem no_full {L h i} {q : Program L h} (ob : Obstruction L h q i) {e : Edge}
    (he : e∈cutSet q.p (i+1) L) (et : i<e.1) : ¬Full q.p i L e := by
  rcases e with ⟨t,b⟩
  intro full
  have bound := (frontier_crosses q.p (i+1) L (List.mem_toFinset.mp he)).2
  obtain ⟨k,old,built,less,same⟩ := KS.PhysicalSurplus.surplus q.a q.p b q.start q.increasing q.gate
    ob.skip et bound ob.laterStar full
  obtain ⟨v,p,one,strict,fin,steps,num,_⟩ := built.realize
  rw [same] at fin steps num
  exact ob.fewer k (q.count ▸ less) ⟨⟨v,p,one,strict,steps,num,fin ▸ q.bad⟩⟩

theorem reaches_through {L h i u} {q : Program L h}
    (chron : ∀ j, i<j → j<u → (q.p j false).val=j ∨ (q.p j true).val=j)
    {s : Nat} (late : i<s) (j : Nat) (after : s≤j) (end_ : j≤u) : 0<paths q.p s j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases eq : s=j+1
    · simp [paths,eq]
    · have earlier := ih (by omega) (by omega)
      rw [paths,if_neg eq]
      rcases chron j (by omega) (by omega) with f|t
      · rw [f]; omega
      · rw [t]; omega

structure FiveInputs {L h} (q : Program L h) (i : Nat) : Prop where
  atGate : i<L
  skip : Hole q.p i
  shorter : Shorter L
  live : ∀ j, 0<j → j≤L → 0<paths q.p j L
  high : ∀ m∈cutSet q.p (i+1) L, 2^((contribution q.p q.a L m).log2+3)≤q.a L
  route : OneInlet q.p (i+1) L
  noFull : ∀ e∈cutSet q.p (i+1) L, i<e.1 → ¬Full q.p i L e
  reaches : ∀ e∈cutSet q.p (i+1) L, ∀ f∈cutSet q.p (i+1) L,
    i<e.1 → e.1<f.1 → 0<paths q.p (e.1+1) (f.1+1)

/-- The five-crossing nested-pair estimate needs chronological reach
between the crossing heads. Later vertices may have arbitrary parent slots. -/
theorem increasing_sources_of_cut {L h i} {q : Program L h} (ob : FiveInputs q i)
    (card : (cutSet q.p (i+1) L).card=5) {e f : Edge}
    (he : e∈cutSet q.p (i+1) L) (hf : f∈cutSet q.p (i+1) L) (late : i<e.1)
    (order : e.1<f.1) : source q.p e < source q.p f := by
  by_contra! nested
  let S := cutSet q.p (i+1) L
  let Y := contribution q.p q.a L
  let G := q.a (i+1)*paths q.p (i+1) L
  let H := i+tally (inner q.p (i+1)) L
  let D := 2^H
  let x : Edge := (i,false)
  let y : Edge := (i,true)
  have hx (b : Bool) : (i,b)∈S := by
    apply List.mem_toFinset.mpr
    apply List.count_pos_iff.mp
    rw [occurrence_count q.p (i+1) (i,b) ⟨(q.p i b).isLt,le_rfl⟩ L]
    exact ob.live _ (Nat.zero_lt_succ _) ob.atGate
  have hy : y∈S.erase x := Finset.mem_erase.mpr ⟨by simp [x,y],hx _⟩
  obtain ⟨m,hm,top⟩ := Finset.exists_max_image S Y ⟨_,hx false⟩
  let M := Y m
  let K := 2^M.log2
  have ml : M<2*K := by
    by_cases z : M=0
    · simp [K,z]
    · have v := (Nat.log2_lt z).mp (Nat.lt_succ_self _); rw [pow_succ] at v; dsimp [K]; omega
  have small (b : Edge) (mem : b∈S) : Y b<2*K := (top b mem).trans_lt ml
  have size : 8*K≤q.a L := by
    have z := ob.high m hm
    simpa [K,M,Y,Nat.pow_add,Nat.mul_comm] using z
  let R := (S.erase x).erase y
  have er {b : Edge} (l : i<b.1) (s : b∈S) : b∈R := by
    apply Finset.mem_erase.mpr; refine ⟨fun eq => ?_,?_⟩
    · subst b; exact (Nat.lt_irrefl _ l)
    · exact Finset.mem_erase.mpr ⟨fun eq => by subst b; exact Nat.lt_irrefl _ l,s⟩
  have em := er late he
  have fm : f∈R.erase e := Finset.mem_erase.mpr ⟨fun eq => by subst f; omega,er (late.trans order) hf⟩
  have one : ((R.erase e).erase f).card=1 := by
    rw [Finset.card_erase_of_mem fm,Finset.card_erase_of_mem em]
    simp [R,Finset.card_erase_of_mem hy,Finset.card_erase_of_mem (hx false),x,show S.card=5 from card]
  obtain ⟨z,zonly⟩ := Finset.card_eq_one.mp one
  have zr : z∈R := by
    have m' : z∈(R.erase e).erase f := by simp [zonly]
    exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase m')
  have zs : z∈S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase zr)
  have zl : i<z.1 := by
    have lb := (frontier_crosses q.p (i+1) L (List.mem_toFinset.mp zs)).1.2
    by_contra! notLater
    obtain ⟨t,b⟩ := z
    have eq : t=i := by change i+1≤t+1 at lb; change t≤i at notLater; omega
    subst t
    cases b with
    | false => exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase zr)).1 rfl
    | true => exact (Finset.mem_erase.mp zr).1 rfl
  have site := labelled_site q.a q.p L q.start q.gate
  have qeq := cut_equation q.p q.a L (i+1) q.gate (Nat.zero_lt_succ _) ob.atGate
  have eq : q.a L=∑ b∈S,Y b := by simpa only [S,cutSet,Y,contribution,Nat.mul_comm] using qeq
  have joined : Y x+Y y=G := by simp only [Y,x,y,G,contribution,source,←Nat.add_mul,q.gate i ob.atGate]
  have total : q.a L=G+(Y e+Y f)+Y z := by
    have a := Finset.add_sum_erase S Y (hx false)
    have b := Finset.add_sum_erase (S.erase x) Y hy
    have c := Finset.add_sum_erase R Y em
    have d := Finset.add_sum_erase (R.erase e) Y fm
    rw [zonly,Finset.sum_singleton] at d
    rw [eq,←a,←b,←Nat.add_assoc,joined,←c,←d]; omega
  have room : H+4≤L := by
    have charge := crossing_charge q.p (Nat.zero_lt_succ i) ob.route
    rw [if_pos (show i+1≤L from ob.atGate)] at charge
    change (allCross q.p (i+1) L).length+tally (inner q.p (i+1)) L+min i L≤L+1 at charge
    rw [min_eq_left ob.atGate.le] at charge
    have within : S ⊆ (allCross q.p (i+1) L).toFinset := by
      intro g hg
      obtain ⟨cr,toL⟩ := frontier_crosses q.p (i+1) L (List.mem_toFinset.mp hg)
      exact List.mem_toFinset.mpr (in_allCross q.p cr toL)
    have c := (Finset.card_le_card within).trans (List.toFinset_card_le _)
    change S.card=5 at card
    dsimp [H]; omega
  have relative (b : Edge) (mem : b∈S) (past : i<b.1) : source q.p b+tally (active q.p (b.1+1)) L<H := by
    have cr := (frontier_crosses q.p (i+1) L (List.mem_toFinset.mp mem)).1
    have part := tally_partition q.p cr.2 L
    have no := ob.noFull _ mem past
    simp only [Full,not_and_or] at no
    have before := cr.1; dsimp [H]; omega
  have shift (n : Nat) (ge : K≤n) : M.log2≤n.log2 :=
    (Nat.le_log2 (by have := Nat.two_pow_pos M.log2; dsimp [K] at ge; omega)).mpr ge
  have shift2 (n : Nat) (ge : 2*K≤n) : M.log2+1≤n.log2 := by
    apply (Nat.le_log2 (by have := Nat.two_pow_pos M.log2; dsimp [K] at ge; omega)).mpr
    rw [pow_succ]; dsimp [K] at ge; omega
  have es := small _ he; have fs := small _ hf; have zz := small _ zs
  have gl : G<4*K := by have v := small _ (hx false); have u := small _ (hx true); change Y x<2*K at v; change Y y<2*K at u; omega
  have headHalf : 2*(population G*K)≤D := by
    obtain ⟨k,hk,v,ok⟩ := grouped_length q.a q.p site q.gate ob.atGate ob.skip (ob.live _ (by omega) ob.atGate)
    have part := tally_partition q.p (r:=i+1) (t:=i+1) le_rfl L
    have gain := shift2 G (by omega)
    exact half_of_replay ok ob.shorter (by dsimp [H] at room; omega) (by dsimp [H]; omega)
  have zcap : population (Y z)*K≤D := term_cap q.a q.p site ob.shorter
    (fun j k le _ => q.increasing.monotone le) q.gate (by omega) ob.atGate (by change H<L; omega) zs hm
  have zzHalf (large : K≤Y z) : 2*(population (Y z)*K)≤D := by
    have cr := frontier_crosses q.p (i+1) L (List.mem_toFinset.mp zs)
    obtain ⟨k,hk,v,ok⟩ := term_construction q.a q.p site (cr.1.1.le.trans (cr.1.2.trans cr.2))
      (Nat.zero_lt_succ z.1) (ob.live _ (by omega) cr.2)
    have gain := shift _ large
    change k≤source q.p z+tally (active q.p (z.1+1)) L at hk
    change KS.Endpoint.SiteChain (Y z) k v at ok
    have cost := relative z zs zl
    exact half_of_replay ok ob.shorter (by omega) (by omega)
  have ec := frontier_crosses q.p (i+1) L (List.mem_toFinset.mp he)
  have fc := frontier_crosses q.p (i+1) L (List.mem_toFinset.mp hf)
  have zero := paths_before q.p (e.1+1) (source q.p f) (by have z := fc.1.1; omega)
  have inact : active q.p (e.1+1) f.1=false := by
    rcases f with ⟨t,b⟩
    cases b <;> simp only [source] at zero <;> simp [active,zero]
  obtain ⟨k,hk,v,ok⟩ := paired_construction q.a q.p site (ec.1.1.le.trans (ec.1.2.trans ec.2))
    nested (Nat.zero_lt_succ e.1) (Nat.succ_lt_succ order) (ob.reaches e he f hf late order)
    inact (ob.live _ (by omega) ec.2)
  let pair := Y e+Y f
  change KS.Endpoint.SiteChain pair k v at ok
  change k≤source q.p e+tally (active q.p (e.1+1)) L+1 at hk
  have less := relative e he late
  have bh : k≤H := by omega
  have bins : K≤pair := by dsimp [pair]; omega
  have pc : population pair*K≤D := by
    have gain := shift _ bins
    have c := half_of_replay (h:=H+1) ok ob.shorter (by omega) (by omega : k+1+M.log2≤H+1+pair.log2)
    rw [pow_succ] at c; change 2*(population pair*K)≤D*2 at c; omega
  have pcHalf (ge : 2*K≤pair) : 2*(population pair*K)≤D := by
    have gain := shift2 _ ge
    exact half_of_replay ok ob.shorter (by omega) (by omega)
  have capped : population (q.a L)*K≤2*D := by
    have pop : population (q.a L) ≤ population G+population pair+population (Y z) := by
      rw [total]; exact (population_add_le _ _).trans (Nat.add_le_add_right (population_add_le _ _) _)
    have pp := Nat.mul_le_mul_right K pop
    simp only [Nat.add_mul] at pp
    by_cases highZ : K≤Y z
    · have := zzHalf highZ; omega
    · have large : 2*K≤pair := by dsimp [pair]; omega
      have := pcHalf large; omega
  have caplog : (q.a L).log2≤M.log2+3 := by
    have lt : q.a L<2^(M.log2+4) := by rw [Nat.pow_add]; change q.a L<K*16; omega
    have := (Nat.log2_lt (by have := (KS.Endpoint.entry_bounds site L le_rfl).1; omega : q.a L≠0)).mpr lt; omega
  have fin : population (q.a L)*2^(q.a L).log2≤2^L := calc
    _ ≤ population (q.a L)*2^(M.log2+3) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) caplog)
    _ = (population (q.a L)*K)*8 := by rw [Nat.pow_add]; exact (Nat.mul_assoc _ _ _).symm
    _ ≤ (2*D)*8 := Nat.mul_le_mul_right _ capped
    _ = 2^(H+4) := by rw [Nat.pow_add]; change 2*2^H*8=2^H*16; omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) room
  have logL : (q.a L).log2≤L := by
    have sz := (KS.Endpoint.entry_bounds site L le_rfl).2
    have lt : q.a L<2^(L+1) := by rw [pow_succ]; have := Nat.two_pow_pos L; omega
    have := (Nat.log2_lt (by have := (KS.Endpoint.entry_bounds site L le_rfl).1; omega : q.a L≠0)).mpr lt; omega
  apply Nat.not_lt_of_ge _ q.bad
  apply (KS.Endpoint.logarithmic_iff site).mpr
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (q.a L).log2)
  rwa [←Nat.pow_add,Nat.sub_add_cancel logL]

/-- In a least counterexample the sources of the three later crossings
of the last hole, read chronologically, must be strictly increasing. -/
theorem increasing_sources {L h i} {q : Program L h} (ob : Obstruction L h q i)
    (card : (cutSet q.p (i+1) L).card=5) {e f : Edge}
    (he : e∈cutSet q.p (i+1) L) (hf : f∈cutSet q.p (i+1) L) (late : i<e.1)
    (order : e.1<f.1) : source q.p e < source q.p f := by
  apply increasing_sources_of_cut (q:=q) (i:=i) ?_ card he hf late order
  refine ⟨ob.atGate,ob.skip,ob.shorter,ob.live,?_,?_,fun _ h l => no_full ob h l,?_⟩
  · intro m hm; simpa [card] using ob.high m hm
  · intro j ij jl
    rcases ob.laterStar j (by omega) jl with l|r
    · exact .inl (by omega)
    · exact .inr (by omega)
  · intro e _ f mf ie ef
    exact reaches_through ob.laterStar (by omega) _ (by omega)
      (frontier_crosses q.p (i+1) L (List.mem_toFinset.mp mf)).2

end
end KS.PhysicalFive
