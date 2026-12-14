import InfinitaryCombinatorics.Forcing.HappyFront

/-!
# Countable families of fronts and master conditions

Pass from a single dense front to a countable trace of it. We require
fronts after all possible stems whose maximum is in one reservoir, since
an arbitrary extension may already have changed the older part of its
stem. The project notion of properness is used with no iteration model.
-/
namespace InfinitaryCombinatorics.Forcing.HappyMathias
open Set SetIdeal

variable {J : SetIdeal ℕ} {D : Set (Condition J)} {x : Set ℕ}

/-- The earlier entries of a stem can lie outside this particular pool. -/
def Marked (D : Set (Condition J)) (x : Set ℕ) : Prop :=
  ∀ t : Finset ℕ, ∀ ht : t.Nonempty, t.max' ht ∈ x → Front D t (after x t)

theorem marked_pool (hh : J.Happy) (hd : DenseInOrder D) (hx : J.Positive x) :
    ∃ y ⊆ x, J.Positive y ∧ Marked D y := by
  obtain ⟨y,hy,hp,f⟩ := hh.fusion hx (fun _ i =>
    fronts_dense hh hd (Finset.range (i+1)).powerset)
  refine ⟨y,hy,hp,?_⟩
  intro t ht m
  let n := t.max' ht
  have hn : (↑({n} : Finset ℕ) : Set ℕ) ⊆ y := by simpa [n] using m
  have hi : n ≤ ({n} : Finset ℕ).sup id := Finset.le_sup (f := id) (Finset.mem_singleton_self _)
  have mem : t ∈ (Finset.range (n+1)).powerset :=
    Finset.mem_powerset.mpr fun i g => Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.le_max' _ _ g))
  refine (f _ hn n hi t mem).thin ?_
  intro j hj
  exact ⟨hj.1,fun i g => by rw [Finset.mem_singleton.mp g]; exact hj.2 _ (t.max'_mem ht)⟩

/-- For each pair of finite strings keep at most one witness from the
dense set. No countability of the forcing is being used. -/
theorem Marked.countable (h : Marked D x) :
    ∃ K ⊆ D, K.Countable ∧ Marked K x := by
  let T := {w : Finset ℕ × Finset ℕ // Covered D (w.1 ∪ w.2) (after (after x w.1) w.2)}
  have ex (w : T) : ∃ d ∈ D, d.val.stem = w.val.1 ∪ w.val.2 ∧
      after (after x w.val.1) w.val.2 ⊆ d.val.pool := w.property
  choose f hD hs hp using ex
  refine ⟨range f,forall_mem_range.mpr hD,countable_range f,?_⟩
  intro t ht m y hy yi
  obtain ⟨r,hr,g⟩ := h t ht m _ hy yi
  let w : T := ⟨(t,r),g⟩
  exact ⟨r,hr,f w,mem_range_self _,hs w,hp w⟩

private theorem select (hh : J.Happy) (D : Set (Condition J)) (p : Condition J) :
    ∃ q : Condition J, ∃ K : Set (Condition J),
      q.val.pool ⊆ p.val.pool ∧ K.Countable ∧ K ⊆ D ∧ (DenseInOrder D → Marked K q.val.pool) := by
  by_cases dense : DenseInOrder D
  · obtain ⟨u,l,up,m⟩ := marked_pool hh dense p.property
    obtain ⟨K,k,c,g⟩ := m.countable
    exact ⟨⟨⟨p.val.stem,u,up.infinite hh.1,fun i hi j hj => p.val.later i hi j (l hj)⟩,up⟩,
      K,l,c,k,fun _ => g⟩
  exact ⟨p,∅,Subset.rfl,countable_empty,empty_subset _,fun h => (dense h).elim⟩

theorem properOnClub (hh : J.Happy) : ProperOnClub (Condition J) := by
  classical
  choose f K hf hc hk hmet using select hh
  refine ⟨_,closedTrace_club (W := fun D p => insert (f D p) (K D p))
    (fun D p => (hc D p).insert _),?_⟩
  intro M E cl p pm
  rcases E.eq_empty_or_nonempty with h | h
  · subst E
    exact ⟨p,le_rfl,fun _ m => (notMem_empty _ m).elim⟩
  haveI := cl.2.1.to_subtype
  haveI := h.to_subtype
  obtain ⟨e,sur⟩ := exists_surjective_nat E
  let d (i) := (e i).val
  let a (n : ℕ) : Condition J := Nat.rec p (fun i u => f (d i) u) n
  have mem (n) : a n ∈ M := by
    induction n with
    | zero => exact pm
    | succ n ih =>
      exact cl.2.2 _ (e n).property _ ih (mem_insert _ _)
  have anti : Antitone (fun n => (a n).val.pool) :=
    antitone_nat_of_succ_le fun n => hf _ _
  obtain ⟨x,xp,pos,diag⟩ := (happy_iff_diagonal hh.1).mp hh _ anti (fun i => (a i).property)
  have xp' : x ⊆ p.val.pool := xp
  let q : Condition J := ⟨⟨p.val.stem,x,pos.infinite hh.1,fun i hi j hj =>
    p.val.later i hi j (xp' hj)⟩,pos⟩
  refine ⟨q,⟨Finset.Subset.refl _,xp',fun _ m n => (n m).elim⟩,?_⟩
  intro D hd dense r l
  obtain ⟨n,hn⟩ := sur ⟨D,hd⟩
  have ed : d n = D := congrArg Subtype.val hn
  let R := K (d n) (a n)
  have mark : Marked R (a (n+1)).val.pool := hmet _ _ (ed.symm ▸ dense)
  obtain ⟨i,hi,ni⟩ := Mathias.above q.val n
  obtain ⟨j,hj,ij⟩ := Mathias.above r.val i
  have tail (u : ℕ) (m : u ∈ r.val.pool) (g : i < u) : u ∈ (a (n+1)).val.pool :=
    anti ni (diag i hi u (l.2.1 m) g)
  let v : Condition J := ⟨Mathias.addPoint r.val j hj,
    r.property.minus (hh.1.finite_small (finite_Iic j))⟩
  have vr : v ≤ r := Mathias.addPoint_le hj
  have ne : v.val.stem.Nonempty := ⟨j,Finset.mem_insert_self _ _⟩
  have eq : v.val.stem.max' ne = j := by
    apply le_antisymm _ (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
    rcases Finset.mem_insert.mp (v.val.stem.max'_mem ne) with a | a
    · exact a.le
    exact (r.val.later _ a _ hj).le
  have hfront : Front R v.val.stem v.val.pool := by
    refine (mark v.val.stem ne (by rw [eq]; exact tail j hj ij)).thin ?_
    intro u m
    have ju : j < u := lt_of_not_ge m.2
    exact ⟨tail _ m.1 (ij.trans ju),fun k g => v.val.later k g u m⟩
  obtain ⟨w,wv,t,m,wt⟩ := hfront.predense (p := v) hh.1 (le_refl v)
  exact ⟨t,⟨ed ▸ (show t ∈ d n from hk _ _ m),
    cl.2.2 _ (e n).property _ (mem n) (Or.inr m)⟩,w,wv.trans vr,wt⟩

end InfinitaryCombinatorics.Forcing.HappyMathias
