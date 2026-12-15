import InfinitaryCombinatorics.Forcing.MadMathiasAnalytic
import InfinitaryCombinatorics.Forcing.Cohen

/-!
# The Cohen presentation of a countably based Mathias order

Chodounský–Guzmán–Hrušák, arXiv:1501.02400, Corollary 22.
We prove equivalence of the actual Boolean completions, not just a
countability test. Two binary trees decide the corresponding terms
of two enumerated dense families. Matching their nodes gives the
comparison; compatibility of nodes is what matters, not equality of
the conditions under their respective completion maps.
-/

namespace InfinitaryCombinatorics.Forcing.MadMathias

open Set

section Comparison

variable {B C : Type} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]

private structure Levels (B : Type) [CompleteBooleanAlgebra B] where
  node : List Bool → B
  dense : DenseBasis (range node)
  down : ∀ i s, node (i :: s) ≤ node s
  apart : ∀ s, node (true :: s) ⊓ node (false :: s) = ⊥

private theorem makeLevels [Nontrivial B] (d : ℕ → B)
    (dense : ∀ b : B, b ≠ ⊥ → ∃ n, d n ≠ ⊥ ∧ d n ≤ b)
    (split : ∀ b : B, b ≠ ⊥ → ∃ c : B, b ⊓ c ≠ ⊥ ∧ b ⊓ cᶜ ≠ ⊥) :
    Nonempty (Levels B) := by
  classical
  have test (b : B) (n : ℕ) :
      ∃ c : B, b ≠ ⊥ → (b ⊓ c ≠ ⊥ ∧ b ⊓ cᶜ ≠ ⊥) ∧
        (b ⊓ d n ≠ ⊥ → b ⊓ c ≤ d n) := by
    by_cases h : b = ⊥
    · exact ⟨⊥,fun k => (k h).elim⟩
    obtain ⟨c,hc⟩ := split b h
    by_cases he : b ⊓ d n = ⊥
    · exact ⟨c,fun _ => ⟨hc,fun k => (k he).elim⟩⟩
    by_cases hf : b ⊓ (d n)ᶜ = ⊥
    · exact ⟨c,fun _ => ⟨hc,fun _ =>
        inf_le_left.trans (disjoint_compl_right_iff.mp (disjoint_iff.mpr hf))⟩⟩
    exact ⟨d n,fun _ => ⟨⟨he,hf⟩,fun _ => inf_le_right⟩⟩
  choose c hc using test
  let p := List.rec (motive := fun _ : List Bool => B) ⊤ fun i s b =>
    b ⊓ (if i then c b s.length else (c b s.length)ᶜ)
  have left (s) : p (true :: s) = p s ⊓ c (p s) s.length := rfl
  have right (s) : p (false :: s) = p s ⊓ (c (p s) s.length)ᶜ := rfl
  have cover (s) : p (true :: s) ⊔ p (false :: s) = p s := by
    rw [left,right,sup_inf_inf_compl]
  have apart (s) : p (true :: s) ⊓ p (false :: s) = ⊥ := by
    rw [left,right]
    exact bot_unique ((inf_le_inf inf_le_right inf_le_right).trans_eq inf_compl_eq_bot)
  have pos (s : List Bool) : p s ≠ ⊥ := by
    induction s with
    | nil => exact top_ne_bot
    | cons i s ih =>
      cases i
      · exact (hc _ _ ih).1.2
      exact (hc _ _ ih).1.1
  refine ⟨⟨p,⟨forall_mem_range.mpr pos,?_⟩,fun i s => ?_,apart⟩⟩
  · intro b hb
    obtain ⟨n,hn,le⟩ := dense b hb
    have hit (m : ℕ) : ∃ s, List.length s = m ∧ p s ⊓ d n ≠ ⊥ := by
      induction m with
      | zero => exact ⟨[],rfl,by change ⊤ ⊓ d n ≠ ⊥;simpa using hn⟩
      | succ m ih =>
        obtain ⟨s,e,h⟩ := ih
        by_cases ht : p (true :: s) ⊓ d n = ⊥
        · refine ⟨false :: s,by simp [e],fun hf => h ?_⟩
          rw [← cover s,inf_sup_right,ht,hf,bot_sup_eq]
        exact ⟨true :: s,by simp [e],ht⟩
    obtain ⟨s,rfl,h⟩ := hit n
    exact ⟨_,mem_range_self (true :: s),((hc _ _ (pos s)).2 h).trans le⟩
  · cases i <;> exact inf_le_left

private theorem same_level (p : Levels B) (s t : List Bool)
    (len : s.length = t.length) (hit : p.node s ⊓ p.node t ≠ ⊥) : s = t := by
  induction s generalizing t with
  | nil => simpa using len.symm
  | cons i s ih =>
    cases t with
    | nil => simp at len
    | cons j t =>
      have pos : p.node s ⊓ p.node t ≠ ⊥ := fun h =>
        hit (bot_unique ((inf_le_inf (p.down i s) (p.down j t)).trans_eq h))
      have eq := ih t (by simpa using len) pos
      subst t
      cases i <;> cases j
      · rfl
      · exact (hit ((inf_comm _ _).trans (p.apart s))).elim
      · exact (hit (p.apart s)).elim
      · rfl

private theorem transfer_le (p : Levels B) (q : Levels C) (s t : List Bool)
    (len : t.length ≤ s.length) (hit : p.node s ⊓ p.node t ≠ ⊥) :
    q.node s ≤ q.node t := by
  induction s with
  | nil =>
    have e := same_level p [] t (le_antisymm (Nat.zero_le _) len) hit
    exact (congrArg q.node e).le
  | cons i s ih =>
    rcases len.eq_or_lt with eq|lt
    · exact (congrArg q.node (same_level p _ _ eq.symm hit)).le
    apply (q.down i s).trans
    exact ih (Nat.le_of_lt_succ lt) (fun h =>
      hit (bot_unique ((inf_le_inf_right _ (p.down i s)).trans_eq h)))

private theorem transfer_compatible (p : Levels B) (q : Levels C) (s t : List Bool)
    (hit : p.node s ⊓ p.node t ≠ ⊥) : q.node s ⊓ q.node t ≠ ⊥ := by
  rcases le_total t.length s.length with l|l
  · rw [inf_eq_left.mpr (transfer_le p q s t l hit)]
    exact q.dense.1 _ (mem_range_self _)
  rw [inf_eq_right.mpr (transfer_le p q t s l (by rwa [inf_comm]))]
  exact q.dense.1 _ (mem_range_self _)

private noncomputable def matchNodes (p : Levels B) (q : Levels C) (x : B) : C :=
  ⨆ s : {s // p.node s ≤ x}, q.node s.val

private theorem read_node (p : Levels B) (q : Levels C) (s : List Bool) (x : B) :
    q.node s ≤ matchNodes p q x ↔ p.node s ≤ x := by
  refine ⟨fun le => ?_,fun h => le_iSup_of_le (⟨s,h⟩ : {s // p.node s ≤ x}) le_rfl⟩
  rw [← disjoint_compl_right_iff,disjoint_iff]
  by_contra ne
  obtain ⟨_,⟨r,rfl⟩,hr⟩ := p.dense.2 _ ne
  have meet : p.node r ⊓ p.node s ≠ ⊥ := by
    rw [inf_eq_left.mpr (hr.trans inf_le_left)]
    exact p.dense.1 _ (mem_range_self _)
  have both := transfer_compatible p q _ _ meet
  obtain ⟨t,ht⟩ := compatible_piece (v := fun t : {t // p.node t ≤ x} => q.node t.val)
    both (inf_le_right.trans le)
  have overlap : q.node r ⊓ q.node t.val ≠ ⊥ := fun h =>
    ht (bot_unique ((inf_le_inf_right _ inf_le_left).trans_eq h))
  exact transfer_compatible q p _ _ overlap
    (bot_unique ((inf_le_inf (hr.trans inf_le_right) t.property).trans_eq (by rw [inf_comm,inf_compl_eq_bot])))

private theorem via_levels (p : Levels B) (q : Levels C) {x y : B} :
    matchNodes p q x ≤ matchNodes p q y ↔ x ≤ y := by
  constructor
  · intro h
    rw [← disjoint_compl_right_iff,disjoint_iff]
    by_contra ne
    obtain ⟨_,⟨s,rfl⟩,l⟩ := p.dense.2 _ ne
    have l' := (read_node p q s y).mp (((read_node p q s x).mpr
      (l.trans inf_le_left)).trans h)
    exact p.dense.1 _ (mem_range_self s)
      (bot_unique ((le_inf l' (l.trans inf_le_right)).trans_eq inf_compl_eq_bot))
  exact fun h => iSup_le fun s => (read_node p q _ _).mpr (s.property.trans h)

private theorem matching_inverse (p : Levels B) (q : Levels C) (x : B) :
    matchNodes q p (matchNodes p q x) = x := by
  apply le_antisymm
  · exact iSup_le fun s => (read_node p q _ _).mp s.property
  apply (via_levels p q).mp
  exact iSup_le fun s => (read_node p q _ _).mpr
    ((read_node q p _ _).mpr ((read_node p q _ _).mpr s.property))

private theorem comparison (p : Levels B) (q : Levels C) : Nonempty (B ≃o C) :=
  ⟨{ toFun := matchNodes p q, invFun := matchNodes q p,
     left_inv := matching_inverse p q, right_inv := matching_inverse q p,
     map_rel_iff' := via_levels p q }⟩

end Comparison

private theorem levels_of_conditions {P : Type} [Preorder P] [Nonempty P]
    (d : ℕ → P) (dense : ∀ p, ∃ n, d n ≤ p)
    (split : ∀ p : P, ∃ a ≤ p, ∃ b ≤ p, ¬ Compatible a b) :
    Nonempty (Levels (Completion P)) := by
  apply makeLevels (fun n => cone (d n))
  · intro b hb
    obtain ⟨_,⟨p,rfl⟩,hp⟩ := cone_dense.2 b hb
    obtain ⟨n,h⟩ := dense p
    exact ⟨n,cone_pos _,(cone_mono h).trans hp⟩
  intro x hx
  obtain ⟨_,⟨p,rfl⟩,hp⟩ := cone_dense.2 x hx
  obtain ⟨a,ha,b,hb,apart⟩ := split p
  refine ⟨cone a,?_,?_⟩
  · rw [inf_eq_right.mpr ((cone_mono ha).trans hp)]
    exact cone_pos _
  have out : cone b ≤ (cone a)ᶜ := by
    apply le_compl_iff_disjoint_right.mpr
    apply Disjoint.symm
    exact disjoint_iff.mpr (not_ne_iff.mp (fun h => apart (cone_compat.mp h)))
  exact fun h => cone_pos b
    (bot_unique ((le_inf ((cone_mono hb).trans hp) out).trans_eq h))

private theorem levels_cohen : Nonempty (Levels (Completion (Cohen.Poset ℕ))) := by
  letI : Countable (Cohen.Poset ℕ) :=
    inferInstanceAs (Countable {s : Finset (ℕ × ℕ) // Cohen.Functional s})
  obtain ⟨d,sur⟩ := exists_surjective_nat (Cohen.Poset ℕ)
  apply levels_of_conditions d
  · intro p
    obtain ⟨n,rfl⟩ := sur p
    exact ⟨n,le_rfl⟩
  intro p
  obtain ⟨i,hi⟩ := Infinite.exists_notMem_finset (Cohen.support p)
  obtain ⟨a,ha,ea⟩ := Cohen.add hi 0
  obtain ⟨b,hb,eb⟩ := Cohen.add hi 1
  refine ⟨a,ha,b,hb,?_⟩
  rintro ⟨r,ra,rb⟩
  exact Nat.zero_ne_one (Cohen.assigns r _ _ _ ((Cohen.stronger.mp ra) ea)
    ((Cohen.stronger.mp rb) eb))

variable {F : Filter ℕ} [F.NeBot]

theorem split_condition (free : F ≤ Filter.cofinite)
    (p : Poset (generators F) univ) :
    ∃ a ≤ p, ∃ b ≤ p, ¬ Compatible a b := by
  obtain ⟨i,hi⟩ := Filter.nonempty_of_mem ((reservoir_iff free _).mp p.small)
  have ns : i ∉ p.stem := fun h => Nat.lt_irrefl i (p.later _ h _ hi)
  obtain ⟨a,ha,ea⟩ := take_point hi
  have sm : InIdeal (generators F) (univ ∩ {i}) :=
    inIdeal_of_finite _ ((finite_singleton i).subset inter_subset_right)
  obtain ⟨b,hb,stem,dis⟩ := avoid p sm
  refine ⟨a,ha,b,hb,?_⟩
  rintro ⟨r,ra,rb⟩
  have no : i ∉ b.stem := by rwa [stem]
  exact disjoint_left.mp dis (rb.2.2 i (ra.1 ea) no) (mem_singleton i)

/-- The Boolean completion of the specified Mathias order is
order-isomorphic to the completion of finite partial maps ℕ ⇀ ℕ. -/
theorem cohen_of_countable_filter (free : F ≤ Filter.cofinite) (cg : F.IsCountablyGenerated) :
    Nonempty (Completion (Poset (generators F) univ) ≃o Completion (Cohen.Poset ℕ)) := by
  let r := first (generators F) univ
  letI : Nonempty (Poset (generators F) univ) := ⟨r⟩
  obtain ⟨D,hc,hd⟩ := (countable_dense_iff free).mpr cg
  obtain ⟨q,hq,_⟩ := hd r
  obtain ⟨d,rfl⟩ := hc.exists_eq_range ⟨q,hq⟩
  have dense (p) : ∃ n, d n ≤ p := by
    obtain ⟨_,⟨n,rfl⟩,h⟩ := hd p
    exact ⟨n,h⟩
  obtain ⟨a⟩ := levels_of_conditions d dense (split_condition free)
  obtain ⟨b⟩ := levels_cohen
  exact comparison a b

theorem cohen_of_analytic_noED (free : F ≤ Filter.cofinite)
    (an : MeasureTheory.AnalyticSet (filterCodes F)) (h : NoED (generators F)) :
    Nonempty (Completion (Poset (generators F) univ) ≃o Completion (Cohen.Poset ℕ)) :=
  cohen_of_countable_filter free ((analytic_filter_iff free an).2.mp h)

/-- CGH Corollary 22, with the published Borel hypothesis on the
positive codes of the filter. -/
theorem cohen_of_borel_noED (free : F ≤ Filter.cofinite)
    (b : MeasurableSet (filterCodes F)) (h : NoED (generators F)) :
    Nonempty (Completion (Poset (generators F) univ) ≃o Completion (Cohen.Poset ℕ)) := by
  letI : MetricSpace (ℕ → Bool) := TopologicalSpace.metrizableSpaceMetric (ℕ → Bool)
  haveI : CompleteSpace (ℕ → Bool) := completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
  haveI : PolishSpace (ℕ → Bool) := by constructor
  exact cohen_of_analytic_noED free b.analyticSet h

open SetIdeal Invariants Invariants.Cichon EDDestruction

/-- The two alternatives for an analytic proper free filter. On the
negative side a *single* partition name is eventually different from
every old function, hence simultaneously destroys all old MEDs. Both
alternatives refer to the same Mathias order. -/
theorem analytic_filter_dichotomy (free : F ≤ Filter.cofinite)
    (an : MeasureTheory.AnalyticSet (filterCodes F)) :
    (F.IsCountablyGenerated ∧ GroundGuess (generators F) ∧
      Nonempty (Completion (Poset (generators F) univ) ≃o Completion (Cohen.Poset ℕ))) ∨
    (¬ F.IsCountablyGenerated ∧ covering category ≤ (ofFilter F).cofinality ∧
      Uniform (Completion (Poset (generators F) univ))) := by
  have e := (analytic_filter_iff free an).2
  rcases ed_dichotomy (proper_filter free) with guess|bad
  · have cg := e.mp guess.noED
    exact Or.inl ⟨cg,guess,cohen_of_countable_filter free cg⟩
  · have notcg : ¬ F.IsCountablyGenerated := by
      intro cg
      obtain ⟨v,hv,top⟩ := bad
      letI : Nonempty (Poset (generators F) univ) := ⟨first _ _⟩
      exact top_ne_bot (top.symm.trans (e.mpr cg _ hv))
    refine Or.inr ⟨notcg,analytic_cov_le_cof (dual_admissible free)
      (analytic_filter_codes an) ?_,bad⟩
    rwa [dual_ofFilter]

end InfinitaryCombinatorics.Forcing.MadMathias
