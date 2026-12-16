import InfinitaryCombinatorics.Forcing.MadMathiasGuess

/-!
# The Mathias–Prikry test for eventual difference

Chodounský–Guzmán–Hrušák, *Mathias–Prikry and Laver type forcing*,
Theorems 19 and 20. A direct block name replaces the appeal to new
dense open sets in Baire space. From any failed one-point selection
we obtain a **single** name eventually different from every old real,
even at the top condition. Conversely the combinatorial argument yields
a positive branch through every positive tree of finite blocks.
-/
namespace InfinitaryCombinatorics.Forcing.MadMathias

open Set SetIdeal EDDestruction

variable {J : SetIdeal ℕ} {B : Type} [CompleteBooleanAlgebra B]
variable {A : Set (Set ℕ)} {X : ℕ → Set (Set ℕ)} {z : ℕ → B}

/-- The block can be read arbitrarily far out. -/
noncomputable def readsBlock (z : ℕ → B) (n : ℕ) (s : Set ℕ) : B :=
  ⨅ m ∈ s, ⨆ _ : n ≤ m, z m

/-- The pseudointersection and positive-block clauses of the
Mathias-like hypothesis, in the same Boolean algebra. -/
def MathiasLike (J : SetIdeal ℕ) (z : ℕ → B) : Prop :=
  (∀ b : Set ℕ, J.Small (· ∈ b) → finiteOn z b = ⊤) ∧
    ∀ S, J.FinPositive S → ∀ n, (⨆ s ∈ S, readsBlock z n s) = ⊤

/-- Definition 3 requires only one witness per lifted positive set.
Discarding the finitely many points below any cut gives all tails, also
for a Boolean name rather than a set of ground-model naturals. -/
theorem MathiasLike.iff_once (hj : J.Admissible) :
    MathiasLike J z ↔ (∀ b : Set ℕ, J.Small (· ∈ b) → finiteOn z b = ⊤) ∧
      ∀ S, J.FinPositive S → (⨆ s ∈ S, ⨅ i ∈ s, z i) = ⊤ := by
  constructor
  · rintro ⟨small,hit⟩
    refine ⟨small,fun S hs => top_unique ?_⟩
    rw [← hit S hs 0]
    apply iSup_le
    intro s
    refine iSup_le fun ms => le_iSup_of_le s (le_iSup_of_le ms ?_)
    refine le_iInf fun i => le_iInf fun hi => ?_
    exact (iInf₂_le i hi).trans (iSup_le fun _ => le_rfl)
  rintro ⟨small,hit⟩
  refine ⟨small,fun S hs n => top_unique ?_⟩
  rw [← hit _ (hs.avoid (hj.finite_small (finite_Iio n)))]
  apply iSup_le
  intro s
  refine iSup_le fun ms => le_iSup_of_le s (le_iSup_of_le ms.1 ?_)
  refine le_iInf fun i => le_iInf fun hi => ?_
  exact le_iSup_of_le (le_of_not_gt fun lt => disjoint_left.mp ms.2 hi lt)
    (iInf₂_le i hi)

/-- Exact filter reading of lifted positivity. The finite-set universe
excludes the empty block. -/
theorem filter_blocks (F : Filter ℕ) (S : Set (Set ℕ)) :
    (ofFilter F).FinPositive S ↔
      (∀ s ∈ S, s.Finite ∧ s.Nonempty) ∧ ∀ u ∈ F, ∃ s ∈ S, s ⊆ u := by
  constructor
  · rintro ⟨shape,hit⟩
    refine ⟨shape,fun u hu => ?_⟩
    have neg : (ofFilter F).Small (· ∉ u) := show uᶜᶜ ∈ F from by rwa [compl_compl]
    obtain ⟨s,ms,hd⟩ := hit uᶜ neg
    exact ⟨s,ms,fun _ hi => Classical.byContradiction (disjoint_left.mp hd hi)⟩
  rintro ⟨shape,hit⟩
  refine ⟨shape,fun u hu => ?_⟩
  obtain ⟨s,ms,sub⟩ := hit uᶜ hu
  exact ⟨s,ms,disjoint_left.mpr fun _ hi => sub hi⟩

/-- The infinite-hit convention from the introduction. In case the
ambient coding of finite subsets also allows ∅, remove that one point:
the right hand side is deliberately unchanged. -/
theorem filter_blocks_infinite (F : Filter ℕ) (free : F ≤ Filter.cofinite)
    (S : Set (Set ℕ)) (shape : ∀ s ∈ S, s.Finite) :
    (ofFilter F).FinPositive {s ∈ S | s.Nonempty} ↔
      ∀ u ∈ F, {s ∈ S | s ⊆ u}.Infinite := by
  rw [filter_blocks]
  constructor
  · rintro ⟨_,hit⟩ u hu fin
    let b := ⋃ s ∈ {s ∈ S | s ⊆ u}, s
    have fb : b.Finite := fin.biUnion fun s hs => shape s hs.1
    obtain ⟨s,⟨ms,i,hi⟩,sub⟩ := hit _ (Filter.inter_mem hu (free fb.compl_mem_cofinite))
    exact (sub hi).2 (mem_iUnion₂.mpr ⟨s,⟨ms,fun _ h => (sub h).1⟩,hi⟩)
  intro h
  refine ⟨fun s hs => ⟨shape s hs.1,hs.2⟩,fun u hu => ?_⟩
  by_contra bad
  apply h u hu
  apply (finite_singleton (∅ : Set ℕ)).subset
  intro s m
  exact mem_singleton_iff.mpr (not_nonempty_iff_eq_empty.mp (fun ne =>
    bad ⟨s,⟨m.1,ne⟩,m.2⟩))

theorem value_like (A : Set (Set ℕ)) :
    MathiasLike (generatedIdeal A) (value A univ) := by
  refine ⟨fun b hb => finite_iff.mpr (by rw [univ_inter]; exact hb),?_⟩
  intro S hs n
  apply top_unique
  apply Heyting.Regular.coe_le_coe.mp
  intro p _
  apply cone_le.mp
  refine cone_le_iSup_iff.mpr fun q _ => ?_
  obtain ⟨s,ms,d⟩ := hs.2 ((univ \ q.pool) ∪ Iio n) (InIdeal.union q.small (inIdeal_of_finite A (finite_Iio n)))
  have sub : s ⊆ q.pool := fun m hm => Classical.byContradiction fun bad =>
    disjoint_left.mp d hm (.inl ⟨mem_univ _,bad⟩)
  obtain ⟨r,l,mr⟩ := extend_by q (hs.1 _ ms).1 sub
  refine ⟨r,l,s,le_iSup_of_le ms (le_iInf fun m => le_iInf fun hm => ?_)⟩
  exact le_iSup_of_le (le_of_not_gt (fun lt => disjoint_left.mp d hm (.inr lt)))
    (decides (mr hm))

private theorem enumerate_row {S : Set (Set ℕ)} (hs : J.FinPositive S) :
    ∃ e : ℕ → Set ℕ, (∀ i, e i ∈ S) ∧ ∀ s ∈ S, ∃ i, e i = s := by
  classical
  let Z := {u : Finset ℕ | (u : Set ℕ) ∈ S}
  obtain ⟨t,ht,_⟩ := hs.2 ∅ J.empty_small
  have hf := (hs.1 _ ht).1
  haveI : Nonempty Z := ⟨⟨hf.toFinset,by simpa [Z] using ht⟩⟩
  obtain ⟨e,sur⟩ := exists_surjective_nat Z
  refine ⟨fun n => ((e n).val : Set ℕ),fun n => (e n).property,?_⟩
  intro s h
  have fin := (hs.1 s h).1
  obtain ⟨n,hn⟩ := sur ⟨fin.toFinset,by simpa [Z] using h⟩
  exact ⟨n,by change ((e n).val : Set ℕ) = s; rw [hn]; exact fin.coe_toFinset⟩

theorem read_rows (h : MathiasLike J z) (hx : ∀ n, J.FinPositive (X n)) :
    ∃ e : ℕ → ℕ → Set ℕ, ∃ v : ℕ → ℕ → B,
      (∀ n i, e n i ∈ X n) ∧ PartitionName v ∧ ∀ n i, v n i ≤ readsBlock z n (e n i) := by
  choose e mem sur using fun n => enumerate_row (hx n)
  let v (n : ℕ) := disjointed (fun i => readsBlock z n (e n i))
  refine ⟨e,v,mem,⟨fun n => ?_,fun n a b ne => (disjoint_disjointed _ ne).eq_bot⟩,
    fun n i => disjointed_le _ _⟩
  unfold v
  rw [iSup_disjointed]
  refine top_unique ((h.2 _ (hx n) n).ge.trans (iSup_le fun s => iSup_le fun hs => ?_))
  obtain ⟨i,rfl⟩ := sur n s hs
  exact le_iSup (fun j => readsBlock z n (e n j)) i

/-- A nonpositive old selection can agree only finitely often with the
name that reads whole blocks in the Mathias-like real. -/
theorem bad_guess {e : ℕ → ℕ → Set ℕ} {v : ℕ → ℕ → B}
    (h : MathiasLike J z) (hx : ∀ n, J.FinPositive (X n)) (mem : ∀ n i, e n i ∈ X n)
    (read : ∀ n i, v n i ≤ readsBlock z n (e n i)) (g : ℕ → ℕ)
    (bad : ¬ J.FinPositive (range fun n => e n (g n))) :
    tailValue different (checkName B g) v = ⊤ := by
  have fail : ¬ ∀ b : Set ℕ, J.Small (· ∈ b) → ∃ n, Disjoint (e n (g n)) b := by
    intro choose
    apply bad
    constructor
    · rintro _ ⟨n,rfl⟩
      exact (hx n).1 _ (mem _ _)
    intro b hb
    obtain ⟨n,d⟩ := choose b hb
    exact ⟨_,mem_range_self n,d⟩
  push Not at fail
  obtain ⟨b,hb,hit⟩ := fail
  refine top_unique ((h.1 b hb).ge.trans (iSup_le fun k => le_iSup_of_le k
    (le_iInf fun n => le_iInf fun kn => le_iInf fun a => le_iInf fun c =>
      le_iInf fun ne => ?_)))
  by_cases eq : g n = a
  · subst a
    have ec : g n = c := not_not.mp ne
    subst c
    obtain ⟨m,me,mb⟩ := not_disjoint_iff.mp (hit n)
    have l : v n (g n) ≤ ⨆ _ : n ≤ m, z m :=
      (read n _).trans ((iInf_le _ m).trans (iInf_le _ me))
    by_cases nm : n ≤ m
    · have le : v n (g n) ≤ z m := l.trans (iSup_le fun _ => le_rfl)
      refine le_trans ((iInf_le _ m).trans ((iInf_le _ (kn.trans nm)).trans
        (iInf_le _ mb))) (compl_le_compl (inf_le_right.trans le))
    have empty : v n (g n) = ⊥ := bot_unique (l.trans (iSup_le fun h => (nm h).elim))
    simp [empty]
  simp [checkName,eq]

theorem MathiasLike.adds_ed (h : MathiasLike J z) (bad : ¬ J.FinSelective) :
    ∃ v : ℕ → ℕ → B, PartitionName v ∧ allOld v = ⊤ := by
  unfold FinSelective at bad
  push Not at bad
  obtain ⟨X,hx,no⟩ := bad
  obtain ⟨e,v,m,hv,read⟩ := read_rows h hx
  exact ⟨v,hv,top_unique (le_iInf fun g =>
    (bad_guess h hx m read g (no _ (fun n => m n (g n)))).ge)⟩

/-- Theorem 20, Boolean-name version. It suffices that no old-ED
name exists at Boolean value one. -/
theorem MathiasLike.ramsey (h : MathiasLike J z) (hj : J.Admissible)
    (no : ¬ ∃ v : ℕ → ℕ → B, PartitionName v ∧ allOld v = ⊤) :
    J.FinRamsey :=
  FinSelective.ramsey (Classical.byContradiction fun bad => no (h.adds_ed bad)) hj

theorem noED_iff_selection (proper : ¬ InIdeal A univ) :
    NoED A ↔ (generatedIdeal A).FinSelective := by
  refine ⟨fun h => ?_,fun hs => (ground_guess_of_selection proper hs).noED⟩
  by_contra bad
  obtain ⟨v,hv,top⟩ := (value_like A).adds_ed bad
  letI : Nonempty (Poset A univ) := ⟨first A univ⟩
  exact top_ne_bot (top.symm.trans (h _ hv))

theorem ed_dichotomy (proper : ¬ InIdeal A univ) :
    GroundGuess A ∨ ∃ v : ℕ → ℕ → Completion (Poset A univ),
      PartitionName v ∧ allOld v = ⊤ := by
  by_cases h : (generatedIdeal A).FinSelective
  · exact Or.inl (ground_guess_of_selection proper h)
  exact Or.inr ((value_like A).adds_ed h)

/-- Theorem 19 for the arbitrary-family presentation. -/
theorem noED_iff_ramsey (proper : ¬ InIdeal A univ) :
    NoED A ↔ (generatedIdeal A).FinRamsey :=
  (noED_iff_selection proper).trans (finRamsey_iff_finSelective (J := generatedIdeal A)
    ⟨proper,fun i => inIdeal_of_finite _ (finite_singleton i)⟩).symm

/-- The same three-way test for every proper free filter. -/
theorem filter_ed_tests {F : Filter ℕ} [F.NeBot] (free : F ≤ Filter.cofinite) :
    (NoED (generators F) ↔ (ofFilter F).FinSelective) ∧
    (NoED (generators F) ↔ (ofFilter F).FinRamsey) ∧
    (NoED (generators F) ↔ GroundGuess (generators F)) := by
  have sel := noED_iff_selection (proper_filter free)
  have ram := noED_iff_ramsey (proper_filter free)
  rw [generated_filter free] at sel ram
  exact ⟨sel,ram,fun h => ground_guess_of_selection (proper_filter free)
    ((noED_iff_selection (proper_filter free)).mp h),GroundGuess.noED⟩

theorem NoED.noDominating (proper : ¬ InIdeal A univ) (h : NoED A) : NoDominating A :=
  (no_dominating_iff proper).mpr ((mengerCodes_iff (J := generatedIdeal A) proper).mpr
    ((noED_iff_selection proper).mp h).canjar)

end InfinitaryCombinatorics.Forcing.MadMathias
