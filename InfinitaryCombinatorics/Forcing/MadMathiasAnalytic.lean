import InfinitaryCombinatorics.MAD.AnalyticCofinality

/-!
# Borel filters in the Mathias criterion

The countable dense subset in the proof of CGH, Corollary 22,
is a subset of the actual order. Conversely the reservoirs of any
dense subset are cofinal in the filter.
-/

namespace InfinitaryCombinatorics.Forcing.MadMathias

open Set SetIdeal MeasureTheory

variable {F : Filter ℕ}

theorem dual_admissible [F.NeBot] (free : F ≤ Filter.cofinite) :
    (ofFilter F).Admissible := by
  refine ⟨(dual_neBot_iff _).mp (by rw [dual_ofFilter];infer_instance),?_⟩
  intro n
  exact free (finite_singleton n).compl_mem_cofinite

theorem analytic_filter_codes (an : AnalyticSet (filterCodes F)) :
    AnalyticSet (ofFilter F).codes := by
  have eq : (ofFilter F).codes = flip '' filterCodes F := by
    ext x
    constructor
    · intro h
      exact ⟨flip x,(mem_flip _).mpr h,flip_flip x⟩
    rintro ⟨y,hy,rfl⟩
    exact (mem_flip _).mp (by rwa [flip_flip y])
  rw [eq]
  exact an.image_of_continuousOn continuous_flip.continuousOn

theorem analytic_filter_iff [F.NeBot] (free : F ≤ Filter.cofinite)
    (an : AnalyticSet (filterCodes F)) :
    ((ofFilter F).PositiveTrees ↔ F.IsCountablyGenerated) ∧
      (NoED (generators F) ↔ F.IsCountablyGenerated) := by
  have h := dual_admissible free
  have k := analytic_filter_codes an
  have a := analytic_positiveTrees_iff h k
  have b := (filter_ed_tests free).1.trans (analytic_finSelective_iff h k)
  rw [dual_ofFilter] at a b
  exact ⟨a,b⟩

theorem borel_filter_iff [F.NeBot] (free : F ≤ Filter.cofinite)
    (b : MeasurableSet (filterCodes F)) :
    ((ofFilter F).PositiveTrees ↔ F.IsCountablyGenerated) ∧
      (NoED (generators F) ↔ F.IsCountablyGenerated) := by
  letI : MetricSpace (ℕ → Bool) := TopologicalSpace.metrizableSpaceMetric (ℕ → Bool)
  haveI : CompleteSpace (ℕ → Bool) := completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
  haveI : PolishSpace (ℕ → Bool) := by constructor
  exact analytic_filter_iff free b.analyticSet

theorem countable_dense_iff (free : F ≤ Filter.cofinite) :
    (∃ D : Set (Poset (generators F) univ), D.Countable ∧ ∀ p, ∃ q ∈ D, q ≤ p) ↔
      F.IsCountablyGenerated := by
  classical
  constructor
  · rintro ⟨D,hd,dense⟩
    letI : Countable D := hd.to_subtype
    have h : F.HasBasis (fun _ : D => True) (fun q => q.val.pool) := by
      constructor
      intro s
      constructor
      · intro hs
        obtain ⟨p,_,sub⟩ := normalize (subset_univ ((∅ : Finset ℕ) : Set ℕ))
          ((reservoir_iff free _).mpr hs)
        obtain ⟨q,hq,h⟩ := dense p
        exact ⟨⟨q,hq⟩,trivial,h.2.1.trans sub⟩
      rintro ⟨q,_,sub⟩
      exact Filter.mem_of_superset ((reservoir_iff free _).mp q.val.small) sub
    exact h.isCountablyGenerated
  intro h
  obtain ⟨s,hs⟩ := Filter.isCountablyGenerated_iff_exists_antitone_basis.mp h
  choose d hd using fun a : Finset ℕ × ℕ => normalize (subset_univ (a.1 : Set ℕ))
    ((reservoir_iff free _).mpr (hs.toHasBasis.mem_of_mem (i := a.2) trivial))
  refine ⟨range d,countable_range _,fun p => ?_⟩
  obtain ⟨i,_,sub⟩ := hs.toHasBasis.mem_iff.mp ((reservoir_iff free _).mp p.small)
  let a := (p.stem,i)
  have eq : (d a).stem = p.stem := (hd a).1
  refine ⟨d a,mem_range_self _,?_,(hd a).2.trans sub,?_⟩
  · rw [eq]
  intro j hj no
  exact (no (eq ▸ hj)).elim

theorem borel_noED_iff_dense [F.NeBot] (free : F ≤ Filter.cofinite)
    (b : MeasurableSet (filterCodes F)) :
    NoED (generators F) ↔
      ∃ D : Set (Poset (generators F) univ), D.Countable ∧ ∀ p, ∃ q ∈ D, q ≤ p :=
  (borel_filter_iff free b).2.trans (countable_dense_iff free).symm

end InfinitaryCombinatorics.Forcing.MadMathias
