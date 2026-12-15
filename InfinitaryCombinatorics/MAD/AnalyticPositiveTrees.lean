import InfinitaryCombinatorics.MAD.AnalyticCodingTree

/-!
# The positive-tree criterion for an analytic ideal

Chodounský–Guzmán–Hrušák, arXiv:1501.02400, Proposition 21.
The proof works for all analytic codes. The countable family obtained
below is cofinal for literal inclusion, not merely modulo finite sets.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set MeasureTheory

variable {J : SetIdeal ℕ}

theorem basis_countable_iff :
    J.dual.IsCountablyGenerated ↔ ∃ E : Set (Set ℕ), E.Countable ∧ J.Basis E := by
  classical
  constructor
  · intro h
    obtain ⟨s,hs⟩ := Filter.isCountablyGenerated_iff_exists_antitone_basis.mp h
    refine ⟨range (fun i => (s i)ᶜ),countable_range _,?_,?_⟩
    · rintro _ ⟨i,rfl⟩
      exact (mem_dual J _).mp (hs.toHasBasis.mem_of_mem (i := i) trivial)
    intro A hA
    have m : Aᶜ ∈ dual J := by rwa [mem_dual,compl_compl]
    obtain ⟨i,_,sub⟩ := hs.toHasBasis.mem_iff.mp m
    exact ⟨_,mem_range_self i,fun _ h' k => sub k h'⟩
  rintro ⟨E,c,small,cof⟩
  letI : Countable E := c.to_subtype
  have h : J.dual.HasBasis (fun _ : E => True) (fun a => a.valᶜ) := by
    constructor
    intro A
    rw [mem_dual]
    constructor
    · intro hA
      obtain ⟨b,hb,le⟩ := cof _ hA
      exact ⟨⟨b,hb⟩,trivial,fun _ m => Classical.byContradiction fun neg => m (le neg)⟩
    rintro ⟨b,_,sub⟩
    exact J.subset_small (small _ b.property) (fun _ neg =>
      Classical.byContradiction fun no => neg (sub no))
  exact h.isCountablyGenerated

/-- Select one block avoiding each member of a countable basis. -/
theorem finSelective_of_countable (h : J.dual.IsCountablyGenerated) : J.FinSelective := by
  obtain ⟨E,ct,hb⟩ := basis_countable_iff.mp h
  obtain ⟨b,m,_⟩ := hb.2 _ J.empty_small
  obtain ⟨u,e⟩ := ct.exists_eq_range ⟨b,m⟩
  intro X hx
  choose t ht hd using fun i => (hx i).2 (u i) (hb.1 _ (e.symm ▸ mem_range_self i))
  refine ⟨t,ht,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (hx i).1 _ (ht i)
  intro a ha
  obtain ⟨b',m',le⟩ := hb.2 _ ha
  obtain ⟨i,rfl⟩ := show b' ∈ range u from e ▸ m'
  exact ⟨_,mem_range_self i,(hd i).mono_right le⟩

/-- The closed-core proof needs no determinacy axiom. -/
theorem PositiveTrees.countable_of_analytic (h : J.PositiveTrees) (an : AnalyticSet J.codes) :
    J.dual.IsCountablyGenerated := by
  classical
  have nonempty : J.codes.Nonempty := by
    refine ⟨fun _ => false,?_⟩
    change J.Small (· ∈ {_i : ℕ | false = true})
    simpa using J.empty_small
  rw [AnalyticSet] at an
  obtain ⟨f,hf,e⟩ := an.resolve_left nonempty.ne_empty
  obtain ⟨K,cl,env,support⟩ := MADTheory.Analytic.closed_core J
    (fun x => {i | f x i = true})
  have empty : K = ∅ := by
    by_contra ne
    obtain ⟨y,_,pos⟩ := CodingTree.exists_positive_code h hf cl
      (nonempty_iff_ne_empty.mpr ne) support
    exact pos (show f y ∈ J.codes from e ▸ mem_range_self _)
  obtain ⟨E,c,small,cof⟩ := env
  apply basis_countable_iff.mpr
  refine ⟨E,c,small,?_⟩
  intro a ha
  let b (n : ℕ) := decide (n ∈ a)
  have code : {n | b n = true} = a := by ext n; simp [b]
  have m : b ∈ J.codes := by
    change J.Small (· ∈ {n | b n = true})
    rwa [code]
  obtain ⟨x,hx⟩ := show b ∈ range f from e.symm ▸ m
  obtain ⟨d,hd,le⟩ := cof x (by simp [empty])
  change {i | f x i = true} ⊆ d at le
  rw [hx,code] at le
  exact ⟨_,hd,le⟩

theorem analytic_positiveTrees_iff (hj : J.Admissible) (an : AnalyticSet J.codes) :
    J.PositiveTrees ↔ J.dual.IsCountablyGenerated :=
  ⟨fun h => h.countable_of_analytic an,fun h =>
    ((finRamsey_iff_finSelective hj).mpr (finSelective_of_countable h)).positiveTrees⟩

theorem analytic_finSelective_iff (hj : J.Admissible) (an : AnalyticSet J.codes) :
    J.FinSelective ↔ J.dual.IsCountablyGenerated :=
  ⟨fun h => ((finRamsey_iff_finSelective hj).mpr h).positiveTrees.countable_of_analytic an,
    finSelective_of_countable⟩

theorem borel_positiveTrees_iff (hj : J.Admissible) (b : MeasurableSet J.codes) :
    J.PositiveTrees ↔ J.dual.IsCountablyGenerated := by
  letI : MetricSpace (ℕ → Bool) := TopologicalSpace.metrizableSpaceMetric (ℕ → Bool)
  haveI : CompleteSpace (ℕ → Bool) := completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
  haveI : PolishSpace (ℕ → Bool) := by constructor
  exact analytic_positiveTrees_iff hj b.analyticSet

end InfinitaryCombinatorics.SetIdeal
