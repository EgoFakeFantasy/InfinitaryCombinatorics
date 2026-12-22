import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

/-! Conull Borel charts for arbitrary atomless probabilities in standard Borel spaces.
The quantile argument uses the construction of Gaëtan Serré and Rémy Degenne in
Mathlib.Probability.Kernel.Representation (Apache 2.0), retaining monotonicity. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Transport
open MeasureTheory ProbabilityTheory Set ENNReal unitInterval Filter Function
open scoped Topology

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem null_singletons (μ : Measure X) [MeasurableSingletonClass X] [NoAtoms μ] :
    NullSingletonClass μ := by
  refine ⟨fun x => ?_⟩
  exact le_antisymm (le_of_not_gt fun h =>
    NoAtoms.not_isAtom (μ := μ) {x} (Measure.isAtom_singleton_iff.mpr h)) bot_le

theorem not_countable (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ¬ Countable X := by
  intro h
  have e := (Set.countable_univ : (Set.univ : Set X).Countable).measure_zero μ
  rw [measure_univ] at e
  exact one_ne_zero e

def quantile (ν : Measure I) (t : I) : I :=
  sSup {x : I | ν.real (Icc 0 x) < t}

theorem monotone_quantile (ν : Measure I) : Monotone (quantile ν) := by
  intro t u h
  exact sSup_le_sSup (fun _ hx => lt_of_lt_of_le hx (show (t : ℝ) ≤ u from h))

theorem quantile_le (ν : Measure I) [IsProbabilityMeasure ν] (t x : I) :
    quantile ν t ≤ x ↔ (t : ℝ) ≤ ν.real (Icc 0 x) := by
  constructor
  · intro ht
    by_cases hx : x = 1
    · simp [hx, ← univ_eq_Icc, t.2.2]
    let g := fun y : I => ν.real (Icc 0 y)
    let nebot : NeBot (𝓝[>] x) := by
      refine nhdsGT_neBot_of_exists_gt ?_
      exact ⟨1, lt_of_le_of_ne x.2.2 hx⟩
    refine le_of_tendsto_of_tendsto (b := 𝓝[>] x) (g := g) continuousWithinAt_const ?_ ?_
    · let h := cdf (ν.map Subtype.val)
      have hc := continuousWithinAt_Ioi_iff_Ici.mpr (h.right_continuous x)
      simp_rw [g, ← unitInterval.cdf_eq_real ν]
      exact hc.comp (Continuous.continuousWithinAt (by fun_prop)) (fun y hy => hy)
    · refine eventually_nhdsWithin_of_forall fun y hy => ?_
      exact le_of_not_gt fun h => (not_le.mpr hy) ((sSup_le_iff.mp ht) y h)
  · intro ht
    refine sSup_le fun c hc => ?_
    by_contra! h
    have le : ν.real (Icc 0 x) ≤ ν.real (Icc 0 c) := measureReal_mono (by gcongr)
    exact (not_lt.mpr (ht.trans le)) hc

theorem map_quantile (ν : Measure I) [IsProbabilityMeasure ν] :
    volume.map (quantile ν) = ν := by
  refine (volume.map (quantile ν)).ext_of_Iic ν fun x => ?_
  let a : I := ⟨ν.real (Icc 0 x), measureReal_nonneg, measureReal_le_one⟩
  have pre : quantile ν ⁻¹' Iic x = Iic a := Set.ext fun t => quantile_le ν t x
  have eq : Iic x = Icc 0 x := by ext; simp
  rw [Measure.map_apply (monotone_quantile ν).measurable measurableSet_Iic, pre,
    unitInterval.volume_Iic, eq]
  exact ofReal_measureReal (measure_ne_top ν _)

theorem strictMono_quantile (ν : Measure I) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    StrictMono (quantile ν) := by
  intro s t hst
  have mono := monotone_quantile ν
  refine lt_of_le_of_ne (mono hst.le) fun eq => ?_
  have inc : Icc s t ⊆ quantile ν ⁻¹' {quantile ν s} := by
    intro u hu
    exact le_antisymm ((mono hu.2).trans eq.ge) (mono hu.1)
  have zero : volume (quantile ν ⁻¹' {quantile ν s}) = 0 := by
    rw [← Measure.map_apply mono.measurable (measurableSet_singleton _),
      map_quantile, measure_singleton]
  have pos : 0 < volume (Icc s t) := by
    rw [unitInterval.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hst)
  exact pos.ne' (measure_mono_null inc zero)

theorem parameterize [StandardBorelSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∃ f : I → X, MeasurableEmbedding f ∧ volume.map f = μ := by
  let e : X ≃ᵐ I := PolishSpace.measurableEquivOfNotCountable
    (not_countable μ) (not_countable (volume : Measure I))
  let ν := μ.map e
  let : NullSingletonClass ν := by
    refine ⟨fun x => ?_⟩
    rw [show ν = μ.map e from rfl, e.map_apply]
    have hs : (e ⁻¹' {x}).Subsingleton := by
      intro y hy z hz
      exact e.injective ((show e y = x from hy).trans (show e z = x from hz).symm)
    exact hs.measure_zero μ
  have emb := (monotone_quantile ν).measurable.measurableEmbedding
    (strictMono_quantile ν).injective
  refine ⟨e.symm ∘ quantile ν, e.symm.measurableEmbedding.comp emb, ?_⟩
  rw [← Measure.map_map e.symm.measurable emb.measurable, map_quantile]
  exact e.map_symm_map

/-- The equality is for arbitrary subsets, including nonmeasurable ones.
The choice of the chart is made before the subset is quantified. -/
theorem conull_chart [StandardBorelSpace X] [StandardBorelSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] :
    ∃ (D : Set X) (f : X → Y), MeasurableSet D ∧ μ Dᶜ = 0 ∧
      Measurable f ∧ D.InjOn f ∧
      (∀ A : Set X, MeasurableSet A → MeasurableSet (f '' (D ∩ A))) ∧
      ∀ B : Set Y, ν B = μ (D ∩ f ⁻¹' B) := by
  obtain ⟨g,hg,mg⟩ := parameterize μ
  obtain ⟨h,hh,mh⟩ := parameterize ν
  let f := h ∘ hg.invFun
  have ef (t : I) : f (g t) = h t := congrArg h (hg.leftInverse_invFun t)
  refine ⟨range g, f, hg.measurableSet_range, ?_, hh.measurable.comp hg.measurable_invFun,
    ?_, ?_, ?_⟩
  · rw [← mg, hg.map_apply, preimage_compl, preimage_range, compl_univ, measure_empty]
  · rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ eq
    rw [ef, ef] at eq
    exact congrArg g (hh.injective eq)
  · intro A hA
    have eq : f '' (range g ∩ A) = h '' (g ⁻¹' A) := by
      ext y
      constructor
      · rintro ⟨_,⟨⟨t,rfl⟩,ha⟩,rfl⟩
        exact ⟨t,ha,(ef t).symm⟩
      rintro ⟨t,ha,rfl⟩
      exact ⟨g t,⟨⟨t,rfl⟩,ha⟩,ef t⟩
    rw [eq]
    exact hh.measurableSet_image' (hg.measurable hA)
  intro B
  rw [← mh, ← mg, hh.map_apply, hg.map_apply, preimage_inter, preimage_range, univ_inter]
  congr 1
  ext t
  change h t ∈ B ↔ f (g t) ∈ B
  rw [ef]

/-- On a standard Borel space an atom of a finite measure contains a
point of positive mass. Use one countable separator for the entire set. -/
theorem atomless_of_null_singletons [StandardBorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [NullSingletonClass μ] : NoAtoms μ := by
  classical
  refine ⟨fun A ha => ?_⟩
  obtain ⟨S,hm,sep⟩ := exists_seq_separating (α := X) MeasurableSet.univ univ
  let R := fun n => if μ (A ∩ S n) = 0 then A ∩ S n else A \ (A ∩ S n)
  have small : μ (⋃ n, R n) = 0 := by
    apply measure_iUnion_null_iff.mpr
    intro n
    by_cases hz : μ (A ∩ S n) = 0
    · simpa only [R, ite_eq_left hz] using hz
    have eq := (ha.measure_eq_zero_or_eq (t := A ∩ S n) inter_subset_left).resolve_left hz
    simp only [R, ite_eq_right hz]
    rw [measure_sdiff inter_subset_left (ha.measurableSet.inter (hm n)).nullMeasurableSet
      (measure_ne_top μ _), eq, tsub_self]
  have one : (A \ ⋃ n, R n).Subsingleton := by
    have test x (hx : x ∈ A \ ⋃ n, R n) n : x ∈ S n ↔ μ (A ∩ S n) ≠ 0 := by
      have out : x ∉ R n := fun h => hx.2 (mem_iUnion.mpr ⟨n,h⟩)
      constructor
      · intro hs hz
        exact out (by simpa only [R, ite_eq_left hz] using (show x ∈ A ∩ S n from ⟨hx.1,hs⟩))
      intro hz
      by_contra miss
      apply out
      simp only [R, ite_eq_right hz]
      exact ⟨hx.1,fun h => miss h.2⟩
    intro x hx y hy
    exact sep x (mem_univ _) y (mem_univ _) fun n => (test x hx n).trans (test y hy n).symm
  have zero := one.measure_zero μ
  rw [measure_sdiff_null small] at zero
  exact ha.pos.ne' zero

/-- An arbitrary measurable map injective on a conull set gives an atomless law. -/
theorem atomless_map [StandardBorelSpace Y] (μ : Measure X)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (D : Set X)
    (hD : μ Dᶜ = 0) (f : X → Y) (hf : Measurable f) (inj : D.InjOn f) :
    NoAtoms (μ.map f) := by
  let : NullSingletonClass (μ.map f) := by
    refine ⟨fun x => ?_⟩
    rw [Measure.map_apply hf (measurableSet_singleton _)]
    have hs : (D ∩ f ⁻¹' {x}).Subsingleton := by
      intro y hy z hz
      exact inj hy.1 hz.1 ((show f y = x from hy.2).trans (show f z = x from hz.2).symm)
    apply measure_mono_null _ (measure_union_null (hs.measure_zero μ) hD)
    intro y hy
    by_cases hd : y ∈ D
    · exact .inl ⟨hd,hy⟩
    exact .inr hd
  exact atomless_of_null_singletons (μ.map f)

/-- Quantify over all atomless probabilities. Both sides use outer measure
on the original, possibly nonmeasurable, set. -/
theorem universal_iff_charts [StandardBorelSpace X] [StandardBorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] [NoAtoms μ] (A : Set Y) :
    (∀ ν : Measure Y, IsProbabilityMeasure ν → NoAtoms ν → ν A = 0) ↔
      ∀ (D : Set X) (f : X → Y), MeasurableSet D → μ Dᶜ = 0 → Measurable f →
        D.InjOn f → (∀ B : Set X, MeasurableSet B → MeasurableSet (f '' (D ∩ B))) →
        μ (D ∩ f ⁻¹' A) = 0 := by
  let : NullSingletonClass μ := null_singletons μ
  constructor
  · intro h D f _ full hf inj _
    have zero := h (μ.map f) ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩
      (atomless_map μ D full f hf inj)
    exact le_antisymm ((measure_mono inter_subset_right).trans
      ((Measure.le_map_apply hf.aemeasurable A).trans zero.le)) bot_le
  intro test ν prob atom
  let : NullSingletonClass ν := null_singletons ν
  obtain ⟨D,f,hd,full,hf,inj,img,law⟩ := conull_chart μ ν
  exact (law A).trans (test D f hd full hf inj img)

/-- A sampler can have many-to-one fibres. Null fibres suffice to recode
its law once and for all. Every positive outer-measure test then has a
point outside any set of strictly smaller mass, without measurability
of the sample or of the test. -/
theorem recode_sampler [StandardBorelSpace X] [StandardBorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] [NoAtoms μ]
    (s : X → Y) (hs : Measurable s) (fibres : ∀ y, μ (s ⁻¹' {y}) = 0) :
    ∃ (D : Set X) (f : X → Y), MeasurableSet D ∧ μ Dᶜ = 0 ∧
      Measurable f ∧ D.InjOn f ∧
      (∀ B : Set X, MeasurableSet B → MeasurableSet (f '' (D ∩ B))) ∧
      (∀ A : Set Y, μ.map s A = μ (D ∩ f ⁻¹' A)) ∧
      ∀ (A : Set Y) (O : Set X), μ O < μ.map s A → ∃ x ∈ D, x ∉ O ∧ f x ∈ A := by
  let : NullSingletonClass μ := null_singletons μ
  let : IsProbabilityMeasure (μ.map s) :=
    ⟨by rw [Measure.map_apply hs MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let : NullSingletonClass (μ.map s) :=
    ⟨fun y => (Measure.map_apply hs (measurableSet_singleton y)).trans (fibres y)⟩
  obtain ⟨D,f,hd,full,hf,inj,img,law⟩ := conull_chart μ (μ.map s)
  refine ⟨D,f,hd,full,hf,inj,img,law,?_⟩
  intro A O lt
  by_contra none
  rw [law A] at lt
  apply lt.not_ge
  apply measure_mono
  intro x hx
  exact Classical.byContradiction fun ho => none ⟨x,hx.1,ho,hx.2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Transport
