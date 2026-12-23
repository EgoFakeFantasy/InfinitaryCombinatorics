import Formalizations.UniversalNull.ForestGrid

/-! The joint action is nonsingular for all finite tuples. Local
identification on a disjoint rectangle suffices for global extraction. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set Filter KeyFiltration DiagonalDensity

open MeasureTheory
variable {ι : Type*} [Fintype ι] {Z : Type*} [TopologicalSpace Z]

private theorem chart {c d : Cell} (dis : Disjoint (cyl c) (cyl d)) (y : Input) :
    ∃ p q : Cell, y ∈ cyl p ∧ ∀ z, exchange c d (put p z) = put q z := by
  by_cases h : y ∈ cyl c
  · exact ⟨c,d,h,fun z => by rw [exchange_left (put_mem _ _),tail_put]⟩
  by_cases k : y ∈ cyl d
  · exact ⟨d,c,k,fun z => by rw [exchange_right dis (put_mem _ _),tail_put]⟩
  let p := slot (max c.1 d.1) y
  refine ⟨p,p,rfl,fun z => exchange_out ?_ ?_⟩
  · intro a
    apply h
    have e : KeyFiltration.code (max c.1 d.1) (put p z) = KeyFiltration.code _ y := put_mem _ _
    exact (truncate (le_max_left _ _) e).symm.trans a
  intro a
  apply k
  have e : KeyFiltration.code (max c.1 d.1) (put p z) = KeyFiltration.code _ y := put_mem _ _
  exact (truncate (le_max_right _ _) e).symm.trans a

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})
include hb ha

private theorem exchange_ns {c d : Cell} (dis : Disjoint (cyl c) (cyl d)) :
    Tendsto (fun (y : ι → Input) i => exchange c d (y i)) (ae (inputs b a ι)) (ae (inputs b a ι)) := by
  let μ := inputs b a ι
  intro U hu
  let K := toMeasurable μ Uᶜ
  have hk : MeasurableSet K := measurableSet_toMeasurable _ _
  have nk : μ K = 0 := (measure_toMeasurable _).trans (mem_ae_iff.mp hu)
  have each (p q : ι → Cell) : ∀ᵐ y ∂μ, Carries (swap c d dis) p q → y ∈ rectangle p →
      (fun i => exchange c d (y i)) ∉ K := by
    by_cases h : Carries (swap c d dis) p q
    · exact (pull_null b a hb ha h hk (measure_mono_null inter_subset_right nk)).mono
        fun _ e _ => e
    exact Eventually.of_forall fun _ e => (h e).elim
  apply show (∀ᵐ y ∂μ, (fun i => exchange c d (y i)) ∈ U) → _ from fun h => h
  filter_upwards [ae_all_iff.mpr fun p => ae_all_iff.mpr (each p)] with y hy
  choose p q hp eq using fun i => chart dis (y i)
  exact Classical.byContradiction fun ne => hy p q eq (fun i _ => hp i) (subset_toMeasurable μ Uᶜ ne)

theorem nonsingular_many (g : Move) :
    Tendsto (fun (y : ι → Input) i => g • y i) (ae (inputs b a ι)) (ae (inputs b a ι)) := by
  let μ := inputs b a ι
  refine move_induction (fun f => Tendsto (fun (y : ι → Input) i => f (y i))
    (ae μ) (ae μ)) tendsto_id ?_ (fun _ _ h k => h.comp k) g
  exact fun _ _ dis => exchange_ns b a hb ha dis

omit hb ha [Fintype ι] in
theorem joint_sample (t : ι → Label Z) (x : World Z) (y : ι → Input) :
    (x,y) ∈ sample rectangle labels t ↔ reads x y t := by
  constructor
  · intro h i
    obtain ⟨d,hx,hy⟩ := mem_iUnion.mp h
    exact ⟨d i,hy i (mem_univ _),mem_iInter.mp hx i⟩
  intro h
  choose d hd hx using h
  exact mem_iUnion.mpr ⟨d,mem_iInter.mpr hx,fun i _ => hd i⟩

theorem generated_fixed {E : Set (World Z × (ι → Input))} (hE : MeasurableSet E)
    (gen : Generated (residual (World Z)) (inputs b a ι) rectangle labels E)
    (g : Move) : ∀ᶠ x in residual (World Z), ∀ᵐ y ∂inputs b a ι,
      (g • x,fun i => g • y i) ∈ E ↔ (x,y) ∈ E := by
  let F := fun (k : Move) (p : World Z × (ι → Input)) => (k • p.1,fun i => k • p.2 i)
  have nx (k : Move) := tendsto_residual_of_isOpenMap (continuous_move (Z := Z) k) (open_move k)
  have ny (k : Move) := nonsingular_many (ι := ι) b a hb ha k
  have moved (k : Move) : Below (residual (World Z)) (inputs b a ι) E (F k ⁻¹' E) := by
    have m : Measurable (F k) := ((continuous_move k).measurable.comp measurable_fst).prodMk
      (Measurable.of_eval fun i => (measurable_move k).comp ((measurable_pi_apply i).comp measurable_snd))
    apply gen _ (m hE)
    intro t h
    filter_upwards [(nx k).eventually h] with x hx
    filter_upwards [(ny k).eventually hx] with y hy
    exact fun e => hy ((joint_sample _ _ _).mpr (reads_move k x y t ((joint_sample _ _ _).mp e)))
  filter_upwards [moved g,(nx g).eventually (moved g⁻¹)] with x hx hi
  filter_upwards [hx,(ny g).eventually hi] with y hy hj
  exact ⟨fun h => by simpa [F] using hj h,hy⟩


theorem fixed_of_local_extraction [CompactSpace Z] [Nonempty Z]
    {c : ι → Cell} (hc : Apart c)
    (extract : ∀ U : Set (World Z × (ι → Input)), MeasurableSet U →
      (∀ g : Move, ∀ᶠ x in residual (World Z), ∀ᵐ y ∂inputs b a ι,
        (g • x,fun i => g • y i) ∈ U ↔ (x,y) ∈ U) →
      (∃ᶠ x in residual (World Z), inputs b a ι (rectangle c ∩ Prod.mk x ⁻¹' U) ≠ 0) →
      ∃ t : ι → Label Z, (∀ i, (t i).val.Nonempty) ∧
        ∀ᶠ x in residual (World Z), ∀ᵐ y ∂inputs b a ι,
          y ∈ rectangle c → reads x y t → (x,y) ∈ U)
    {E : Set (World Z × (ι → Input))} (hE : MeasurableSet E) :
    (∀ g : Move, ∀ᶠ x in residual (World Z), ∀ᵐ y ∂inputs b a ι,
      (g • x,fun i => g • y i) ∈ E ↔ (x,y) ∈ E) ↔
    Generated (residual (World Z)) (inputs b a ι) rectangle labels E := by
  refine fixed_iff_generated (G := Move) hE (fun g => (continuous_move g).measurable)
    (fun g => Measurable.of_eval fun i => (measurable_move g).comp (measurable_pi_apply i))
    (fun g => tendsto_residual_of_isOpenMap (continuous_move g) (open_move g))
    (nonsingular_many b a hb ha)
    (fun g t x y h => (joint_sample _ _ _).mpr (reads_move g x y t ((joint_sample _ _ _).mp h))) ?_
  intro U hu inv pos
  have hit : ∃ᶠ x in residual (World Z), inputs b a ι (rectangle c ∩ Prod.mk x ⁻¹' U) ≠ 0 := by
    by_contra h
    have off := global_null b a hb ha hc hu (fun g => (inv g).mono fun _ e =>
      e.mono fun _ he => he.mpr) ((not_frequently.mp h).mono fun _ e => not_not.mp e)
    obtain ⟨x,hx,z⟩ := (pos.and_eventually off).exists
    exact hx (compl_mem_ae_iff.mp z)
  obtain ⟨t,ht,under⟩ := extract U hu inv hit
  refine ⟨t,?_,?_⟩
  · apply (prescribed_positive b a hb ha (fun i => (c i).2.1) t ht).mono
    intro x he zero
    exact he (measure_mono_null (fun y hy => (joint_sample t x y).mpr hy.2) zero)
  let B := {p : World Z × (ι → Input) | reads p.1 p.2 t} \ U
  have z : ∀ᶠ x in residual (World Z), inputs b a ι (rectangle c ∩ Prod.mk x ⁻¹' B) = 0 := by
    filter_upwards [under] with x hx
    apply compl_mem_ae_iff.mp
    filter_upwards [hx] with y hy
    exact fun h => h.2.2 (hy h.1 h.2.1)
  have off := global_null b a hb ha hc (show MeasurableSet B from (measurable_reads t).diff hu)
    (fun g => (inv g).mono fun x e => e.mono fun y he h =>
      ⟨reads_move g x y t h.1,mt he.mp h.2⟩) z
  filter_upwards [off] with x hx
  filter_upwards [hx] with y hy
  exact fun h => Classical.byContradiction fun ne => hy ⟨(joint_sample _ _ _).mp h,ne⟩
end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
