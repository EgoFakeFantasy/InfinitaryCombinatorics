import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! A finitely additive integral on the base need not commute with
infinite sums. Domination by a fixed finite input law gives countable
additivity on the input side via the complementary section. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomState
open MeasureTheory Set Filter
open scoped ENNReal

variable {X Ω : Type*} [MeasurableSpace Ω]
variable (σ : (X → ℝ≥0∞) →+ ℝ≥0∞) (γ : Measure Ω) [IsProbabilityMeasure γ]
    (unit : ∀ r, σ (fun _ => r) = r)

def value (K : X → Set Ω) (J : Set Ω) : ℝ≥0∞ := σ (fun x => γ (J ∩ K x))

theorem mono {f g : X → ℝ≥0∞} (h : f ≤ g) : σ f ≤ σ g := by
  obtain ⟨u,rfl⟩ := exists_add_of_le h
  rw [map_add]
  exact le_self_add

omit [IsProbabilityMeasure γ] in
private theorem partial_le (K : X → Set Ω) {J : ℕ → Set Ω} (hj : ∀ i, MeasurableSet (J i))
    (dis : Pairwise (fun i j => Disjoint (J i) (J j))) (hk : ∀ x, MeasurableSet (K x)) :
    ∑' i, value σ γ K (J i) ≤ value σ γ K (⋃ i, J i) := by
  rw [tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  unfold value
  rw [← map_sum]
  apply mono
  intro x
  simp only [Finset.sum_apply]
  rw [iUnion_inter,measure_iUnion (fun i j ne =>
    (dis ne).mono inter_subset_left inter_subset_left) (fun i => (hj i).inter (hk x))]
  exact sum_le_tsum _

include unit

omit [IsProbabilityMeasure γ] in
theorem value_compl (K : X → Set Ω) (hk : ∀ x, MeasurableSet (K x)) (J : Set Ω) :
    value σ γ K J + value σ γ (fun x => (K x)ᶜ) J = γ J := by
  unfold value
  rw [← map_add,← unit (γ J)]
  apply congrArg σ
  funext x
  exact measure_inter_add_sdiff J (hk x)

omit [IsProbabilityMeasure γ] in
theorem value_le (K : X → Set Ω) (hk : ∀ x, MeasurableSet (K x)) (J : Set Ω) :
    value σ γ K J ≤ γ J := le_self_add.trans (value_compl σ γ unit K hk J).le

theorem countable_value (K : X → Set Ω) (hk : ∀ x, MeasurableSet (K x))
    {J : ℕ → Set Ω} (hj : ∀ i, MeasurableSet (J i))
    (dis : Pairwise (fun i j => Disjoint (J i) (J j))) :
    value σ γ K (⋃ i, J i) = ∑' i, value σ γ K (J i) := by
  apply le_antisymm _ (partial_le σ γ K hj dis hk)
  by_contra! h
  let L := fun x => (K x)ᶜ
  have hl : ∀ x, MeasurableSet (L x) := fun x => (hk x).compl
  have ne : value σ γ L (⋃ i, J i) ≠ ∞ :=
    ((value_le σ γ unit L hl _).trans_lt (measure_lt_top _ _)).ne
  have lt : (∑' i, value σ γ K (J i)) + (∑' i, value σ γ L (J i)) <
      value σ γ K (⋃ i, J i) + value σ γ L (⋃ i, J i) :=
    lt_of_le_of_lt (add_le_add le_rfl (partial_le σ γ L hj dis hl))
      (ENNReal.add_lt_add_right ne h)
  rw [← tsum_add] at lt
  unfold L at lt
  simp_rw [value_compl σ γ unit K hk] at lt
  exact lt.ne (measure_iUnion dis hj).symm

def averaged (K : X → Set Ω) (hk : ∀ x, MeasurableSet (K x)) : Measure Ω :=
  Measure.ofMeasurable (fun J _ => value σ γ K J) (by simp [value,unit])
    (fun _ hj dis => countable_value σ γ unit K hk hj dis)

theorem averaged_apply (K : X → Set Ω) (hk : ∀ x, MeasurableSet (K x))
    {J : Set Ω} (hj : MeasurableSet J) :
    averaged σ γ unit K hk J = value σ γ K J := Measure.ofMeasurable_apply _ hj

theorem averaged_le (K : X → Set Ω) (hk : ∀ x, MeasurableSet (K x)) :
    averaged σ γ unit K hk ≤ γ := by
  apply Measure.le_iff.mpr
  intro J hj
  rw [averaged_apply σ γ unit K hk hj]
  exact value_le σ γ unit K hk J

instance finite_averaged (K : X → Set Ω) (hk : ∀ x, MeasurableSet (K x)) :
    IsFiniteMeasure (averaged σ γ unit K hk) :=
  isFiniteMeasure_of_le _ (averaged_le σ γ unit K hk)

def lift (K : X → Set Ω) (hk : ∀ x, MeasurableSet (K x)) : Ω → ℝ≥0∞ :=
  (averaged σ γ unit K hk).rnDeriv γ

theorem lift_integral (K : X → Set Ω) (hk : ∀ x, MeasurableSet (K x))
    {J : Set Ω} (hj : MeasurableSet J) :
    ∫⁻ w in J, lift σ γ unit K hk w ∂γ = σ (fun x => γ (J ∩ K x)) := by
  have ac := Measure.absolutelyContinuous_of_le (averaged_le σ γ unit K hk)
  exact (Measure.setLIntegral_rnDeriv' ac hj).trans (averaged_apply σ γ unit K hk hj)

theorem lift_congr {K L : X → Set Ω} (hk : ∀ x, MeasurableSet (K x))
    (hl : ∀ x, MeasurableSet (L x)) (e : ∀ x, K x =ᵐ[γ] L x) :
    lift σ γ unit K hk = lift σ γ unit L hl := by
  have h : averaged σ γ unit K hk = averaged σ γ unit L hl := by
    ext J hj
    rw [averaged_apply _ _ _ _ _ hj,averaged_apply _ _ _ _ _ hj]
    apply congrArg σ
    funext x
    apply measure_congr
    apply eventuallyEqSet_iff.mpr
    exact (eventuallyEqSet_iff.mp (e x)).mono fun _ a => and_congr Iff.rfl a
  unfold lift
  rw [h]

theorem lift_union {K L : X → Set Ω} (hk : ∀ x, MeasurableSet (K x))
    (hl : ∀ x, MeasurableSet (L x)) (dis : ∀ x, Disjoint (K x) (L x)) :
    lift σ γ unit (fun x => K x ∪ L x) (fun x => (hk x).union (hl x)) =ᵐ[γ]
      lift σ γ unit K hk + lift σ γ unit L hl := by
  have h : averaged σ γ unit (fun x => K x ∪ L x) (fun x => (hk x).union (hl x)) =
      averaged σ γ unit K hk + averaged σ γ unit L hl := by
    ext J hj
    rw [add_apply,averaged_apply _ _ _ _ _ hj,averaged_apply _ _ _ _ _ hj,
      averaged_apply _ _ _ _ _ hj]
    unfold value
    rw [← map_add]
    apply congrArg σ
    funext x
    rw [inter_union_distrib_left]
    exact measure_union ((dis x).mono inter_subset_right inter_subset_right) (hj.inter (hl x))
  unfold lift
  rw [h]
  exact Measure.rnDeriv_add _ _ _

theorem lift_one :
    lift σ γ unit (fun _ => univ) (fun _ => MeasurableSet.univ) =ᵐ[γ] fun _ => 1 := by
  have h : averaged σ γ unit (fun _ => univ) (fun _ => MeasurableSet.univ) = γ := by
    ext J hj
    rw [averaged_apply _ _ _ _ _ hj]
    simp [value,unit]
  unfold lift
  rw [h]
  exact Measure.rnDeriv_self _

theorem lift_le_one (K : X → Set Ω) (hk : ∀ x, MeasurableSet (K x)) :
    ∀ᵐ w ∂γ, lift σ γ unit K hk w ≤ 1 := by
  have add := lift_union σ γ unit hk (L := fun x => (K x)ᶜ)
    (fun x => (hk x).compl) (fun _ => disjoint_compl_right)
  have h := lift_congr σ γ unit (fun x => (hk x).union (hk x).compl)
    (fun _ => MeasurableSet.univ) (fun x => by simp)
  filter_upwards [add,lift_one σ γ unit] with w eq one
  rw [h,one,Pi.add_apply] at eq
  exact le_self_add.trans eq.ge

open scoped Classical in
theorem lift_old (S : Set X)
    (hom : ∀ (r : ℝ≥0∞), r ≠ ∞ → ∀ f : X → ℝ≥0∞,
      σ (fun x => r * f x) = r * σ f) :
    lift σ γ unit (fun x => if x ∈ S then univ else ∅)
      (fun x => by split <;> simp) =ᵐ[γ] fun _ => σ (S.indicator (fun _ => 1)) := by
  let K : X → Set Ω := fun x => if x ∈ S then univ else ∅
  have hk (x) : MeasurableSet (K x) := by unfold K; split <;> simp
  let r := σ (S.indicator (fun _ => 1))
  have le : r ≤ 1 := (mono σ (g := fun _ => 1) (f := S.indicator (fun _ => 1))
    (by intro x; by_cases h : x ∈ S <;> simp [h])).trans (unit _).le
  have h : averaged σ γ unit K hk = r • γ := by
    ext J hj
    rw [averaged_apply _ _ _ _ _ hj,smul_apply,smul_eq_mul,mul_comm]
    unfold r
    rw [← hom _ (measure_ne_top γ J)]
    apply congrArg σ
    funext x
    by_cases h : x ∈ S <;> simp [K,h]
  change (averaged σ γ unit K hk).rnDeriv γ =ᵐ[γ] fun _ => r
  rw [h]
  filter_upwards [Measure.rnDeriv_smul_left_of_ne_top γ γ
    (le.trans_lt ENNReal.one_lt_top).ne,Measure.rnDeriv_self γ] with w e f
  simp [e,Pi.smul_apply,f,smul_eq_mul]

theorem lift_pullback_congr {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {h : Ω → Y} (m : Measurable h) (mh : QuasiMeasurePreserving h γ ν)
    {K L : X → Set Y} (hk : ∀ x, MeasurableSet (K x)) (hl : ∀ x, MeasurableSet (L x))
    (e : ∀ x, K x =ᵐ[ν] L x) :
    lift σ γ unit (fun x => h ⁻¹' K x) (fun x => m (hk x)) =
    lift σ γ unit (fun x => h ⁻¹' L x) (fun x => m (hl x)) := by
  apply lift_congr
  intro x
  exact eventuallyEqSet_iff.mpr (mh.tendsto_ae.eventually (eventuallyEqSet_iff.mp (e x)))

variable {Λ : Type*} [MeasurableSpace Λ] (δ : Measure Λ) [IsProbabilityMeasure δ]

/-- Transfer an old box identity across a new diagonal random input.
The other inputs are integrated after the joint RN derivative is taken. -/
theorem diagonal_read (K : X → Set (Ω × Λ)) (hk : ∀ x, MeasurableSet (K x))
    {H : Set Λ} (hh : MeasurableSet H) {f : Ω → ℝ≥0∞} (hf : Measurable f)
    (old : ∀ J, MeasurableSet J →
      σ (fun x => γ.prod δ ((J ×ˢ H) ∩ K x)) = ∫⁻ w in J, f w ∂γ) :
    (fun w => ∫⁻ y in H, lift σ (γ.prod δ) unit K hk (w,y) ∂δ) =ᵐ[γ] f := by
  have hm : Measurable (lift σ (γ.prod δ) unit K hk) := Measure.measurable_rnDeriv _ _
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    (hm.lintegral_prod_right' (ν := δ.restrict H)) hf
  intro J hj _
  rw [← MeasureTheory.setLIntegral_prod _ hm.aemeasurable,
    lift_integral _ _ _ _ _ (hj.prod hh),old J hj]

omit unit in
theorem forward_positive {ι : Type*} [Fintype ι]
    (K : X → Set Ω) (L : Set Ω) (D : ι → Set Ω)
    (pd : ∀ i, γ (D i) ≠ 0) (Q : Set X) {ε : ℝ≥0∞}
    (hit : 0 < σ (Q.indicator (fun _ => ε)))
    (high : ∀ x ∈ Q, γ (L \ ⋃ i, D i) + ε ≤ γ (L ∩ K x)) :
    ∃ i, 0 < σ (fun x => γ (D i ∩ K x) / γ (D i)) := by
  classical
  let F := fun i x => γ (D i ∩ K x) / γ (D i)
  have le : Q.indicator (fun _ => ε) ≤ ∑ i, F i := by
    intro x
    rw [Finset.sum_apply]
    by_cases hx : x ∈ Q
    · rw [indicator_of_mem hx]
      have sub : L ∩ K x ⊆ (L \ ⋃ i, D i) ∪ ⋃ i, D i ∩ K x := by
        intro w hw
        by_cases h : w ∈ ⋃ i, D i
        · obtain ⟨i,hi⟩ := mem_iUnion.mp h
          exact Or.inr (mem_iUnion.mpr ⟨i,hi,hw.2⟩)
        exact Or.inl ⟨hw.1,h⟩
      apply ENNReal.le_of_add_le_add_left (measure_ne_top γ (L \ ⋃ i, D i))
      apply (high x hx).trans
      apply (measure_mono sub).trans
      apply (measure_union_le _ _).trans
      apply add_le_add le_rfl
      apply (measure_iUnion_fintype_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      apply (ENNReal.le_div_iff_mul_le (.inl (pd i)) (.inr (measure_ne_top _ _))).mpr
      exact (mul_le_mul_right prob_le_one _).trans (mul_one _).le
    rw [indicator_of_notMem hx]
    exact zero_le
  have h := hit.trans_le (mono σ le)
  rw [map_sum] at h
  by_contra! no
  have hz (i) : σ (F i) = 0 := le_antisymm (no i) (zero_le)
  simp [hz] at h

/-- The old values agree after extension along a map of bases.
Only bounded tests occur in the compatibility hypothesis. -/
theorem lift_natural {Y : Type*} (τ : (Y → ℝ≥0∞) →+ ℝ≥0∞) (unit' : ∀ r, τ (fun _ => r) = r)
    (p : Y → X) (compat : ∀ f : X → ℝ≥0∞, (∀ x, f x ≤ 1) → τ (f ∘ p) = σ f)
    {K : X → Set Ω} {L : Y → Set Ω}
    (hk : ∀ x, MeasurableSet (K x)) (hl : ∀ y, MeasurableSet (L y))
    (same : ∀ y, L y =ᵐ[γ] K (p y)) :
    lift τ γ unit' L hl = lift σ γ unit K hk := by
  rw [lift_congr τ γ unit' hl (fun y => hk (p y)) same]
  have e : averaged τ γ unit' (fun y => K (p y)) (fun y => hk (p y)) =
      averaged σ γ unit K hk := by
    ext J hj
    rw [averaged_apply _ _ _ _ _ hj,averaged_apply _ _ _ _ _ hj]
    exact compat (fun x => γ (J ∩ K x)) (fun _ => prob_le_one)
  unfold lift
  rw [e]

theorem lift_positive {K : X → Set Ω} (hk : ∀ x, MeasurableSet (K x))
    (Q : Set X) {ε : ℝ≥0∞} (hit : 0 < σ (Q.indicator (fun _ => ε)))
    (high : ∀ x ∈ Q, ε ≤ γ (K x)) :
    0 < γ {w | 0 < lift σ γ unit K hk w} := by
  have h := lift_integral σ γ unit K hk MeasurableSet.univ
  simp only [Measure.restrict_univ,univ_inter] at h
  have gt : 0 < ∫⁻ w, lift σ γ unit K hk w ∂γ := by
    rw [h]
    apply hit.trans_le
    apply mono
    intro x
    by_cases e : x ∈ Q
    · rw [indicator_of_mem e]; exact high x e
    rw [indicator_of_notMem e]
    exact zero_le
  have hm : Measurable (lift σ γ unit K hk) := Measure.measurable_rnDeriv _ _
  simpa [Function.support,pos_iff_ne_zero] using (lintegral_pos_iff_support hm).mp gt

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomState
