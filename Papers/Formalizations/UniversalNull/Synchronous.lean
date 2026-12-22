import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-! Synchronous compression on a probability space. The filtration may
be any generating sequence of partitions into positive cells. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Synchronous
open MeasureTheory Set Filter
open scoped Topology MeasureTheory ProbabilityTheory
variable {Ω X ι : Type*} [m : MeasurableSpace Ω] [MeasurableSpace X]
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ m)

def average (K D : Set Ω) : ℝ := μ.real (D ∩ K) / μ.real D

theorem cell_value {K D : Set Ω} (hK : MeasurableSet K) (n : ℕ) (x : Ω)
    (hD : MeasurableSet[F n] D) (pos : 0 < μ.real D)
    (atom : ∀ A, MeasurableSet[F n] A → x ∈ A → D ⊆ A) :
    average μ K D = (μ[K.indicator (fun _ => (1 : ℝ)) | F n]) x := by
  let f := K.indicator (fun _ => (1 : ℝ))
  let g := μ[f | F n]
  have hf : Integrable f μ := (integrable_const (1 : ℝ)).indicator hK
  have meas : Measurable[F n] g := stronglyMeasurable_condExp.measurable
  have eq : ∀ y ∈ D, g y = g x :=
    fun y hy => atom (g ⁻¹' {g x}) (meas (measurableSet_singleton _)) rfl hy
  have calcInt : (∫ y in D, g y ∂μ) = μ.real D * g x := by
    rw [setIntegral_congr_fun (F.le n D hD) (g := fun _ => g x) eq, setIntegral_const, smul_eq_mul]
  have key := setIntegral_condExp (F.le n) hf hD
  change (∫ y in D, g y ∂μ) = ∫ y in D, K.indicator (fun _ => (1 : ℝ)) y ∂μ at key
  rw [calcInt, setIntegral_indicator hK, setIntegral_const, smul_eq_mul, mul_one] at key
  exact (div_eq_iff pos.ne').mpr (key.symm.trans (mul_comm _ _))

/-- The weights belong to the source cells. No invariance under the
transport map is used, and the projection maps need only preserve null sets. -/
theorem simultaneous [Fintype ι] (ν : Measure X) (read : ι → X → Ω)
    (nonsingular : ∀ i, QuasiMeasurePreserving (read i) ν μ)
    (gen : (⨆ n, F n) = m) (K : Set Ω) (hK : MeasurableSet K)
    (D : ℕ → Ω → Set Ω) (cells : ∀ n x, MeasurableSet[F n] (D n x))
    (pos : ∀ n x, 0 < μ.real (D n x))
    (atom : ∀ n x A, MeasurableSet[F n] A → x ∈ A → D n x ⊆ A)
    (w : ι → ℝ) {loss a : ℝ} (gap : loss < a) :
    ∀ᵐ x ∂ν, (∃ᶠ n in atTop, a < loss + ∑ i, w i * average μ K (D n (read i x))) →
      ∃ i, read i x ∈ K := by
  let f := K.indicator (fun _ => (1 : ℝ))
  have hf : Integrable f μ := (integrable_const (1 : ℝ)).indicator hK
  have hm : StronglyMeasurable[⨆ n, F n] f := by
    rw [gen]
    exact stronglyMeasurable_const.indicator hK
  have conv : ∀ᵐ x ∂ν, ∀ i, Tendsto (fun n => average μ K (D n (read i x)))
      atTop (𝓝 (f (read i x))) := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [(nonsingular i).ae (hf.tendsto_ae_condExp (ℱ := F) hm)] with x hx
    exact hx.congr fun n => (cell_value μ F hK n (read i x)
      (cells n _) (pos n _) (atom n _)).symm
  filter_upwards [conv] with x hx
  intro often
  by_contra no
  have zero i : f (read i x) = 0 :=
    Set.indicator_of_notMem (fun h => no ⟨i,h⟩) _
  have lim : Tendsto (fun n => loss + ∑ i, w i * average μ K (D n (read i x)))
      atTop (𝓝 (loss + ∑ i, w i * f (read i x))) :=
    tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ => (hx i).const_mul (w i))
  simp only [zero, mul_zero, Finset.sum_const_zero, add_zero] at lim
  exact often ((lim.eventually (gt_mem_nhds gap)).mono fun _ h => not_lt.mpr (le_of_lt h))

/-- The missed part of a box is charged only once. Transports may vary
with the level and tuple. Their conditional laws on the sources suffice. -/
theorem source_bound [Fintype ι] (K : Set Ω) (S C : ι → Set Ω)
    (hs : ∀ i, 0 < μ.real (S i)) (g : Ω → Ω)
    (law : ∀ i, average μ (g ⁻¹' K) (S i) = average μ K (C i)) :
    μ.real (g ⁻¹' K) ≤ μ.real (⋃ i, S i)ᶜ + ∑ i, μ.real (S i) * average μ K (C i) := by
  have incl : g ⁻¹' K ⊆ (⋃ i, S i)ᶜ ∪ ⋃ i, S i ∩ g ⁻¹' K := by
    intro x hx
    by_cases h : x ∈ ⋃ i, S i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact .inr (mem_iUnion.mpr ⟨i, hi, hx⟩)
    exact .inl h
  refine (measureReal_mono incl).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((measureReal_iUnion_fintype_le _).trans ?_)))
  apply le_of_eq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← law i, average, mul_div_cancel₀ _ (hs i).ne']

/-- In the simultaneous compression argument the event avoiding all
configurations is null. There is no measurable choice of the moves in
the hypotheses, and the same move has to work for every source. -/
theorem no_escape [Fintype ι] (ν : Measure X) (read : ι → X → Ω)
    (nonsingular : ∀ i, QuasiMeasurePreserving (read i) ν μ)
    (gen : (⨆ n, F n) = m) (K : Set Ω) (hK : MeasurableSet K)
    (D : ℕ → Ω → Set Ω) (cells : ∀ n x, MeasurableSet[F n] (D n x))
    (pos : ∀ n x, 0 < μ.real (D n x))
    (atom : ∀ n x A, MeasurableSet[F n] A → x ∈ A → D n x ⊆ A)
    (S : ι → Set Ω) (hs : ∀ i, 0 < μ.real (S i))
    {a : ℝ} (cover : μ.real (⋃ i, S i)ᶜ < a)
    (E : Set X) (avoid : ∀ x ∈ E, ∀ i, read i x ∉ K)
    (moves : ∀ x ∈ E, ∃ᶠ n in atTop, ∃ g : Ω → Ω, a < μ.real (g ⁻¹' K) ∧
      ∀ i, average μ (g ⁻¹' K) (S i) = average μ K (D n (read i x))) :
    ν E = 0 := by
  apply compl_mem_ae_iff.mp
  filter_upwards [simultaneous μ F ν read nonsingular gen K hK D cells pos atom
    (fun i => μ.real (S i)) cover] with x hit
  intro hx
  have someHit := hit ((moves x hx).mono fun n hn => by
    obtain ⟨g, large, law⟩ := hn
    exact large.trans_le (source_bound μ K S (fun i => D n (read i x)) hs g law))
  obtain ⟨i, hi⟩ := someHit
  exact avoid x hx i hi

end InfinitaryCombinatorics.Formalizations.UniversalNull.Synchronous
