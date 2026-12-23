import Formalizations.UniversalNull.RandomEvents
import Mathlib.Probability.Process.PartitionFiltration

/-! A countable presentation for arbitrary countably generated inputs.
Zero-mass atoms are discarded separately at each level. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open MeasurableSpace ProbabilityTheory Synchronous DiagonalDensity
variable {Ω : Type*} [MeasurableSpace Ω] [CountablyGenerated Ω]
    {M A : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra A]

abbrev Part (Ω : Type*) [MeasurableSpace Ω] [CountablyGenerated Ω] :=
  Σ n, ↥(countablePartition Ω n)

def block (n : ℕ) (w : Ω) : Part Ω :=
  ⟨n,_,countablePartitionSet_mem n w⟩

theorem block_atom (n : ℕ) (w : Ω) (E : Set Ω)
    (m : MeasurableSet[countableFiltration Ω n] E) (hw : w ∈ E) :
    countablePartitionSet n w ⊆ E := by
  obtain ⟨S,hS,rfl⟩ := (measurableSet_generateFrom_countablePartition_iff n E).mp m
  obtain ⟨t,ht,wt⟩ := mem_sUnion.mp hw
  rw [countablePartitionSet_of_mem (hS ht) wt]
  exact subset_sUnion_of_mem ht

def decode (u : Part Ω → M) :=
  {z : Point M × Ω | ∀ᶠ n in atTop, z.1 (u (block n z.2))}

theorem decode_meas (u : Part Ω → M) : MeasurableSet (decode u) := by
  have each (n : ℕ) : MeasurableSet {z : Point M × Ω | z.1 (u (block n z.2))} := by
    convert MeasurableSet.iUnion (fun c : countablePartition Ω n =>
      (trace_open (u ⟨n,c⟩)).measurableSet.prod (measurableSet_countablePartition n c.property)) using 1
    ext z
    constructor
    · intro hz
      exact mem_iUnion.mpr ⟨(block n z.2).2,hz,mem_countablePartitionSet n z.2⟩
    intro hz
    obtain ⟨c,hc,hw⟩ := mem_iUnion.mp hz
    have eq : block n z.2 = ⟨n,c⟩ := by
      apply congrArg (fun t : countablePartition Ω n => (⟨n,t⟩ : Part Ω))
      exact Subtype.ext (countablePartitionSet_of_mem c.property hw)
    change z.1 (u (block n z.2))
    rw [eq]
    exact hc
  simp only [decode,eventually_atTop,ofPred_exists,ofPred_forall]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => each j

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem block_pos : ∀ᵐ w ∂μ, ∀ n, 0 < μ.real (countablePartitionSet n w) := by
  have test (d : Part Ω) : ∀ᵐ w ∂μ, w ∈ d.2.val → 0 < μ.real d.2.val := by
    by_cases h : μ d.2.val = 0
    · exact (show ∀ᵐ w ∂μ, w ∉ d.2.val from compl_mem_ae_iff.mpr h).mono
        fun _ no k => (no k).elim
    exact Eventually.of_forall fun _ _ => ENNReal.toReal_pos h (measure_ne_top _ _)
  filter_upwards [eventually_countable_forall.mpr test] with w hw
  exact fun n => hw (block n w) (mem_countablePartitionSet _ _)

theorem recover (K : Set Ω) (m : MeasurableSet K) :
    ∀ᵐ w ∂μ, (∀ᶠ n in atTop, (1:ℝ)/2 < average μ K (countablePartitionSet n w)) ↔ w ∈ K := by
  let f := K.indicator (fun _ => (1 : ℝ))
  have hf : Integrable f μ := (integrable_const (1 : ℝ)).indicator m
  have hm : StronglyMeasurable[⨆ n, countableFiltration Ω n] f := by
    rw [iSup_countableFiltration]
    exact stronglyMeasurable_const.indicator m
  filter_upwards [hf.tendsto_ae_condExp (ℱ := countableFiltration Ω) hm,block_pos μ] with w hw pw
  have t : Tendsto (fun n => average μ K (countablePartitionSet n w)) atTop (𝓝 (f w)) :=
    hw.congr fun n => (cell_value μ (countableFiltration Ω) m n w
      (measurableSet_countableFiltration_countablePartitionSet n w) (pw n) (block_atom n w)).symm
  by_cases h : w ∈ K
  · exact iff_of_true (t.eventually (lt_mem_nhds (by simp [f,h]; norm_num))) h
  refine iff_of_false (fun z => ?_) h
  obtain ⟨n,p,q⟩ := (z.and (t.eventually (gt_mem_nhds (a := (1:ℝ)/2) (by simp [f,h])))).exists
  exact lt_asymm p q

def high (E : Set (Point M × Ω)) (d : Part Ω) :=
  {x | (1:ℝ)/2 < average μ (fibre E x) d.2.val}

theorem high_meas {E : Set (Point M × Ω)} (m : MeasurableSet E) (d : Part Ω) :
    MeasurableSet (high μ E d) :=
  measurableSet_lt measurable_const (mass_measurable m (measurableSet_countablePartition _ d.2.property))

def cut {E : Set (Point M × Ω)} (m : MeasurableSet E) (d : Part Ω) : M :=
  truthInv M (event _ _ (high_meas μ m d))

theorem cut_spec {E : Set (Point M × Ω)} (m : MeasurableSet E) (d : Part Ω) :
    ∀ᶠ x in residual (Point M), x (cut μ m d) ↔ x ∈ high μ E d := by
  have e : event (residual (Point M)) _ (trace_open (cut μ m d)).measurableSet =
      event _ _ (high_meas μ m d) := (stoneTruth M).apply_symm_apply _
  exact (((event_le _).mp e.le).and ((event_le _).mp e.ge)).mono fun _ h => ⟨h.1,h.2⟩

def decoded (u : Part Ω → M) : Rand μ M := event _ _ (decode_meas u)

omit [IsProbabilityMeasure μ] in
theorem decoded_mono {u v : Part Ω → M} (h : u ≤ v) : decoded μ u ≤ decoded μ v :=
  (event_le _).mpr (Eventually.of_forall fun z hz =>
    Eventually.mono hz fun n hn => (trace_le _ _).mpr (h (block n z.2)) hn)

theorem decoded_cut {E : Set (Point M × Ω)} (m : MeasurableSet E) :
    decoded μ (cut μ m) = event _ E m := by
  have k : ∀ᶠ x in residual (Point M), ∀ᵐ w ∂μ, (x,w) ∈ decode (cut μ m) ↔ (x,w) ∈ E := by
    filter_upwards [eventually_countable_forall.mpr (cut_spec μ m)] with x hx
    filter_upwards [recover μ (fibre E x) (m.preimage measurable_prodMk_left)] with w hw
    apply Iff.trans _ hw
    exact eventually_congr (Eventually.of_forall fun n => hx (block n w))
  exact le_antisymm (eventually_curry_iff.mpr (k.mono fun _ h => h.mono fun _ g => g.mp))
    (eventually_curry_iff.mpr (k.mono fun _ h => h.mono fun _ g => g.mpr))

theorem cut_mono {E F : Set (Point M × Ω)} {m : MeasurableSet E} {n : MeasurableSet F}
    (h : event (order μ M) E m ≤ event _ F n) : cut μ m ≤ cut μ n := by
  intro d
  apply (trace_residual_le _ _).mp
  filter_upwards [cut_spec μ m d,cut_spec μ n d,
    eventually_curry_iff.mp ((event_le _).mp h)] with x hm hn hx
  intro k
  apply hn.mpr
  change (1:ℝ)/2 < average μ (fibre F x) d.2.val
  apply lt_of_lt_of_le (show (1:ℝ)/2 < average μ (fibre E x) d.2.val from hm.mp k)
  apply div_le_div_of_nonneg_right _ measureReal_nonneg
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hx] with w hw
  exact fun l => ⟨l.1,hw l.2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
