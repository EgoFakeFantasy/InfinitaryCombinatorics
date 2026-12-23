import Formalizations.UniversalNull.PartitionCuts

/-! Binary decoding commutes with base change. Suprema are formed by
joining each threshold in the complete base before decoding. In general
the thresholds of that supremum need not equal those individual joins. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open MeasurableSpace ProbabilityTheory Synchronous DiagonalDensity
variable {Ω : Type*} [MeasurableSpace Ω] [CountablyGenerated Ω]
    {M A : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra A]

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

def cuts (b : Rand μ M) : Part Ω → M :=
  cut μ (event_rep _ b).choose_spec.choose

theorem cuts_event {E : Set (Point M × Ω)} (m : MeasurableSet E) :
    cuts μ (event _ E m) = cut μ m := by
  have eq := (event_rep _ (event (order μ M) E m)).choose_spec.choose_spec
  exact le_antisymm (cut_mono μ eq.le) (cut_mono μ eq.ge)

theorem cuts_mono : Monotone (cuts μ (M := M)) := by
  intro v w h
  obtain ⟨E,m,rfl⟩ := event_rep _ v
  obtain ⟨F,n,rfl⟩ := event_rep _ w
  rw [cuts_event,cuts_event]
  exact cut_mono μ h

theorem decode_cuts (b : Rand μ M) : decoded μ (cuts μ b) = b := by
  obtain ⟨E,m,rfl⟩ := event_rep _ b
  rw [cuts_event,decoded_cut]

def profile (s : Set (Rand μ M)) : Part Ω → M :=
  fun d => ⨆ b ∈ s, cuts μ b d

theorem lub (s : Set (Rand μ M)) : IsLUB s (decoded μ (profile μ s)) := by
  constructor
  · intro b hb
    rw [← decode_cuts μ b]
    exact decoded_mono μ fun d => le_iSup_of_le b (le_iSup_of_le hb le_rfl)
  intro b hb
  rw [← decode_cuts μ b]
  exact decoded_mono μ fun d => iSup₂_le fun v h => cuts_mono μ (hb h) d

variable (i : CompleteLatticeHom M A)

omit [IsProbabilityMeasure μ] in
theorem lift_decode (u : Part Ω → M) :
    lift μ i (decoded μ u) = decoded μ (fun d => i (u d)) := rfl

theorem lift_cut {E : Set (Point M × Ω)} (m : MeasurableSet E) (d : Part Ω) :
    cut μ (change_meas i m) d = i (cut μ m d) := by
  have e : ∀ᶠ y in residual (Point A), y (cut μ (change_meas i m) d) ↔ y (i (cut μ m d)) := by
    filter_upwards [cut_spec μ (change_meas i m) d,
      (residual_pull i.toBoundedLatticeHom _ (Relative.proj_gc i)).eventually
        (cut_spec μ m d)] with y hy h
    exact hy.trans h.symm
  exact le_antisymm ((trace_residual_le _ _).mp (e.mono fun _ h => h.mp))
    ((trace_residual_le _ _).mp (e.mono fun _ h => h.mpr))

theorem lift_cuts (b : Rand μ M) (d : Part Ω) :
    cuts μ (lift μ i b) d = i (cuts μ b d) := by
  obtain ⟨E,m,rfl⟩ := event_rep _ b
  rw [lift_eq,cuts_event,cuts_event,lift_cut]

theorem lift_profile (s : Set (Rand μ M)) :
    profile μ (lift μ i '' s) = fun d => i (profile μ s d) := by
  funext d
  simp only [profile,map_iSup₂,iSup_image,lift_cuts]

theorem lift_lub (s : Set (Rand μ M)) {b : Rand μ M} (sup : IsLUB s b) :
    IsLUB (lift μ i '' s) (lift μ i b) := by
  rw [sup.unique (lub μ s),lift_decode,← lift_profile]
  exact lub μ _

theorem cuts_injective (hi : Function.Injective i) : Function.Injective (lift μ i) := by
  intro v w h
  rw [← decode_cuts μ v,← decode_cuts μ w]
  congr 1
  funext d
  apply hi
  rw [← lift_cuts,← lift_cuts,h]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
