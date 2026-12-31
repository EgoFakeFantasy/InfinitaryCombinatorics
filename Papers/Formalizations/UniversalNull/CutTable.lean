import Formalizations.UniversalNull.ProbabilityCuts
import Formalizations.UniversalNull.OrdinaryUnion

/-! Names for all rational comparisons. The validity test is local
to a Boolean condition. Only the dyadic rows enter the forcing
construction. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace
variable {M : Type u} [CompleteBooleanAlgebra M] {μ : Measure Bits}

structure CutTable (M : Type u) where
  val : Window → ℚ → M

def CutTable.profile (t : CutTable M) (x : Point M) : LawCuts :=
  fun W q => x (t.val W q)

def CutTable.Valid (t : CutTable M) (v : M) :=
  ∀ᶠ x in residual (Point M), x v → CutValid (t.profile x)

def CutTable.bounds (t : CutTable M) : WindowBound M :=
  ⟨fun j W => t.val W (precision j)⟩

theorem CutTable.bounds_read {t : CutTable M} {x : Point M}
    [IsFiniteMeasure μ] (h : t.profile x = lawCuts μ) : t.bounds.Reads x μ := by
  intro j W
  change t.profile x W (precision j) ↔ _
  rw [h,lawCuts_precision]

theorem CutTable.Valid.diffuse {t : CutTable M} (h : t.Valid ⊤) :
    t.bounds.Diffuse := by
  filter_upwards [h] with x g
  obtain ⟨ν,o,n,e⟩ := (g (by simp)).realize
  exact ⟨ν,o,n,CutTable.bounds_read e⟩

open Classical in
def CutTable.fixed (M : Type u) [CompleteBooleanAlgebra M] (μ : Measure Bits) :
    CutTable M := ⟨fun W q => if lawCuts μ W q then ⊤ else ⊥⟩

theorem CutTable.fixed_profile (μ : Measure Bits) (x : Point M) :
    (CutTable.fixed M μ).profile x = lawCuts μ := by
  funext W q
  simp only [CutTable.profile,CutTable.fixed]
  split <;> simp_all

theorem CutTable.fixed_valid (M : Type u) [CompleteBooleanAlgebra M]
    (μ : Measure Bits) [IsProbabilityMeasure μ] [NoAtoms μ] : (CutTable.fixed M μ).Valid ⊤ :=
  Eventually.of_forall fun x _ => by rw [CutTable.fixed_profile]; exact lawCuts_valid _

theorem CutTable.fixed_bounds (M : Type u) [CompleteBooleanAlgebra M]
    (μ : Measure Bits) [IsFiniteMeasure μ] :
    (CutTable.fixed M μ).bounds = WindowBound.constant M μ := by
  classical
  apply WindowBound.unique
  intro j W
  simp [CutTable.bounds,CutTable.fixed,WindowBound.constant,lawCuts_precision]

theorem CutTable.patch (t : CutTable M) {v : M} (h : t.Valid v) :
    ∃ s : CutTable M, s.Valid ⊤ ∧ ∀ W q, v ⊓ s.val W q = v ⊓ t.val W q := by
  let a := CutTable.fixed M cantorHaar
  -- Keep the old table only on v.
  let r : CutTable M := ⟨fun W q => v ⊓ t.val W q ⊔ vᶜ ⊓ a.val W q⟩
  refine ⟨r,?_,fun W q => by
    simp only [r,inf_sup_left,← inf_assoc,inf_idem,inf_compl_eq_bot,bot_inf_eq,sup_bot_eq]⟩
  haveI : NoAtoms cantorHaar := CutLaw.diffuse fairLaw
  filter_upwards [h] with x g _
  by_cases k : x v
  · have e : r.profile x = t.profile x := by
      funext W q
      simp [profile,r,SupHomClass.map_sup,InfHomClass.map_inf,map_compl',k]
    rw [e]; exact g k
  have e : r.profile x = a.profile x := by
    funext W q
    simp [profile,r,SupHomClass.map_sup,InfHomClass.map_inf,map_compl',k]
  rw [e,CutTable.fixed_profile]
  exact lawCuts_valid _

theorem CantorCode.cut_table (P : CantorCode M) (μ : Measure Bits)
    [IsProbabilityMeasure μ]
    (d : ∀ᶠ x in residual (Point M), NoAtoms (μ.map (P.val x))) :
    ∃ t : CutTable M, t.Valid ⊤ ∧
      ∀ᶠ x in residual (Point M), t.bounds.Reads x (μ.map (P.val x)) := by
  letI := countable_windows
  have e (W : Window) (q : ℚ) :
      MeasurableSet {x | lawCuts (μ.map (P.val x)) W q} :=
    measurableSet_le (P.meas_mass μ W).ennreal_toReal measurable_const
  choose v k using fun W q => trace_rep _ (e W q)
  let t : CutTable M := ⟨v⟩
  have g : ∀ᶠ x in residual (Point M), t.profile x = lawCuts (μ.map (P.val x)) := by
    filter_upwards [eventually_countable_forall.mpr fun W =>
      eventually_countable_forall.mpr (k W)] with x b
    exact funext fun W => funext fun q => propext (b W q)
  haveI (x : Point M) : IsProbabilityMeasure (μ.map (P.val x)) :=
    ⟨by rw [Measure.map_apply (P.val x).continuous.measurable MeasurableSet.univ,
      preimage_univ,measure_univ]⟩
  refine ⟨t,?_,g.mono fun _ l => CutTable.bounds_read l⟩
  filter_upwards [d,g] with x a b _
  rw [b]
  exact lawCuts_valid _

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
