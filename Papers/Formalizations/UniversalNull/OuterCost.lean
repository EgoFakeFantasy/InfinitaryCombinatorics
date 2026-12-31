import Mathlib.MeasureTheory.Measure.Real
import Formalizations.UniversalNull.OpenIntersections
import Formalizations.UniversalNull.SmallFamilies

/-! Real-valued outer mass from the open codes of a standard world.
All sets in the estimates may be nonmeasurable. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)


open TopologicalSpace Cardinal SetIdeal Invariants

open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal

open YesMetaZFC.Model.Forcing

variable (V : StandardWorld.{u}) (μ : Measure Bits)

def StandardWorld.cost (X : Set Bits) : ℝ := (V.outer μ X).toReal

def StandardWorld.price (X : V.model.Domain) : ℝ := V.cost μ (V.traceBits X)

theorem StandardWorld.open_univ : V.codedOpen univ := by
  obtain ⟨S,h⟩ := V.finite_set (fun _ : Unit => V.win ⊤)
  refine (V.codedOpen_iff _).mpr ⟨S,eq_univ_of_forall fun x => ?_⟩
  exact (V.open_mem S x).mpr ⟨⊤,(h _).mpr ⟨(),rfl⟩,trivial⟩

theorem StandardWorld.union_open {O L} (a : V.codedOpen O) (b : V.codedOpen L) :
    V.codedOpen (O ∪ L) := by
  obtain ⟨R,rfl⟩ := (V.codedOpen_iff _).mp a
  obtain ⟨S,rfl⟩ := (V.codedOpen_iff _).mp b
  obtain ⟨T,e⟩ := KP.exists_pair V.kp R S
  obtain ⟨A,g⟩ := KP.exists_union V.kp T
  refine (V.codedOpen_iff _).mpr ⟨A,Set.ext fun x => ?_⟩
  rw [mem_union,V.open_mem,V.open_mem,V.open_mem]
  constructor
  · rintro ⟨W,m,d⟩
    obtain ⟨K,k,hkw⟩ := (g _).mp m
    rcases (e K).mp k with rfl|rfl
    · exact .inl ⟨W,hkw,d⟩
    exact .inr ⟨W,hkw,d⟩
  rintro (⟨W,m,d⟩|⟨W,m,d⟩)
  · exact ⟨W,(g _).mpr ⟨R,(e _).mpr (.inl rfl),m⟩,d⟩
  exact ⟨W,(g _).mpr ⟨S,(e _).mpr (.inr rfl),m⟩,d⟩

variable [IsProbabilityMeasure μ]

theorem StandardWorld.outer_finite (X : Set Bits) : V.outer μ X ≠ ∞ :=
  ne_top_of_le_ne_top (measure_ne_top _ _) (V.outer_le μ V.open_univ (subset_univ X))

theorem StandardWorld.cost_eq_zero {X} : V.cost μ X = 0 ↔ V.outer μ X = 0 := by
  rw [StandardWorld.cost,ENNReal.toReal_eq_zero_iff]
  simp only [V.outer_finite μ,or_false]

theorem StandardWorld.cost_mono {X Y} (h : X ⊆ Y) :
    V.cost μ X ≤ V.cost μ Y :=
  (ENNReal.toReal_le_toReal (V.outer_finite μ _) (V.outer_finite μ _)).mpr
    (V.outer_mono μ h)

theorem StandardWorld.cost_le {X O} (c : V.codedOpen O) (s : X ⊆ O) :
    V.cost μ X ≤ μ.real O :=
  (ENNReal.toReal_le_toReal (V.outer_finite μ _) (measure_ne_top μ _)).mpr
    (V.outer_le μ c s)

theorem StandardWorld.cost_bounds (X) : 0 ≤ V.cost μ X ∧ V.cost μ X ≤ 1 :=
  ⟨ENNReal.toReal_nonneg,by simpa using V.cost_le μ V.open_univ (subset_univ X)⟩

theorem StandardWorld.cost_approx {X : Set Bits} {c : ℝ} (h : V.cost μ X < c) :
    ∃ O, V.codedOpen O ∧ X ⊆ O ∧ μ.real O < c := by
  have e : V.outer μ X < ENNReal.ofReal c :=
    (ENNReal.lt_ofReal_iff_toReal_lt (V.outer_finite μ _)).mpr h
  obtain ⟨O,k⟩ := iInf_lt_iff.mp e
  exact ⟨O.val,O.property.1,O.property.2,
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top μ _)).mp k⟩

theorem StandardWorld.cost_submodular (X Y : Set Bits) :
    V.cost μ (X ∪ Y) + V.cost μ (X ∩ Y) ≤ V.cost μ X + V.cost μ Y := by
  apply le_of_forall_pos_le_add
  intro ε h
  obtain ⟨O,a,b,m⟩ := V.cost_approx μ (X := X) (c := V.cost μ X + ε/2) (by linarith)
  obtain ⟨L,c,d,n⟩ := V.cost_approx μ (X := Y) (c := V.cost μ Y + ε/2) (by linarith)
  have e := V.cost_le μ (V.union_open a c) (union_subset_union b d)
  have f := V.cost_le μ (V.inter_open a c) (inter_subset_inter b d)
  linarith [measureReal_union_add_inter (μ := μ) (s := O) (V.open_actual c).measurableSet]

theorem StandardWorld.price_space : V.price μ V.P = 1 := by
  rw [StandardWorld.price,StandardWorld.cost,V.full_mass,ENNReal.toReal_one]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
