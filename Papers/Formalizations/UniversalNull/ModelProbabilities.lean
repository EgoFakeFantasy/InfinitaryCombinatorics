import Formalizations.UniversalNull.CodedOpen
import Formalizations.UniversalNull.RigidLaws

/-! Every code satisfying the probability predicate realizes exactly
one actual atomless Borel probability. All codes and all covering rows
are drawn from the same model. -/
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

variable {U : StandardWorld.{u}} {μ ν : Measure Bits}
variable (r : Ruler U)

def Ruler.codedMeasure (μ : Measure Bits) := ∃ t, r.cuts t = lawCuts μ

def Ruler.universal (X : Set Bits) := ∀ μ : Measure Bits, IsProbabilityMeasure μ →
  NoAtoms μ → r.codedMeasure μ → U.outer μ X = 0

theorem lawCuts_le [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : lawCuts μ = lawCuts ν)
    (W : Window) : μ (W : Set Bits) ≤ ν (W : Set Bits) := by
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
  by_contra! e
  obtain ⟨q,k,p⟩ := exists_rat_btwn e
  have a : lawCuts ν W q := k.le
  rw [← h] at a
  exact p.not_ge a

theorem lawCuts_unique [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : lawCuts μ = lawCuts ν) : μ = ν := by
  apply ext_of_generate_finite clopenRing clopen_generate clopen_ring.isSetSemiring.isPiSystem
  · intro s hs
    exact le_antisymm (lawCuts_le h ⟨s,hs⟩) (lawCuts_le h.symm ⟨s,hs⟩)
  simp

theorem Ruler.measure_test (t : U.model.Domain) :
    Probability_d U.model U.w U.P U.C r.D r.L r.A r.z r.o r.d t ↔
      ∃! μ : Measure Bits, IsProbabilityMeasure μ ∧ NoAtoms μ ∧ r.cuts t = lawCuts μ := by
  rw [r.probability_test,cutValid_iff]
  refine ⟨?_,ExistsUnique.exists⟩
  rintro ⟨μ,a,b,e⟩
  refine ⟨μ,⟨a,b,e⟩,?_⟩
  rintro ν ⟨o,_,k⟩
  exact lawCuts_unique (k.symm.trans e)

theorem Ruler.open_layer [IsFiniteMeasure μ] {t} (e : r.cuts t = lawCuts μ)
    (X S : U.model.Domain) (j : ℕ) :
    Layer_d U.model U.P U.C U.E r.D r.d t X (U.nat j) S ↔
      U.basisRow S ∧ U.traceBits X ⊆ U.openRow S ∧ μ (U.openRow S) ≤ budget j := by
  rw [r.layer_test,e]
  constructor
  · rintro ⟨z,a,k,h⟩
    refine ⟨⟨z,a⟩,fun x l => (U.open_mem S x).mpr (h x l),?_⟩
    rw [U.open_mass ⟨z,a⟩]
    exact iSup_le fun W => (lawCuts_precision μ j _).mp (k W.val W.property)
  rintro ⟨⟨z,a⟩,l,h⟩
  rw [U.open_mass ⟨z,a⟩] at h
  exact ⟨z,a,fun W m => (lawCuts_precision μ j W).mpr ((le_iSup
    (fun T : U.traceRow S => μ (T.val : Set Bits)) ⟨W,m⟩).trans h),
    fun x p => (U.open_mem S x).mp (l p)⟩

theorem Ruler.outer_iff [IsFiniteMeasure μ] {t} (e : r.cuts t = lawCuts μ)
    (X : U.model.Domain) :
    Outer_d U.model U.w U.P U.C U.E r.D r.d t X ↔
      U.model.MemberSubset X U.P ∧ U.outer μ (U.traceBits X) = 0 := by
  unfold Outer_d
  rw [StandardWorld.forall_nat,U.outer_zero]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  constructor
  · rintro ⟨S,h⟩
    obtain ⟨a,b,c⟩ := (r.open_layer e X S j).mp h
    exact ⟨_,⟨S,a,rfl⟩,b,c⟩
  rintro ⟨_,⟨S,a,rfl⟩,b,c⟩
  exact ⟨S,(r.open_layer e X S j).mpr ⟨a,b,c⟩⟩

theorem Ruler.universal_iff (X : U.model.Domain) :
    AllLaws_d U.model U.w U.P U.C U.E r.D r.L r.A r.z r.o r.d X ↔
      U.model.MemberSubset X U.P ∧ r.universal (U.traceBits X) := by
  apply and_congr_right
  intro s
  constructor
  · rintro k μ a b ⟨t,e⟩
    exact ((r.outer_iff e X).mp (k t ((r.probability_test t).mpr
      ((cutValid_iff _).mpr ⟨μ,a,b,e⟩)))).2
  intro k t h
  obtain ⟨μ,a,b,e⟩ := ((r.measure_test t).mp h).exists
  exact (r.outer_iff e X).mpr ⟨s,k μ a b ⟨t,e⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
