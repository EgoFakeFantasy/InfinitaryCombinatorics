import Formalizations.UniversalNull.PairTable
import Formalizations.UniversalNull.CoverNames
import Formalizations.UniversalNull.ListingNames

/-! The relation with a singleton row at every label covers the real
line. Choice in the quotient selects one label per point, and row
uniqueness makes this selection injective. -/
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

variable {B : Type u} [CompleteBooleanAlgebra B] {J : Type}

def oneReal (x : ℕ → B) : RealFamily B where
  val y := sameBits y x
  change y z := by
    apply Boolean.le_of_points
    intro U h
    rw [U.inf,← bitSet_eq,← bitSet_eq,← U.eq,← U.eq] at h
    rw [← bitSet_eq,← U.eq]
    exact h.1.symm.trans h.2

theorem oneReal_hit (U : Viewer B) (f : J → ℕ → B) (j : J) (x : ℕ → B) :
    EdgeRel_d U.model (U.proj (indexedName (oneReal ∘ f))) (U.proj (letter B j))
      (U.proj (bitSet x)) ↔ U.proj (bitSet x) = U.proj (bitSet (f j)) := by
  rw [← row_point,row_indexed,RealFamily.archive_point,U.eq,bitSet_eq]
  rfl

theorem oneReal_functional (f : J → ℕ → B) :
    ∀ U : Viewer B, ∀ i, U.model.mem i (U.proj (labelsName B J)) →
      ∀ x, U.model.mem x (U.proj (powerName B)) →
        ∀ y, U.model.mem y (U.proj (powerName B)) →
          EdgeRel_d U.model (U.proj (indexedName (oneReal ∘ f))) i x →
          EdgeRel_d U.model (U.proj (indexedName (oneReal ∘ f))) i y → x = y := by
  refine every_label (B := B) J ?_ ?_
  · intro; visible_names
  intro j U x m y k
  obtain ⟨a,rfl⟩ := U.all_bitSets m
  obtain ⟨b,rfl⟩ := U.all_bitSets k
  rw [oneReal_hit,oneReal_hit]
  exact fun e d => e.trans d.symm

theoremₛ size_by_relation {M : Structure.{u}} (Z : M.Models ZFC) {P J F}
    (a : ∀ x, M.mem x P → ∃ i, M.mem i J ∧ EdgeRel_d M F i x)
    (b : ∀ i, M.mem i J → ∀ x, M.mem x P → ∀ y, M.mem y P →
      EdgeRel_d M F i x → EdgeRel_d M F i y → x = y) :
    M.CardinalLessOrEqual (kpair_interpretation_l M Z.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z)))) P J := by
  let r := kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z)))
  let ρ := (Definable.nilEnv P).push F
  let φ : BinarySchema 1 := {code := closedₛ edgeRel_m (.bound 2) .newest (.bound 1)}
  have read x i : φ.denote ρ x i ↔ EdgeRel_d M F i x :=
    readₛ edgeRel_sat_l M Z.1 ((ρ.push x).push i) (.bound 2) .newest (.bound 1)
  obtain_dep ⟨G,k,h⟩ := ZFC.uniformize_formula_l r Z φ ρ (X := P) (Y := J) (by
    intro x m
    obtain_dep ⟨i,g,d⟩ := a x m
    exact ⟨i,g,(read x i).mpr d⟩)
  exact ⟨G,k,fun x y i c d => b i (k.output_mem_of_pairMember c)
    x (k.input_mem_of_pairMember c) y (k.input_mem_of_pairMember d)
    ((read _ _).mp (h _ _ c)) ((read _ _).mp (h _ _ d))⟩

theorem ReadsEveryReal.internal (h : ReadsEveryReal B J) (U : Viewer B) :
    U.model.CardinalLessOrEqual U.modelPair (U.proj (powerName B)) (U.proj (labelsName B J)) := by
  obtain ⟨f,g⟩ := h
  refine size_by_relation U.models_zfc ?_ (oneReal_functional f U)
  intro x k
  obtain ⟨a,rfl⟩ := U.all_bitSets k
  rw [← union_point,RealFamily.archive_point,familyRows_indexed]
  change U.holds (⨆ j, sameBits a (f j))
  rw [g]
  exact U.top

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
