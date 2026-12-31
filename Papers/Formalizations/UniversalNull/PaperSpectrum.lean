import Formalizations.UniversalNull.DomComparison
import Formalizations.UniversalNull.BoundCoding
import Formalizations.UniversalNull.LowerDom
import Formalizations.UniversalNull.MinimumConclusion

/-! All seven cardinal values on the same Boolean completion. The
cofinality step and the translation between the two forms of universal
nullity use the original project theorems. -/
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
open InfinitaryCombinatorics.Forcing.Boolean
open InfinitaryCombinatorics.CountableSupport.Values

theorem Viewer.full_spectrum {B : Type} [CompleteBooleanAlgebra B] (U : Viewer B)
    (names : ReadsEveryReal B TagIndex) (domination : NoDom B CoverIndex)
    (h : MinimumSpectrum_d U.pairs) : MeasureSeparation_d U.pairs := by
  obtain ⟨w,P,a,k,c,hw,hp,one,two,three,lo,hi,non,ct,cov,ak,kc⟩ := h
  have e : w = U.proj omegaPacket := U.extensional.eq_of_same_members _ _ fun x =>
    ⟨hw.2 _ U.omega_packet.1 x,U.omega_packet.2 _ hw.1 x⟩
  subst w
  have p : P = U.proj (powerName B) := U.extensional.eq_of_same_members _ _ fun x =>
    (hp x).trans (U.powerName_power x).symm
  subst P
  have Z := U.models_zfc
  have sa := hartogs_successor Z one (hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l Z)))
  have sk := hartogs_successor Z two one.1
  have sc := hartogs_successor Z three two.1
  obtain ⟨g,s⟩ := tag_lists
  have le := list_index_lower Z hw one two kc ct (Viewer.pair_table U s) (names.internal U)
  have dom := lower_dom_mono Z (domination.internal U) le
  exact ⟨_,_,a,k,c,⟨hw,hp,sa,sk,sc,ct⟩,lo,hi,non,cov,ak,kc,
    large_cofinality Z hw hp sc ct dom⟩

theorem measure_separation_of {B : Type} [CompleteBooleanAlgebra B]
    (names : ReadsEveryReal B TagIndex) (domination : NoDom B CoverIndex)
    (minimum : Boolean.sentence B minimumSpectrum = ⊤) :
    Boolean.sentence B measureSeparation = ⊤ := by
  apply top_unique
  apply Boolean.le_of_points
  intro U _
  have g := (U.sentence_iff _).mpr
    (show U.holds (Boolean.sentence B minimumSpectrum) by
      rw [minimum]; exact U.top)
  apply (U.sentence_iff _).mp
  rw [Structure.satisfiesSentence_iff] at g ⊢
  intro f
  exact (measureSeparation_sat_l U.pairs U.extensional ⟨Fin.elim0,f⟩).mpr
    (Viewer.full_spectrum U names domination ((minimumSpectrum_sat_l U.pairs U.extensional
      ⟨Fin.elim0,f⟩).mp (g f)))

variable (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    (step : (2 : Cardinal.{0}) ^ 𝔠 = Order.succ (𝔠 : Cardinal.{0}))
include ch step

theorem set_measure_separation : Boolean.sentence SetAlgebra measureSeparation = ⊤ :=
  measure_separation_of set_reads_all set_no_dom (set_spectrum_top ch step)

theorem paper_consistency :
    Consistent (YesMetaZFC.SetTheory.Theory.insert measureSeparation ZFC) :=
  Boolean.zfc_consistent_insert (B := SetAlgebra) (s := measureSeparation) (by
    rw [set_measure_separation ch step]
    exact set_proper)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
