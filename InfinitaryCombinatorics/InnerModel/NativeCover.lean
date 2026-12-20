import InfinitaryCombinatorics.InnerModel.SmallFamilies
import InfinitaryCombinatorics.InnerModel.CoverSentence
import InfinitaryCombinatorics.PCF.CoverCharacterization

/-! # From the object theorem to pseudopowers in the original universe

The comparison is two-sided at the level of a particular family, then
at the level of existential quantification over families, and finally
for the sentence. Only the full small-graph universe is used for this
readback. Arbitrary structures were used to prove the derivation.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u
open PCF
variable {κ μ ν : Cardinal.{u}}

/-- The code of a given family retains its cardinal bound, member sizes
and all requests, including subsets chosen inside the model. -/
theorem blockFamily_iff (P : Set (Set (Point κ))) :
    BlockFamily (pairs zf) (ordinals.val κ.ord) (ordinals.val μ.ord)
      (ordinals.val ν.ord) (family P) ↔
    #P ≤ ν ∧ (∀ Y ∈ P, #Y ≤ μ) ∧ ∀ X : Set (Point κ), #X ≤ μ → ∃ Y ∈ P, X ⊆ Y := by
  constructor
  · rintro ⟨size, small, cover⟩
    refine ⟨((familyPresentation P).bound_iff ν).mp size, ?_, ?_⟩
    · intro Y m
      exact ((setPresentation Y).bound_iff μ).mp
        (small _ ((mem_family P _).mpr ⟨Y, m, rfl⟩)).2
    intro X hx
    obtain ⟨y, m, sub⟩ := cover _ (inOrdinal X) (((setPresentation X).bound_iff μ).mpr hx)
    obtain ⟨Y, hy, rfl⟩ := (mem_family P y).mp m
    exact ⟨Y, hy, inclusion_iff.mp sub⟩
  · rintro ⟨size, small, cover⟩
    refine ⟨((familyPresentation P).bound_iff ν).mpr size, ?_, ?_⟩
    · intro y m
      obtain ⟨Y, hy, rfl⟩ := (mem_family P y).mp m
      exact ⟨inOrdinal Y, ((setPresentation Y).bound_iff μ).mpr (small _ hy)⟩
    intro x sub hx
    let X := ordinals.row κ.ord x
    have e : subset X = x := subset_row sub
    have hX : #X ≤ μ := ((setPresentation X).bound_iff μ).mp (by rw [e]; exact hx)
    obtain ⟨Y, m, h⟩ := cover X hX
    exact ⟨subset Y, (mem_family P _).mpr ⟨Y, m, rfl⟩, by rw [← e]; exact inclusion_iff.mpr h⟩

theorem blocks_iff (hm : ℵ₀ ≤ μ) (hk : μ ≤ κ) :
    Blocks (pairs zf) (ordinals.val κ.ord) (ordinals.val μ.ord) (ordinals.val ν.ord) ↔
    CoverBound (Point κ) μ μ 2 ν := by
  rw [cover_iff_blocks hm (hk.trans_eq (mk_ord_toType κ).symm)]
  constructor
  · rintro ⟨F, h⟩
    have e := family_read (θ := κ.ord) (F := F) (fun x m => (h.2.1 x m).1)
    refine ⟨_, (blockFamily_iff (κ := κ) (μ := μ) (ν := ν)
      {X | V.mem (subset X) F}).mp ?_⟩
    rw [e]
    exact h
  rintro ⟨P, h⟩
  exact ⟨_, (blockFamily_iff P).mpr h⟩

theorem nativeUncountable (h : ℵ₀ < μ) :
    V.IsUncountableCardinal (pairs zf) (ordinals.val Ordinal.omega0) (ordinals.val μ.ord) :=
  ⟨ordinals.cardinal μ, ordinals.into (omega0_lt_ord.mpr h)⟩

theorem covering_native_iff :
    V.{u}.SatisfiesSentence covering ↔ UncountableBlocks.{u} := by
  rw [covering_iff zf]
  constructor
  · intro h κ μ hm hk
    exact (blocks_iff hm.le hk.le).mp (h _ _ _ _ ordinals.omega
      (nativeUncountable (hm.trans hk)) (nativeUncountable hm)
      (ordinals.into (ord_lt_ord.mpr hk)) (hartogs κ))
  · intro h w a b t hw ca cb ba next
    obtain rfl := hw.eq_l zf.1 ordinals.omega
    obtain ⟨κ, rfl⟩ := initial ca.1
    obtain ⟨μ, rfl⟩ := initial cb.1
    have hm := omega0_lt_ord.mp (ordinals.lt.mp cb.2)
    have hk := ord_lt_ord.mp (ordinals.lt.mp ba)
    have e := unique_hartogs next (hartogs κ)
    rw [e]
    exact (blocks_iff hm.le hk.le).mpr (h κ μ hm hk)

/-- The exact one-block sentence is a characterization of SSH. -/
theorem covering_ssh_iff :
    V.{u}.SatisfiesSentence covering ↔ ShelahStrong.{u} :=
  covering_native_iff.trans uncountableBlocks_iff

/-- The upstream inner-class hypothesis, interpreted in the full graph
universe. No assertion about the size of another model's domain occurs. -/
def HasInnerMeasurable : Prop := Im_measurable_d zf.{u}

theorem hasInnerMeasurable_iff :
    HasInnerMeasurable.{u} ↔ V.{u}.SatisfiesSentence innerMeasurable :=
  (innerMeasurable_iff zf).symm

theorem nativeModels (no : ¬ HasInnerMeasurable.{u}) :
    V.{u}.Models noMeasurableTheory :=
  models_iff.mpr ⟨sg_project_zfc, no⟩

/-- Consume the actual object-language derivation. -/
theorem ssh (no : ¬ HasInnerMeasurable.{u}) : ShelahStrong.{u} :=
  covering_ssh_iff.mp (FirstOrderSemantics.sound_l (nativeModels no) covering_derives)

theorem innerMeasurable_of_not_ssh (fail : ¬ ShelahStrong.{u}) : HasInnerMeasurable.{u} :=
  hasInnerMeasurable_iff.mpr ((implication_iff _ _).mp
    (FirstOrderSemantics.sound_l sg_project_zfc covering_failure_derives)
    ((negated_iff _).mpr fun h => fail (covering_ssh_iff.mp h)))

theorem sch (no : ¬ HasInnerMeasurable.{u}) : SingularCardinalHypothesis.{u} :=
  (ssh no).sch

theorem innerMeasurable_of_not_sch (fail : ¬ SingularCardinalHypothesis.{u}) :
    HasInnerMeasurable.{u} :=
  innerMeasurable_of_not_ssh fun h => fail h.sch

end InfinitaryCombinatorics.DoddJensen
