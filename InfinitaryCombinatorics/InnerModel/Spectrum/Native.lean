import InfinitaryCombinatorics.InnerModel.Spectrum.ReadSystems
import InfinitaryCombinatorics.InnerModel.Spectrum.Systems
import InfinitaryCombinatorics.InnerModel.Products.Native

/-! # Spectrum and generator sentences in the full graph universe

The forward maps read full products. Conversely a native SSH proof
writes all tail scales into the universe, where the object proofs apply.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Spectrum
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u
open PCF PcfProject
open FilterZF
open Products

theorem spectra_native_iff : V.{u}.SatisfiesSentence spectra ↔ ShelahStrong.{u} := by
  constructor
  · intro h
    apply shelahStrong_iff_progressive_spectrum.mpr
    intro X a hr hp τ
    obtain ⟨e⟩ := presentType X
    obtain ⟨κ, below⟩ := bound a
    obtain ⟨F, sp⟩ := spaceExists sg_project_zfc (ordinals.val κ.ord)
      (ordinals.val (#X).ord) (labelCode e a)
    have law := (spectra_iff_models zf).mp h _ _ _ _ _ (ordinals.val τ.ord)
      ordinals.omega (ordinals.ordinal _) (labels_of_regular e hr below)
      ((progressive_iff e).mpr hp) sp
    exact (possible_iff e hr below sp).symm.trans (law.trans (expected_iff e hr below))
  intro ssh
  exact (implication_iff _ _).mp (FirstOrderSemantics.sound_l sg_project_zfc tails_spectra_derives)
    (tails_native_iff.mpr ssh)

theorem initialSystem (h : V.{u}.SatisfiesSentence generators)
    {X : Type u} {a : X → Cardinal.{u}} (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #X < a i)
    {Y : Type*} {b : Y → Cardinal.{u}} (hb : ∀ y, (b y).IsRegular) :
    SpectralSystem a b (fun y => {i | a i ≤ b y}) := by
  obtain ⟨e⟩ := presentType X
  obtain ⟨κ, below⟩ := bound a
  obtain ⟨F, sp⟩ := spaceExists sg_project_zfc (ordinals.val κ.ord)
    (ordinals.val (#X).ord) (labelCode e a)
  have test y := (generators_iff_models zf).mp h _ _ _ _ _ _ (e.ofSet {i | a i ≤ b y})
    ordinals.omega (ordinals.ordinal _) (labels_of_regular e hr below) ((progressive_iff e).mpr hp)
    sp (ordinals.infinite (hb y).aleph0_le) (ordinals.regular (hb y)) ((initial_iff e).mpr rfl)
  exact ⟨fun y => (generates_iff e hr below sp _).mp (test y).1,
    fun y => (closed_iff e hr below sp _).mp (test y).2.1,
    fun x y => (nested_iff e hr below sp _).mp (test x).2.2 (b y)⟩

theorem generators_native_iff : V.{u}.SatisfiesSentence generators ↔ ShelahStrong.{u} := by
  constructor
  · intro h
    exact shelahStrong_iff_initial_systems.{u, u}.mpr fun _ _ hr hp _ _ hb =>
      initialSystem h hr hp hb
  intro ssh
  exact (implication_iff _ _).mp
    (FirstOrderSemantics.sound_l sg_project_zfc tails_generators_derives) (tails_native_iff.mpr ssh)

theorem systems_pointwise_iff :
    V.{u}.SatisfiesSentence systems ↔ V.{u}.SatisfiesSentence generators :=
  ⟨(implication_iff _ _).mp (FirstOrderSemantics.sound_l sg_project_zfc systems_generators_derives),
    (implication_iff _ _).mp (FirstOrderSemantics.sound_l sg_project_zfc generators_systems_derives)⟩

theorem systems_native_iff : V.{u}.SatisfiesSentence systems ↔ ShelahStrong.{u} :=
  systems_pointwise_iff.trans generators_native_iff

end InfinitaryCombinatorics.DoddJensen.Spectrum
