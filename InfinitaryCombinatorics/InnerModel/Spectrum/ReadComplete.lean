import InfinitaryCombinatorics.InnerModel.Spectrum.CompleteSentence
import InfinitaryCombinatorics.InnerModel.Spectrum.ReadMeets
import InfinitaryCombinatorics.InnerModel.Spectrum.Native

/-! # The complete spectrum at every cutoff, including finite ones -/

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
variable {X : Type u} {A F : V.{u}.Domain} (e : Presents X A)
  {a : X → Cardinal.{u}} {κ σ τ : Cardinal.{u}}

theorem withMeets_iff (hr : ∀ i, (a i).IsRegular) (below : ∀ i, a i < κ)
    (space : Space (pairs zf) (ordinals.val κ.ord) A (labelCode e a) F) :
    WithMeets (pairs zf) (ordinals.val Ordinal.omega0) A F
      (ordinals.val σ.ord) (ordinals.val τ.ord) ↔ CompletePossible a σ τ := by
  constructor
  · rintro ⟨inf, cf, U, fil, pr, closed, sc⟩
    obtain ⟨J, proper, rfl⟩ := idealOfCode e fil pr
    have reg := regular_read inf cf
    exact ⟨reg, J, proper, (meets_iff e).mp closed,
      (viaScale_iff e hr below space proper reg).mp sc⟩
  rintro ⟨reg, J, proper, closed, sc⟩
  exact ⟨ordinals.infinite reg.aleph0_le, ordinals.regular reg,
    filterCode e (SetIdeal.dual J), filterOfCode e _,
    (code_proper_iff e _).mpr ((SetIdeal.dual_neBot_iff J).mpr proper),
    (meets_iff e).mpr closed, (viaScale_iff e hr below space proper reg).mpr sc⟩

theorem eligible_iff (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #X < a i)
    (below : ∀ i, a i < κ) :
    Eligible (pairs zf) (labelCode e a) (ordinals.val σ.ord) (ordinals.val τ.ord) ↔
      τ ∈ range a ∨ ∃ μ, FactorLimit a μ ∧ σ ≤ μ.ord.cof ∧ τ = Order.succ μ := by
  constructor
  · rintro (⟨x, xt⟩ | ⟨m, d, acc, cf, le, next⟩)
    · obtain ⟨i, _, eq⟩ := (entry e.code (fun i => ordinals.val (a i).ord) _ _).mp xt
      exact Or.inl ⟨i, ord_injective (ordinals.injective eq.symm)⟩
    obtain ⟨μ, rfl⟩ := initial (limitCardinal sg_project_zfc (labels_of_regular e hr below) acc)
    obtain rfl := cofinality_read cf
    exact Or.inr ⟨μ, (accumulates_iff e).mp acc, ord_le_ord.mp (ordinals.le.mp le),
      ord_injective (ordinals.injective (unique_hartogs next (hartogs μ)))⟩
  rintro (⟨i, rfl⟩ | ⟨μ, lim, le, rfl⟩)
  · exact Or.inl ⟨_, labelEntry e a i⟩
  have inf := ordinals.infinite (lim.singular hr hp).aleph0_le
  have islim := ZF.infiniteCardinal_isLimitOrdinal zf (pairs zf) ordinals.omega
    (ZF.omega_cardinal_l (pairs zf) zf ordinals.omega) inf
  exact Or.inr ⟨_, _, (accumulates_iff e).mpr lim, (cofinality_iff islim).mpr rfl,
    ordinals.le.mpr (ord_le_ord.mpr le), hartogs μ⟩

theorem completeValues (h : V.{u}.SatisfiesSentence completeSpectra)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #X < a i) :
    CompletePossible a σ τ ↔
      τ ∈ range a ∨ ∃ μ, FactorLimit a μ ∧ σ ≤ μ.ord.cof ∧ τ = Order.succ μ := by
  obtain ⟨p⟩ := presentType X
  obtain ⟨k, below⟩ := bound a
  obtain ⟨F, sp⟩ := spaceExists sg_project_zfc (ordinals.val k.ord)
    (ordinals.val (#X).ord) (labelCode p a)
  have law := (complete_iff_models zf).mp h _ _ _ _ _ _ (ordinals.val τ.ord)
    ordinals.omega (ordinals.ordinal _) (labels_of_regular p hr below)
    ((progressive_iff p).mpr hp) sp (ordinals.cardinal σ)
  exact (withMeets_iff p hr below sp).symm.trans (law.trans (eligible_iff p hr hp below))

theorem complete_native_iff : V.{u}.SatisfiesSentence completeSpectra ↔ ShelahStrong.{u} := by
  constructor
  · intro h
    apply shelahStrong_iff_progressive_spectrum.mpr
    intro Y b hr hp ν
    rw [← completePossible_aleph0_iff hr, completeValues h hr hp]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨μ, lim, _, eq⟩
      exact ⟨μ, lim, eq⟩
    rintro ⟨μ, lim, eq⟩
    exact ⟨μ, lim, (isRegular_cof (isSuccLimit_ord (lim.singular hr hp).aleph0_le)).aleph0_le, eq⟩
  intro ssh
  exact (implication_iff _ _).mp (FirstOrderSemantics.sound_l sg_project_zfc tails_complete_derives)
    (tails_native_iff.mpr ssh)

end InfinitaryCombinatorics.DoddJensen.Spectrum
