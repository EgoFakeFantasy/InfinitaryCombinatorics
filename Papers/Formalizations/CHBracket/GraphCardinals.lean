import InfinitaryCombinatorics.InnerModel.PresentedSets
import Formalizations.CHBracket.SentenceModels
import Formalizations.CHBracket.World

/-!
# Recognizing the cardinals in the canonical graph universe

The full graph model has the ambient subsets and maps of each small
presentation. In this model its ω, first and second uncountable
cardinals and continuum agree with the native ones.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Native
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open Set Cardinal
open YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Constructible InfinitaryCombinatorics.Constructible.Universe
open InfinitaryCombinatorics.DoddJensen
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Forcing.Boolean (FirstUncountable_d NextCard_d)
open Object
abbrev I := pairs zf.{0}
abbrev first := ordinals.val (ℵ₁ : Cardinal.{0}).ord
abbrev second := ordinals.val (Order.succ (ℵ₁ : Cardinal.{0})).ord
abbrev one : Presents OmegaOne first := Presents.ordinal _
abbrev two : Presents OmegaTwo second := Presents.ordinal _

theorem bounded {X : Type} {A : V.{0}.Domain} (p : Presents X A) {α : Ordinal.{0}}
    (small : α.card ≤ #X) : V.CardinalLessOrEqual I (ordinals.val α) A :=
  ((Presents.ordinal α).le_iff p).mpr ((mk_toType α).trans_le small)

theorem first_cardinal : FirstUncountable_d I naturals first := by
  refine ⟨ordinals.cardinal _,?_,?_⟩
  · intro h
    exact aleph0_lt_aleph_one.not_ge (by
      simpa only [size_one,mk_nat] using (one.le_iff natPresentation).mp h)
  intro a ha
  obtain ⟨α,h,rfl⟩ := (ordinals.members _ _).mp ha
  apply bounded natPresentation
  rw [mk_nat]
  exact lt_aleph_one_iff.mp (lt_ord.mp h)

theorem second_cardinal : NextCard_d I first second := by
  refine ⟨ordinals.cardinal _,ordinals.into (ord_lt_ord.mpr (Order.lt_succ _)),?_⟩
  intro a ha
  obtain ⟨α,h,rfl⟩ := (ordinals.members _ _).mp ha
  apply bounded one
  rw [size_one]
  exact Order.lt_succ_iff.mp (lt_ord.mp h)

theorem sizes {w k c : V.{0}.Domain} (hw : V.IsOmega w)
    (hk : FirstUncountable_d I w k) (hc : NextCard_d I k c) :
    w = naturals ∧ k = first ∧ c = second := by
  obtain rfl := Structure.IsOmega.eq_l zf.1 hw ordinals.omega
  obtain rfl := first_unique I zf hk first_cardinal
  exact ⟨rfl,rfl,next_unique I zf hc second_cardinal⟩

theorem power {P} (hp : V.IsPowerSetOf P naturals) :
    V.Equinumerous I first P ↔ (𝔠 : Cardinal.{0}) = ℵ₁ := by
  rw [one.equinumerous_iff (natPresentation.subsets hp)]
  simp only [size_one,mk_set,mk_nat,two_power_aleph0,eq_comm]

theorem ch_iff : V.{0}.SatisfiesSentence Object.ch ↔ (𝔠 : Cardinal.{0}) = ℵ₁ := by
  rw [at_env _ naturals]
  refine (Object.ch_sat_l I zf.1 _).trans ⟨?_,?_⟩
  · rintro ⟨w,k,P,hw,hk,hp,e⟩
    obtain rfl := Structure.IsOmega.eq_l zf.1 hw ordinals.omega
    obtain rfl := first_unique I zf hk first_cardinal
    exact (power hp).mp e
  intro h
  obtain ⟨P,hp⟩ := ZF.exists_powerSet zf naturals
  exact ⟨naturals,first,P,ordinals.omega,first_cardinal,hp,(power hp).mpr h⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Native
