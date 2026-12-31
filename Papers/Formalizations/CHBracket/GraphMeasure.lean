import Formalizations.CHBracket.GraphMaximal
import Formalizations.CHBracket.GraphComplete
import Formalizations.CHBracket.PairResult
import Formalizations.CHBracket.GraphCardinals

/-!
# The measurable hypothesis in the same set-theoretic language

Truth of the existential sentence is taken in the canonical full
graph universe. This is a semantic assumption in the metatheory,
stronger than the mere consistency of a first-order theory.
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
open Cubical Measures
open YesMetaZFC.SetTheory.LargeCardinal

theorem measurable_iff (κ : Cardinal.{0}) :
    Measurable_d I (base κ) ↔ IsMeasurable κ := by
  constructor
  · rintro ⟨_,w,U,hw,h,maxi,nonp,closed⟩
    obtain rfl := Structure.IsOmega.eq_l zf.1 hw ordinals.omega
    have large : ℵ₀ < κ := ord_lt_ord.mp (by rw [ord_aleph0]; exact ordinals.lt.mp h)
    let u := ultrafilter maxi
    have eq : code u = U := recover_code maxi
    rw [← eq] at nonp closed
    exact ⟨⟨large,u,free nonp,fun small => meet closed small⟩⟩
  rintro ⟨m⟩
  have l := ord_lt_ord.mpr m.unc
  rw [ord_aleph0] at l
  exact ⟨ordinals.cardinal _,naturals,code m.ultra,ordinals.omega,ordinals.into l,
    maximal m.ultra,nonprincipal m,complete m⟩

section
variable {M : Structure.{1}} (J : kpair_convention_l.Interpretation M)

set_predicate HasMeasure_d / hasMeasure_m () bound in M using J :=
  ⟪∃ k, measurable_sat_l(k)⟫

end

def hasMeasure : Sentence := ⟨hasMeasure_m,hasMeasure_m_freeClosed⟩

theorem measure_sentence :
    V.{0}.SatisfiesSentence hasMeasure ↔ ∃ κ : Cardinal.{0}, IsMeasurable κ := by
  rw [at_env _ naturals]
  refine (hasMeasure_sat_l I zf.1 _).trans ⟨?_,?_⟩
  · rintro ⟨a,h⟩
    obtain ⟨κ,rfl⟩ := initial h.1
    exact ⟨κ,(measurable_iff κ).mp h⟩
  rintro ⟨κ,h⟩
  exact ⟨_,(measurable_iff κ).mpr h⟩

theorem independence (h : V.{0}.SatisfiesSentence hasMeasure) :
    Object.Splits (add continuumTwo ZFC) Unordered.strong ∧
    Object.Splits (ZFC_not_CH kpair_convention_l) Unordered.strong ∧
    Object.Splits ZFC Unordered.question := by
  obtain ⟨κ,m⟩ := measure_sentence.mp h
  exact Unordered.independence m

end InfinitaryCombinatorics.Formalizations.CHBracket.Native
