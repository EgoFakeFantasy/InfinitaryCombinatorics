import InfinitaryCombinatorics.InnerModel

/-! Public consumers of the optional inner-model bridge. -/

open Set Cardinal YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics InfinitaryCombinatorics.DoddJensen
open InfinitaryCombinatorics.Constructible.Universe InfinitaryCombinatorics.PCF
open InfinitaryCombinatorics.Invariants InfinitaryCombinatorics.TBE
open InfinitaryCombinatorics.TBE.PsiSpace.Stars
open PcfProject
universe u

example : Derives ZFC (implication (negated schSentence) innerMeasurable) :=
  sch_failure_derives

example (no : ¬ HasInnerMeasurable.{u}) (μ : Cardinal.{u}) (hm : μ.IsSingular) :
    pseudopower μ = Order.succ μ :=
  covering_ssh_iff.mp (FirstOrderSemantics.sound_l (nativeModels no) covering_derives) μ hm

example (no : ¬ HasInnerMeasurable.{u}) :
    strictCov (Point (ℵ_ Ordinal.omega0.{u})) (ℵ_ Ordinal.omega0)
      (ℵ_ Ordinal.omega0) 2 = Order.succ (ℵ_ Ordinal.omega0) :=
  full_single_cover no isSingular_aleph_omega0

example (no : ¬ HasInnerMeasurable.{u}) (X : Type u) (κ : Cardinal.{u}) (hs : ℵ₀ ≤ κ)
    (lt : κ < #X) (high : κ < (#X).ord.cof) :
    Order.cof (FixedSets X κ) = #X := by
  exact (inclusion_native_iff.mp
    (FirstOrderSemantics.sound_l (nativeModels no) inclusion_derives)
    X κ hs lt).trans (ite_eq_right high.not_ge)

example (h : ShelahStrong.{u}) :
    V.{u}.SatisfiesSentence covering ∧ V.{u}.SatisfiesSentence strictCovering ∧
      V.{u}.SatisfiesSentence inclusion ∧ V.{u}.SatisfiesSentence schSentence :=
  ⟨covering_ssh_iff.mpr h, strictCovering_ssh_iff.mpr h, inclusion_ssh_iff.mpr h,
    sch_native_iff.mpr h.sch⟩

example (no : ¬ HasInnerMeasurable.{u}) (I : Type u) (a : I → Cardinal.{u})
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    SpectralSystem a a (fun j => {i | a i ≤ a j}) :=
  initial_systems_iff.mp
    (FirstOrderSemantics.sound_l (nativeModels no) covering_derives) I a hr hp I a hr

example {I : Type u} {a : I → Cardinal.{u}}
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (larger : #(range a) < #{τ // Possible a τ}) : HasInnerMeasurable.{u} :=
  innerMeasurable_of_pcf_counterexample hr hp larger.ne'

example : Derives noMeasurableTheory (implication bdSentence separatedSentence) :=
  bd_separation_derives

example : Derives ZFC (implication separatedSentence bdSentence) := separation_bd_derives

example (no : ¬ HasInnerMeasurable.{0}) {A : Set (Set ℕ)} (h : ADFamily A)
    (hc : ℵ₀ < (#A).ord.cof) : Ordinary .menger (PsiSpace A) ↔ #A < dominatingNumber :=
  (psi_stars no h hc).1

example (h : boundingNumber < dominatingNumber) : V.{0}.SatisfiesSentence bdSentence :=
  bd_native_iff.mpr h

example (no : ¬ HasInnerMeasurable.{0}) :
    (∃ A, R0.AlmostDisjoint A ∧ Strong .menger (PsiSpace A) ∧
      ¬ Ordinary .hurewicz (PsiSpace A)) ↔ boundingNumber < dominatingNumber :=
  tsaban_from_derivations no

#print axioms InfinitaryCombinatorics.DoddJensen.stars_from_derivation
#print axioms InfinitaryCombinatorics.DoddJensen.tsaban_from_derivations
#print axioms InfinitaryCombinatorics.DoddJensen.covering_derives
#print axioms InfinitaryCombinatorics.DoddJensen.strictCovering_derives
#print axioms InfinitaryCombinatorics.DoddJensen.inclusion_derives
#print axioms InfinitaryCombinatorics.DoddJensen.ssh
#print axioms InfinitaryCombinatorics.DoddJensen.stars_derives
#print axioms InfinitaryCombinatorics.DoddJensen.bd_separation_derives
#print axioms InfinitaryCombinatorics.DoddJensen.innerMeasurable_of_pcf_counterexample
