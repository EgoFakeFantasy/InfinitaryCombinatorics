import InfinitaryCombinatorics.InnerModel.Spectrum.Statements

/-! # Simultaneous initial generators

The model contains a single graph of generators for the entire requested
set of regular thresholds. Repeated thresholds give identical sections.
A singleton index set recovers the pointwise generator law in ZFC.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Spectrum
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open FilterZF
open Products

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate CutFor / cutFor_m (X a b y D) in M using I :=
  ⟪∀ τ, Formula.satisfies_orderedPairMem_iff(y,τ,b) → AtMost(X,a,τ,D)⟫

set_predicate SystemLaw / systemLaw_m () in M using I :=
  ⟪∀ w κ X a F ξ Y b, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isOrdinal_iff(κ) →
    Labels(w,κ,X,a) → Progressive(X,a) → Space(κ,X,a,F) → Labels(w,ξ,Y,b) →
    ∃ P G, Formula.satisfies_isPowerSet_iff(P,X) ∧ Formula.satisfies_isFunctionFromTo_iff(G,Y,P) ∧
      ∀ y τ D, Formula.satisfies_orderedPairMem_iff(y,τ,b) →
        Formula.satisfies_orderedPairMem_iff(y,D,G) →
        AtMost(X,a,τ,D) ∧ Generates(w,X,F,τ,D) ∧ Closed(w,X,a,F,D) ∧ Nested(w,X,a,F,D)⟫

end

def systems : Sentence := ⟨systemLaw_m, systemLaw_m_freeClosed⟩

theoremₛ systems_iff_models (Z : M.Models ZF) :
    M.SatisfiesSentence systems ↔ SystemLaw (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed systems f).symm.trans
    (systemLaw_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0, f⟩ : Env M 0))

section
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theoremₛ systemOfGenerators (law : GeneratorLaw I) : SystemLaw I := by
  intro w κ X a F ξ Y b hw ord lab prog space tags
  obtainₛ P, pow := ⟪𝒫(X)⟫ via Z
  let φ : BinarySchema 3 := ⟨closedₛ cutFor_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨Fin.cases X (Fin.cases a (fun _ => b)), fun _ => X⟩
  have read y D : φ.denote ρ y D ↔ CutFor I X a b y D := readₛ cutFor_sat_l I ..
  obtain_dep ⟨G, fn, pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := Y) (Y := P) (by
    intro y hy
    obtain_dep ⟨τ, _, yt⟩ := tags.1.2.2 y hy
    obtain_dep ⟨D, cut⟩ := initialExists C X a τ
    refine ⟨D, (pow D).mpr (fun i m => ((cut i).mp m).1), (read y D).mpr ?_⟩
    intro ν yn
    obtain rfl := tags.1.1.2 y τ ν yt yn
    exact cut)
  refine ⟨P, G, pow, fn, ?_⟩
  intro y τ D yt yd
  have cut := (read y D).mp (pick y D yd) τ yt
  have info := tags.2 y τ yt
  exact ⟨cut, law w κ X a F τ D hw ord lab prog space info.1 info.2 cut⟩

theoremₛ generatorsOfSystem (law : SystemLaw I) : GeneratorLaw I := by
  intro w κ X a F τ B hw ord lab prog space inf reg cut
  obtainₛ Y, one := ⟪{τ}⟫ via Z
  obtain_dep ⟨t, next⟩ := ZF.exists_hartogsNumber Z I τ
  have mt := (next.2 τ reg.1.1).mpr
    (ZF.exists_inclusionInjection Z I (source := τ) (fun _ m => m))
  obtain_dep ⟨b, bf, edge⟩ := fn0_identity_l K Y
  have sub : M.MemberSubset Y t := fun i m => ((one i).mp m).symm ▸ mt
  have tags : Labels I w t Y b := by
    refine ⟨(fn0_function_l K bf).mono_target_l I sub, ?_⟩
    intro y r yr
    obtain_dep ⟨m, eq⟩ := (edge y r).mp yr
    have same : r = τ := eq.symm.trans ((one y).mp m)
    rw [same]
    exact ⟨inf, reg⟩
  obtain_dep ⟨P, G, _, fn, all⟩ := law w κ X a F t Y b hw ord lab prog space tags
  have ty := (one τ).mpr rfl
  obtain_dep ⟨D, _, td⟩ := fn.2.2 τ ty
  obtain_dep ⟨cuts, good⟩ := all τ τ D ((edge τ τ).mpr ⟨ty, rfl⟩) td
  have eq := Z.1.eq_of_same_members D B fun i => (cuts i).trans (cut i).symm
  exact eq ▸ good

end

theoremₛ generators_systems_derives : Derives ZFC (implication generators systems) := by
  apply Jensen.of_models (.zf .extensionality)
  intro N C
  let Z := ZFC.models_zf_l C
  rw [implication_iff, generators_iff_models Z, systems_iff_models Z]
  exact systemOfGenerators C

theoremₛ systems_generators_derives : Derives ZFC (implication systems generators) := by
  apply Jensen.of_models (.zf .extensionality)
  intro N C
  let Z := ZFC.models_zf_l C
  rw [implication_iff, systems_iff_models Z, generators_iff_models Z]
  exact generatorsOfSystem C

theoremₛ systems_derives : Derives noMeasurableTheory systems := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨C, _⟩ := models_iff.mp h
  exact (implication_iff _ _).mp (FirstOrderSemantics.sound_l C generators_systems_derives)
    (FirstOrderSemantics.sound_l h generators_derives)

theoremₛ systems_failure_derives :
    Derives ZFC (implication (negated systems) innerMeasurable) := lowerBound systems_derives

end InfinitaryCombinatorics.DoddJensen.Spectrum
