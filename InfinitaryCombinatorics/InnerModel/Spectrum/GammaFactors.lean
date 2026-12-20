import InfinitaryCombinatorics.InnerModel.Spectrum.CompleteCuts

/-! # Strict Γ representations with an actual maximum

The width is strictly below θ. Labels are distinct. The witnessing
filter is σ-complete, while maximality of the length is tested against
all ultrafilters on the same carrier.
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

set_predicate Greatest / greatest_m (w X F τ) in M using I :=
  ⟪On(w,X,F,X,τ) ∧ ∀ ν, On(w,X,F,X,ν) → ν ⊆ τ⟫

set_predicate Gamma / gamma_m (w μ θ σ τ) in M using I :=
  ⟪μ ∈ τ ∧ Formula.satisfies_isInfiniteCardinal_iff(w,τ) ∧ Formula.satisfies_isCofinality_iff(τ,τ) ∧
    ∃ X a U F, Smaller(X,θ) ∧ Formula.satisfies_isInjectionFromTo_iff(a,X,μ) ∧
      Labels(w,μ,X,a) ∧ Progressive(X,a) ∧ IsFilter_d(X,U) ∧ Proper_d(U) ∧ Meets(σ,U) ∧
      Sees(μ,a,U) ∧ Space(μ,X,a,F) ∧ ViaScale(U,F,τ) ∧ Greatest(w,X,F,τ)⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w X F a U μ τ : M.Domain}

theoremₛ sorted_injective (ord : M.IsOrdinal μ) (sub : M.MemberSubset X μ)
    (lab : Labels I w μ X a) (sorted : Sorted I a) : M.IsSetInjectionFromTo I a X μ := by
  refine ⟨lab.1, ?_⟩
  intro i j r ir jr
  rcases ord.compare_eq_l Z.1 (sub i (lab.1.input_mem_of_pairMember ir))
    (sub j (lab.1.input_mem_of_pairMember jr)) with eq | ij | ji
  · exact eq
  · exact (KP.mem_irrefl_d K r (sorted i j r r ij ir jr)).elim
  exact (KP.mem_irrefl_d K r (sorted j i r r ji jr ir)).elim

theoremₛ greatestOfScale (law : TailLaw I) (hw : M.IsOmega w) (ord : M.IsOrdinal μ)
    (lab : Labels I w μ X a) (prog : Progressive I X a) (space : Space I μ X a F)
    (fil : IsFilter_d X U) (proper : Proper_d U) (mt : M.mem μ τ)
    (inf : M.IsInfiniteCardinal I w τ) (reg : M.IsCofinality I τ τ)
    (sc : ViaScale I U F τ) : Greatest I w X F τ := by
  obtain_dep ⟨V, ultra, ext⟩ := uf_extend_l C hw fil proper
  refine ⟨⟨inf, reg, V, ultra, ultra.1.2.1, transferScale C ext sc⟩, ?_⟩
  rintro ν ⟨_, rn, W, uw, xw, seq⟩
  have cut : AtMost I X a τ X := by
    intro i
    refine ⟨fun ix => ⟨ix, ?_⟩, And.left⟩
    obtain_dep ⟨r, rm, ir⟩ := lab.1.2.2 i ix
    exact ⟨r, ir, fun z zr => reg.1.1.transitive μ mt z (ord.transitive r rm z zr)⟩
  have test := cutTest C law hw ord lab prog space rn seq uw (fun _ m => m)
  exact (test.2 τ X reg cut).mp xw

end InfinitaryCombinatorics.DoddJensen.Spectrum
