import Formalizations.UniversalNull.TrialFilter
import Formalizations.UniversalNull.QuotientClass
import Formalizations.UniversalNull.SampleCountable

/-! Approximate a state with a kernel using only voters that survive the specified quotient. Empty trials suffice on cells of value zero. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest Insertion Samples
open Samples.Pricing Birth Samples.Average Samples.Mesh
variable (alg : BooleanZF.Boolean_d pairs A R z) (locus : Locus_d pairs A R z U Q)
    (ch : Charge_d pairs w A R z f)
    (live : ∀ x r, ent x r f → NonzeroValue_d M r → M.mem x Q)

include hw alg locus ch live in
theoremₛ tested_panel :
    ∃ J I H F, Trials_d pairs w J I H ∧ Panel_d pairs A R z J F ∧
      (∀ j, M.mem j J → ∀ x, Vote_d M F x j → M.mem x Q) ∧
      FilterZF.Maximal_d (ℳ := M) I H ∧
      ∀ x r s, ent x r f → Limit_d pairs w H F x s → ValueEq_d M r s := by
  obtainₛ J,pj := ⟪w × U⟫ using pairs
  obtain_dep ⟨_,F,_,ff,read⟩ := projections Z pj
  obtainₛ P,sp := ⟪𝒫(A)⟫
  have pan : Panel_d pairs A R z J F := by
    refine ⟨P,sp,⟨ff.1,ff.2.1,?_⟩,fun _ _ jv => locus.1 _ (ff.output_mem_of_pairMember jv)⟩
    intro j hj
    obtain_dep ⟨V,hv,jv⟩ := ff.2.2 _ hj
    exact ⟨V,(sp _).mpr (locus.1 _ hv).1.1,jv⟩
  obtainₛ I,space := ⟪D ∈ 𝒫(J) | finite_sat_l(w,D) ∧ ∃ j, j ∈ D⟫ using pairs
  obtain_dep ⟨L,tr,base⟩ := charge_test_filter Z hw alg ch pan (by
    intro x _ r xr pos
    obtain_dep ⟨V,hv,xv⟩ := (locus.2 _).mp (live x r xr pos)
    exact ⟨V,xv,fun l hl j k => ⟨(pj _).mpr ⟨l,hl,V,hv,k⟩,(read l hl V hv j k).2⟩⟩)
    (I := I) space
  obtain_dep ⟨H,ultra,sub⟩ := FilterZF.uf_extend_l Z hw tr.2.1 tr.2.2
  have th : Trials_d pairs w J I H := ⟨tr.1,ultra.1,ultra.2.1⟩
  refine ⟨J,I,H,F,th,pan,?_,ultra,?_⟩
  · rintro j _ x ⟨V,jv,xv⟩
    exact (locus.2 _).mpr ⟨V,ff.output_mem_of_pairMember jv,xv⟩
  exact fun _ _ _ xr lim => charge_test_limit Z hw ch tr base ultra sub xr lim

include hw alg locus ch live in
theoremₛ charge_trials :
    ∃ J I H F, Trials_d pairs w J I H ∧ Panel_d pairs A R z J F ∧
      (∀ j, M.mem j J → ∀ x, Vote_d M F x j → M.mem x Q) ∧
      ∀ x r, ent x r f → NonzeroValue_d M r → ∃ n, M.mem n w ∧ Frequent_d pairs H F n x := by
  obtain_dep ⟨J,I,H,F,tr,pan,good,ultra,agree⟩ := tested_panel Z hw alg locus ch live
  refine ⟨J,I,H,F,tr,pan,good,?_⟩
  intro x r xr pos
  obtain_dep ⟨_,g,_,gg,lim⟩ := limits_exist Z hw ultra A F
  obtain_dep ⟨_,_,fn⟩ := ch.1
  obtain_dep ⟨s,_,xs⟩ := gg.2.2 _ (fn.input_mem_of_pairMember xr)
  have hs := real_limit Z hw tr ultra (lim _ _ xs)
  have eq := agree _ _ _ xr (lim _ _ xs)
  exact nonzero_freq Z (lim _ _ xs) (le_positive Z hw (ch.2.1 _ _ xr).1 hs eq.1 pos)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
