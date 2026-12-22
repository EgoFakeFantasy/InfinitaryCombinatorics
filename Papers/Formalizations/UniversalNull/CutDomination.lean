import Formalizations.UniversalNull.DominatedPrices
import Formalizations.UniversalNull.DynkinAlgebra

/-! Every restricted mean is dominated by the mass of its supporting event. -/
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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
variable {α₀ β₀ γ₀ β₁ α₁ τ₀ τ₁ χ φ Ω : M.Domain}
open Forest Insertion Samples.Disintegration RandomInput
variable (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (pf : Profile_d pairs w J f) (pg : Profile_d pairs w J g) (ph : Profile_d pairs w J h)
variable (alg : Cba_d pairs B S z) (pan : Panel_d pairs B S z J F)
local_alias "votes" => Samples.Vote_d M F
variable (pr : Probability_d pairs w B S z σ) (exh : Exhaustive_d pairs w B S z σ)
open Compression
variable (cost : ∀ x r s, ent x r σ → Limit_d pairs w H F x s → ValueEq_d M r s)
local_alias "restrictedTo" => fun f W => ∀ x r, ent x r W → CutMean_d pairs r x f H F J w

include hw tr ultra cost in
theoremₛ charge_indicator (pr : Charge_d pairs w B S z σ) (xr : ent x r σ) :
    ∃ h t, ∃ ph : Profile_d pairs w J h, Mean_d pairs w H h t ∧ ValueEq_d M r t ∧
      (∀ j, ∀ hj : M.mem j J, votes x j → ∀ n : Mesh Z hw, term Z ph n hj = n) ∧
      ∀ j, ∀ hj : M.mem j J, ¬ votes x j → ∀ n : Mesh Z hw, term Z ph n hj = 0 := by
  obtain_dep ⟨_,a,_,fa,read⟩ := limits_exist Z hw ultra B F
  obtain_dep ⟨s,_,xs⟩ := fa.2.2 _ (pr.1.choose_spec.2.input_mem_of_pairMember xr)
  have lim := read _ _ xs
  obtain_dep ⟨h,t,ph,mt,eq,yes,no⟩ := vote_mean Z hw tr ultra lim
  have hr := (pr.2.1 _ _ xr).1
  have hs := real_limit Z hw tr ultra lim
  have ht := mean_real Z hw tr ph mt
  have rs := cost x r s xr lim
  exact ⟨h,t,ph,mt,⟨value_trans Z hr hs ht rs.1 eq.2 hw,
    value_trans Z ht hs hr eq.1 rs.2 hw⟩,yes,no⟩

include hw tr ultra cost in
theoremₛ charge_dominated (pr : Charge_d pairs w B S z σ) (law : restrictedTo f W) (x : M.Domain) : PriceBound M W σ x := by
  intro r s xr xs
  obtain_dep ⟨g,cut,mr⟩ := law _ _ xr
  obtain_dep ⟨h,t,ph,mt,eq,yes,no⟩ := charge_indicator Z hw tr ultra cost pr xs
  refine value_trans Z (mean_real Z hw tr cut.1 mr) (mean_real Z hw tr ph mt) (pr.2.1 _ _ xs).1
    (mean_le Z hw tr ultra cut.1 ph mr mt ?_) eq.2 hw
  intro j hj
  apply from_error (voter_real Z cut.1 hj) (voter_real Z ph hj) (0 : Mesh Z hw)
  intro n
  change term Z cut.1 n hj ≤ term Z ph n hj + 0
  rw [add_zero]
  by_cases yes' : votes x j
  · rw [yes _ hj yes']
    exact term_le Z cut.1 n hj
  rw [rejected_term Z hw cut hj yes']
  exact Mesh.nonneg _

include hw tr ultra cost in
theoremₛ indicator_price (pr : Probability_d pairs w B S z σ) (xr : ent x r σ) :
    ∃ h t, ∃ ph : Profile_d pairs w J h, Mean_d pairs w H h t ∧ ValueEq_d M r t ∧
      (∀ j, ∀ hj : M.mem j J, votes x j → ∀ n : Mesh Z hw, term Z ph n hj = n) ∧
      ∀ j, ∀ hj : M.mem j J, ¬ votes x j → ∀ n : Mesh Z hw, term Z ph n hj = 0 :=
  charge_indicator Z hw tr ultra cost (charge_of_price Z pr) xr

include hw tr ultra cost pr in
theoremₛ cut_dominated (law : restrictedTo f W) (x : M.Domain) : PriceBound M W σ x :=
  charge_dominated Z hw tr ultra cost (charge_of_price Z pr) law x

include hw tr ultra cost pr exh alg pan pf in
theoremₛ cut_continuous (ff : fn W B P) (law : restrictedTo f W) :
    ContinuousPrices Z Z id w B S W :=
  dominated_prices Z hw alg pr exh (cut_additive Z hw tr ultra pf alg pan ff law)
    (fun x _ => cut_dominated Z hw tr ultra pr cost law x)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
