import Formalizations.UniversalNull.PayDecisions
import Formalizations.UniversalNull.MappedMoment
import Formalizations.UniversalNull.SwitchedVotes

/-! Both cut means are calculated on one panel. Pulling back its votes along the symmetry preserves the represented charge. -/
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
open Forest Insertion Samples.Disintegration RandomInput Compression
variable (alg : Cba_d pairs B S z) (ord : Cond_order_d M D R D)
variable {W₂ α₀ β₀ γ₀ α₁ β₁ γ₁ τ₀ τ₁ χ φ Ω : M.Domain}
variable (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (pf : Profile_d pairs w J f) (pg : Profile_d pairs w J g)
    (pan : Panel_d pairs B S z J F)
    (price : Charge_d pairs w B S z σ)
    (cost : ∀ x r s, ent x r σ → Limit_d pairs w H F x s → ValueEq_d M r s)
local_alias "votes" => Samples.Vote_d M F
open Prefix
variable (hx : M.mem x A) (hy : M.mem y C)
    (tx : Pricing.Table_d M w A B T₀) (ty : Pricing.Table_d M w C B T₁)
    (col : Column_d pairs w J F T₀ x f)
    (sw : Cbh_d pairs B S z B S z χ) (flip : Marginal_d M χ σ σ)
    (big : Panel_d pairs B S z J G)
    (pass : ∀ j, M.mem j J → ∀ Y X, ent Y X χ →
      (Samples.Vote_d M G Y j ↔ Samples.Vote_d M F X j))
    (other : Column_d pairs w J G T₁ y g)

section
variable (Λ : kpair_convention_l.Interpretation M)
set_predicate MaskMean_d / maskMean_m (w A B S z σ T x W r) in M using Λ :=
  ⟪∃ Q, switchedTable_sat_l(w,A,B,S,z,W,T,Q) ∧ expected_sat_l(w,B,S,z,σ,Q,x,r)⟫

set_predicate PairedMasks_d / pairedMasks_m (w B S z σ Q χ A T₀ x C T₁ y) in M using Λ :=
  ⟪∀ X ∈ Q, ∃ Y, entry_sat_l(Y,X,χ) ∧
    ∀ r s, maskMean_sat_l(w,A,B,S,z,σ,T₀,x,X,r) →
      maskMean_sat_l(w,C,B,S,z,σ,T₁,y,Y,s) → valueEq_sat_l(r,s)⟫

set_predicate HasComparisons_d / hasComparisons_m (w B S z T Q D χ A T₀ x C T₁ y) in M using Λ :=
  ⟪∀ a ∈ D, ∃ σ, charge_sat_l(w,B,S,z,σ) ∧ paysMarks_sat_l(w,T,a,σ) ∧ marginal_sat_l(χ,σ,σ) ∧
    pairedMasks_sat_l(w,B,S,z,σ,Q,χ,A,T₀,x,C,T₁,y)⟫
end

include hw alg tr ultra pan cost hx tx col in
theoremₛ cut_is_mask_mean (wb : M.mem W B) (cut : CutMean_d pairs r W f H F J w) :
    MaskMean_d pairs w A B S z σ T₀ x W r := by
  obtain_dep ⟨Q,marks⟩ := switched_marks Z hw alg tx wb
  obtain_dep ⟨h,ch,mr⟩ := cut
  have hr := mean_real Z hw tr ch.1 mr
  refine ⟨Q,marks,hr,J,I,H,F,h,r,pan,tr,ultra,?_,switched_column Z tx hx marks pan col ch,
    mr,same_digit_value Z hr⟩
  obtain_dep ⟨_,_,_,ff,lim⟩ := limits_exist Z hw ultra B F
  intro v hv a va
  obtain_dep ⟨b,_,vb⟩ := ff.2.2 _ hv
  exact ⟨b,lim _ _ vb,cost _ _ _ va (lim _ _ vb)⟩

include hw alg tr ultra pan price cost hx hy tx ty col sw flip big pass other in
theoremₛ same_cuts (same : PairedMasks_d pairs w B S z σ Q χ A T₀ x C T₁ y)
    (wq : M.mem W Q) (left : CutMean_d pairs r W f H F J w) (right : CutMean_d pairs s W g H F J w) :
    ValueEq_d M r s := by
  obtain_dep ⟨U,uw,test⟩ := same W wq
  have law := projected_cost Z hw price price sw.toBh_d flip tr ultra pass cost
  have mask : CutMean_d pairs s U g H G J w := map_cut_mean Z right
    (fun j hj => (pass _ hj _ _ uw).symm)
  exact test _ _ (cut_is_mask_mean Z hw alg tr ultra pan cost hx tx col
    (sw.function.output_mem_of_pairMember uw) left)
    (cut_is_mask_mean Z hw alg tr ultra big law hy ty other
      (sw.function.input_mem_of_pairMember uw) mask)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
