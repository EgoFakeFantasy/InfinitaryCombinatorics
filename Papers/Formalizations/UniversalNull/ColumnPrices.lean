import Formalizations.UniversalNull.CommonRange
import Formalizations.UniversalNull.FaCohen
import Formalizations.UniversalNull.MixedPrice
import Formalizations.UniversalNull.QuotientExtension

/-! A forced strictly positive quotient measure suffices for every probability on any presentation of the lower coordinate. -/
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
variable {θ θ₀ θ₁ Δ Λ Γ Ψ Φ Ω Θ : M.Domain}
variable (oc : M.IsOrdinal c) (sk : M.IsCardinalSuccessor pairs k a)
variable {F₀ F₁ N₀ N₁ R₀ R₁ D₀ D₁ H₀ H₁ h₀ h₁ v₀ v₁ : M.Domain}
open Forest RandomInput Insertion Samples
open Samples.Pricing

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate ExtendsPrices_d / extendsPrices_m (w A R o U L z F) in M using I₀ :=
  ⟪∀ σ, probability_sat_l(w,A,R,o,σ) → ∃ τ, probability_sat_l(w,U,L,z,τ) ∧
    marginal_sat_l(F,σ,τ)⟫

include hw in
theoremₛ column_prices (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (od : Cond_order_d M D V D) (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
    (src : BooleanZF.Cba_d pairs A R o) (big : BooleanZF.Cba_d pairs U L z)
    (ro : Regular_d M C S U L z)
    (old : BooleanZF.Cbh_d pairs A R o U L z F)
    (fi : ∀ x y p, ent x p F → ent y p F → x = y)
    (image : ∀ y, M.mem y X ↔ ∃ x, ent x y F)
    (col : Completed_d pairs C D V f z U L X)
    (paid : Fa_d pairs w D V b C S f) :
    ExtendsPrices_d pairs w A R o U L z F := by
  intro σ prob
  obtain_dep ⟨B,T,G,reg,alg,emb⟩ := col
  obtain_dep ⟨j,pj,law⟩ := common_range_price Z src alg big old fi image
    emb.1 emb.2.2.1 emb.2.2.2.1 prob
  obtain_dep ⟨τ,pt,agree⟩ := quotient_extension Z enum onto w D V b B T z U L z G j
    hw od hb top reg alg big emb.1 emb.2.2.1 (paid _ _ _ _ _ _ _ reg alg ro big emb) pj
  refine ⟨τ,pt,?_⟩
  intro x p r s xp xr ps
  obtain_dep ⟨y,yp⟩ := (emb.2.2.2.1 _).mp ((image _).mpr ⟨x,xp⟩)
  exact agree _ _ _ _ yp ((law _ _ _ xp yp _).mp xr) ps

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
