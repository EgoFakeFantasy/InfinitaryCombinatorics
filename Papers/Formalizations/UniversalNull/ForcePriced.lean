import Formalizations.UniversalNull.MapCheckedRow
import Formalizations.UniversalNull.PricedReopening
import Formalizations.UniversalNull.ForceFloor
import Formalizations.UniversalNull.ForceChange

/-! Transport the random input theorem in the same forcing extension as the given base charge. -/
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
open RandomInput
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
open Forest Insertion Samples.Pricing
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ F₀ G₀ k₀ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (adm : Admissible_d pairs w P h l)

open BooleanZF Samples Samples.Mesh Birth
variable {χ π Γ χ₀ : M.Domain}
open Prefix Support
variable (src : Cba_d pairs Y L o) (pos : PositivePart_d M Y L o B R)
open Samples.Average
open Samples.Disintegration
variable (cols : PriceColumns_d pairs Y L o B R K H z D V F Φ δ j)
local_alias "ip" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
variable (reg : Forest.Regular_d M B R K H z)
    (ba : Cba_d pairs K H z) (alg : Cba_d pairs D V z)
    (mask : Cba_d pairs I J z) (qi : Inclusion_d pairs I J z D V z h)

attribute [local simp] ck_force_at_closed_l

variable (M : Structure.{u}) in
set_predicate PricePersists_d / pricePersists_m (w K H z D V F I J h g Λ Δ X χ Y L o δ j E S b) in M :=
  ⟪checkedRow_sat_l[⟨pricedReopening_m,pricedReopening_m_freeClosed⟩]
    (rowₛ[w,K,H,z,D,V,F,I,J,h,g,Λ,Δ,X,χ,Y,L,o,δ,j],E,S,b)⟫

include hw src cols reg ba alg mask qi onto in
theoremₛ force_priced (od : Cond_order_d M E S E) (hb : M.mem b E)
    (first : ChangePersists_d M w K H z D V F I J h g Λ Δ X χ E S b) :
    PricePersists_d M w K H z D V F I J h g Λ Δ X χ Y L o δ j E S b := by
  apply map_checked_row Z od hb enum onto changedReopening_m_freeClosed pricedReopening_m_freeClosed first
  intro Ω gs e inj full ξ source known η dest
  obtain_dep ⟨seq,surj⟩ := extension_countable_l zf (B := E) (R := S) (z := E) (G := Ω) enum onto
  have zz := preserves_zfc_l od Z gs
  have nat := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l zz)) hw
  have square : ∀ x y, Entry_d _ x y (e j) → ∃ v, Entry_d _ v x (e δ) ∧ Entry_d _ v y (e F) := by
    intro x y xy
    obtain_dep ⟨a,b,ab,rfl,rfl⟩ := image_entry_pull_l kp zz.1 e inj full xy
    obtain_dep ⟨v,va,vb⟩ := (cols.2.2.2.1 _ _).mp ab
    have edge := image_entry_iff_l e inj full (KP.exists_pair kp) zz.1
    exact ⟨e v,(edge _ _ _).mp va,(edge _ _ _).mp vb⟩
  have prior := (changedReopening_sat_l (ip zz) zz.1 (ZFC.models_zf_l zz) ξ).mp known
  apply (pricedReopening_sat_l (ip zz) zz.1 (ZFC.models_zf_l zz) η).mpr
  rcases ξ with ⟨v,free⟩
  rcases η with ⟨u,free'⟩
  dsimp only at source dest prior ⊢
  subst v u
  exact priced_reopening zz nat seq surj (checked_opens Z zz e inj full reg)
    ((boolean_iff zz).mp (transfer_finite_boolean Z zz e inj full alg))
    ((boolean_iff zz).mp (transfer_finite_boolean Z zz e inj full mask))
    (transfer_inclusion Z zz e inj full qi)
    ((boolean_iff zz).mp (transfer_finite_boolean Z zz e inj full src))
    ((boolean_iff zz).mp (transfer_finite_boolean Z zz e inj full ba))
    (check_hom Z zz e inj full cols.1.toBh_d) square prior

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
