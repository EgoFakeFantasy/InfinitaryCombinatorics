import Formalizations.UniversalNull.PriceColumns
import Formalizations.UniversalNull.ChangedReopening

/-! Transfer conditional agreement and nonzero values back through the principal representation. -/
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

include Z in
theoremₛ priced_agreement (od : Cond_order_d M N O N) (hp : M.mem P N)
    (top : ∀ x, M.mem x N → ent x P O)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (co : Composite_d M δ σ τ)
    (square : ∀ x y, ent x y j → ∃ v, ent v x δ ∧ ent v y F)
    (first : ∃ a, Check_d M P τ a ∧ NamedAgreement_d M N O P a F u) :
    ∃ k, Check_d M P σ k ∧ NamedAgreement_d M N O P k j u := by
  obtain_dep ⟨a,ca,ag⟩ := first
  obtain_dep ⟨k,ck,nk,_⟩ := zf_check_l M zf hp σ
  refine ⟨k,ck,force_agreement Z od hp top enum onto nk ag.2.1 ?_⟩
  intro Ω gs e chk inj full U V vu vv
  have good := read_agreement Z od hp top ag Ω gs e chk inj full _ _ (chk _ _ ca) vv
  have ez := preserves_zfc_l od Z gs
  have eq := qval_unique_l vu (chk _ _ ck)
  subst U
  intro x y r xy xr
  obtain_dep ⟨i,m,im,rfl,rfl⟩ := image_entry_pull_l kp ez.1 e inj full xy
  obtain_dep ⟨l,r,lr,li,rfl⟩ := image_entry_pull_l kp ez.1 e inj full xr
  obtain rfl := inj li
  obtain_dep ⟨v,vi,vm⟩ := square _ _ im
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) ez.1
  exact good _ _ _ ((edge _ _ _).mp vm) ((edge _ _ _).mp ((co _ _).mpr ⟨_,vi,lr⟩))

include Z in
theoremₛ priced_hit (ff : fn δ K Y) (co : Composite_d M δ σ τ)
    (xp : ent X p δ) : ChargeHit_d M τ X ↔ ChargeHit_d M σ p := by
  constructor
  · rintro ⟨r,xr,positive⟩
    obtain_dep ⟨q,xq,qr⟩ := (co _ _).mp xr
    exact ⟨r,ff.1.2 _ _ _ xq xp ▸ qr,positive⟩
  rintro ⟨r,pr,positive⟩
  exact ⟨r,(co _ _).mpr ⟨p,xp,pr⟩,positive⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
