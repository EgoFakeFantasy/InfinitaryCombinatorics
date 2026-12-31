import Formalizations.UniversalNull.IntegralContinuity
import Formalizations.UniversalNull.ActualCharge
import Formalizations.UniversalNull.ContinuousPull
import Formalizations.UniversalNull.AvailableSection

/-! Use an actual table after arbitrary forcing. Every new marginal continuous on old directed joins admits a single named integral with the same continuity. -/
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
variable (alg : Cba_d pairs B S z) (tab : Pricing.Table_d M w A B T)
    (hx : M.mem x A) (n : Mesh Z hw)

open Forest Insertion Samples.Disintegration

open RandomInput YesMetaZFC.SetTheory.InnerModel
variable {Ψ Φ : M.Domain}
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
local_alias "ip" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))

include hw py stage table onto in
theoremₛ actual_approximation : DirectedApproximation_d pairs w B K H D V X := by
  obtain_dep ⟨a,na,ta,cont⟩ := actual_charge Z hw py stage table enum onto
  obtain_dep ⟨ord,hb,top,base,ba,_,_,_,_,_,_,_,_,_,_,_,alg,_⟩ := stage
  exact directed_approximation Z hw ba ord base enum onto hb top alg na ta cont

variable (od : Cond_order_d M I J I) (hi : M.mem i I) (top : ∀ p, M.mem p I → ent p i J)
    (na : NamedCharge_d M w I J i K H z a)
    (cont : ContinuousName Z od w i K H a)

include hw py stage table onto hi top na cont in
theoremₛ continuous_section :
    ∃ u, NamedCharge_d M w I J i D V z u ∧ SectionView Z od w i K H z X a u ∧
      ContinuousName Z od w i D V u := by
  obtain_dep ⟨u,nu,view⟩ := choose_section Z od enum onto hi top na
    (available_section Z hw py stage table enum onto od hi)
  have approx := actual_approximation Z hw py stage table enum onto
  obtain_dep ⟨_,_,_,base,_,_,_,_,_,_,_,_,_,_,_,_,alg,_⟩ := stage
  refine ⟨u,nu,view,?_⟩
  intro Γ gs e chk inj all g vg
  have zz := preserves_zfc_l od Z gs
  have nat := image_omega_kp_l e inj all zf (ZF.modelsKP (ZFC.models_zf_l zz)) hw
  obtain_dep ⟨f,vf⟩ := name_value_l (R := J) (z := I) (U := Γ) na.1
  exact integral_continuity Z hw zz e inj all nat base alg approx
    (cont Γ gs e chk inj all f vf) (read_charge Z od gs hi top e chk na vf)
    (read_charge Z od gs hi top e chk nu vg) (view Γ gs e chk inj all f g vf vg)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
