import Formalizations.UniversalNull.CheckedAgreement
import Formalizations.UniversalNull.ActedCuts
import Formalizations.UniversalNull.ReopenedColumns
import Formalizations.UniversalNull.PartExpectation
import Formalizations.UniversalNull.ReplaceMoment

/-! Averages still transfer to transformed and masked digit tables after further forcing. -/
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
open Forest Insertion YesMetaZFC.SetTheory.InnerModel
open Samples Samples.Pricing Samples.Average Samples.Disintegration Birth BooleanZF
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (inj : Function.Injective ι) (full : ∀ q v, N₁.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "tar" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj full (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l ι inj full
open RandomInput
variable {Φ Ψ : M.Domain}
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X)
    (hom : Bh_d pairs K H z K H z G)
    (tm : Pricing.Table_d M w D K U)
    (marks : ∀ x, M.mem x D → ∀ n, M.mem n w → ∀ k, M.mem k w → ∀ Y,
      Mark_d M U x n k Y ↔ ∃ X', Mark_d M X x n k X' ∧ ent X' Y G)
    (wb : M.mem W₁ K)
    (sw : SwitchedTable_d pairs w D K H z W₁ U T₀)
    (hx : M.mem x D) (ag : MarkAgreement_d M w T₀ x X y)
    (seq : Nat → N₁.Domain) (surj : Function.Surjective seq)

include Z hw py Z' inj full stage table hom tm marks wb sw hx ag surj in
theoremₛ reopened_mask {σ' r' : N₁.Domain}
    (est : Expected_d tar (ι w) (ι K) (ι H) (ι z) σ' (ι X) (ι y) r') :
    Expected_d tar (ι w) (ι K) (ι H) (ι z) σ' (ι T₀) (ι x) r' := by
  have st := stage
  obtain_dep ⟨_,_,_,reg,ba,_⟩ := st
  have actual := table
  obtain_dep ⟨_,_,_,_,_,_,_,tab⟩ := actual
  have nat := image_omega_kp_l ι inj full zf (ZF.modelsKP (ZFC.models_zf_l Z')) hw
  have old := (boolean_iff Z').mp (transfer_finite_boolean Z Z' ι inj full ba)
  have emb := check_hom Z Z' ι inj full hom
  refine replace_moment Z' nat (checked_opens Z Z' ι inj full reg)
    (checked_mark_agreement Z Z' ι inj full ag) ?_ est
  intro J F big
  obtain_dep ⟨L,pan,pass⟩ := project_panel_finite Z' big old emb
  obtain_dep ⟨f,col⟩ := reopened_columns Z hw py stage table Z' ι inj full seq surj hx J L pan
  have up := mapped_column Z' (checked_mark_table Z Z' ι inj full tab) emb.function
    (checked_mapped_marks Z Z' ι inj full marks) pan big pass ((im).mpr hx) col
  exact restrict_panel_column Z' nat ((im).mpr hx) big (checked_switch Z hw Z' ι inj full ba wb tm sw)
    (checked_mark_table Z Z' ι inj full tm) ⟨f,up⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
