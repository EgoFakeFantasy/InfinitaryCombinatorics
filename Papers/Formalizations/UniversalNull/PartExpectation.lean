import Formalizations.UniversalNull.PartColumn
import Formalizations.UniversalNull.RateIdentity

/-! Every finitely additive probability admits a mean for the masked values read on the original algebra. -/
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
open Forest Insertion Samples.Disintegration RandomInput
open Prefix
variable (alg : Cba_d pairs B S z) (part : PositivePart_d M B S z D R)
    (ord : Cond_order_d M D R D)
    (hb : M.mem b D) (top : ∀ a, M.mem a D → ent a b R)
    (nt : NamedCharge_d M w D R b A E o t)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
local_alias "atD" => extension_l M zf D R D

variable (tab : PartRead Z w D R b t A B T) (hx : M.mem x A) (pan : Panel_d pairs B S z J F)
variable (rate : Charge_d pairs w B S z σ) (sw : SwitchedTable_d pairs w A B S z W T Q)
    (reg : Forest.Regular_d M D R B S z) (truth : TruthDigits_d M w D R b t A B T)

include hw alg rate in
theoremₛ panel_expectation
    (avail : ∀ J F, Panel_d pairs B S z J F → ∃ f, Column_d pairs w J F Q x f) :
    ∃ r, Expected_d pairs w B S z σ Q x r := by
  obtain_dep ⟨J,I,H,F,tr,pan,_,ultra,law⟩ := votes_for_charge Z hw alg.toBoolean_d rate
  obtain_dep ⟨f,col⟩ := avail _ _ pan
  obtain_dep ⟨r,ms⟩ := mean_exists Z hw tr col.1
  have hr := mean_real Z hw tr col.1 ms
  refine ⟨r,hr,J,I,H,F,f,r,pan,tr,ultra,?_,col,ms,same_digit_value Z hr⟩
  obtain_dep ⟨_,_,_,ff,lim⟩ := limits_exist Z hw ultra B F
  intro y hy a ya
  obtain_dep ⟨b,_,yb⟩ := ff.2.2 _ hy
  exact ⟨b,lim _ _ yb,law _ _ _ ya (lim _ _ yb)⟩

include hw hx sw pan in
theoremₛ restrict_panel_column (table : Pricing.Table_d M w A B T)
    (avail : ∃ f, Column_d pairs w J F T x f) : ∃ g, Column_d pairs w J F Q x g := by
  obtain_dep ⟨f,col⟩ := avail
  obtain_dep ⟨g,cut⟩ := restrict_votes Z hw col.1 F W
  exact ⟨g,switched_column Z table hx sw pan col cut⟩

include hw alg part ord hb top nt onto tab hx rate sw in
theoremₛ part_expectation : ∃ r, Expected_d pairs w B S z σ Q x r := by
  apply panel_expectation Z hw alg rate
  intro J F pan
  exact restrict_panel_column Z hw hx pan sw tab.1 (part_column Z hw alg part ord hb top nt enum onto tab hx pan)

include hw alg ord hb top nt onto hx rate sw reg truth in
theoremₛ truth_expectation : ∃ r, Expected_d pairs w B S z σ Q x r := by
  apply panel_expectation Z hw alg rate
  intro J F pan
  exact restrict_panel_column Z hw hx pan sw truth.1 (column_exists Z enum onto ord hw reg alg truth.1 hx
    (truth_realizations Z ord reg hb top truth nt) pan)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
