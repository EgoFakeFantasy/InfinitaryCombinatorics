import Formalizations.UniversalNull.ComparisonCross
import Formalizations.UniversalNull.PanelAgreement

/-! From local probes at the base and equality of the tested moments to equality of conditional probability names after transport. -/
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
open Prefix
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (part : PositivePart_d M B S z N O) (big : Cond_order_d M N O N)
    (hi : M.mem b₀ N) (roof : ∀ a, M.mem a N → ent a b₀ O)
    (nt : NamedCharge_d M w N O b₀ A E o t) (nu : NamedCharge_d M w N O b₀ C L c u)
    (tx : PartRead Z w N O b₀ t A B T₀) (ty : PartRead Z w N O b₀ u C B T₁)
    (hx : M.mem x A) (hy : M.mem y C) (sw : Cbh_d pairs B S z B S z χ)
    (tests : HasComparisons_d pairs w B S z T Q D χ A T₀ x C T₁ y)
variable (reg : Forest.Regular_d M D R K H a₀)
    (hb : M.mem b D) (top₀ : ∀ p, M.mem p D → ent p b R)
    (joint : NamedCharge_d M w D R b B S z v)
    (truth : TruthDigits_d M w D R b v B K T) (ct : ContinuousName Z ord w b B S v)
    (live : ∀ d, M.mem d B → d ≠ z → ∃ p, M.mem p D ∧ ChargeAt_d M D R b v d p)
    (sub : M.MemberSubset Q B) (closed : StableMeets_d pairs B S Q)
    (gen : ∀ H, Old_d pairs B S z H → M.MemberSubset Q H → M.MemberSubset B H)
    (top : ∀ x, Bsup_d pairs B S B x → M.mem x Q)
variable (proj : Projection_d pairs N O N O f)
    (sec : Section_d pairs N O N O f l)
    (onpos : ∀ Y W, M.mem Y N → ent Y W χ → ent Y W l)
    (mvd : Nmap_d M l u u₁)

include hw alg onto part big hi roof nt nu tx ty sw ord reg hb top₀ joint truth ct live sub closed gen top proj sec onpos mvd in
theoremₛ comparison_agreement
    (bound : ∀ y x, ent y x h → M.mem y C ∧ M.mem x A)
    (data : ∀ y x, ent y x h → HasComparisons_d pairs w B S z T Q D χ A T₀ x C T₁ y) :
    NamedAgreement_d M N O b₀ u₁ h t := by
  have nv := mapped_state Z hw big big proj hi roof sec hi roof nu mvd enum onto
  apply agreement_of_cross Z big enum onto hi roof nv nt (fun y x yx => (bound _ _ yx).2)
  intro y x yx
  obtain ⟨hy,hx⟩ := bound _ _ yx
  exact comparison_cross Z hw alg ord enum onto part big hi roof nt nu tx ty hx hy sw (data _ _ yx)
    reg hb top₀ joint truth ct live sub closed gen top proj sec onpos mvd

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
