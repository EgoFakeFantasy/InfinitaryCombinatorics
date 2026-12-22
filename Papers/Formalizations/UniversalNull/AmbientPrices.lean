import Formalizations.UniversalNull.AmbientInclusion
import Formalizations.UniversalNull.ColumnPrices
import Formalizations.UniversalNull.ChangedInput
import Formalizations.UniversalNull.QuotientRatings

/-! Absolute probabilities are extended separately for each incoming arrow. A reduction of the target uses its actual subalgebra and the restriction of the corresponding extension. -/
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
open BooleanZF Compression Insertion Support
variable {A' B' T' H' V' D' Q' C' U' S' b' c' R' X' Y' z' f' g' h' I' : M.Domain}
open Forest Samples
variable (alg : Cba_d pairs H T z) (left : Old_d pairs H T z Q)
    (mid : Old_d pairs H T z A) (sub : M.MemberSubset Q A)
    (big : Cba_d pairs H' T' z') (left' : Old_d pairs H' T' z' Q')
    (mid' : Old_d pairs H' T' z' A') (sub' : M.MemberSubset Q' A')
    (hom : Cbh_d pairs H T z H' T' z' F)
    (inj : ∀ x y t, ent x t F → ent y t F → x = y)
open Samples.Pricing
variable (prices : ExtendsPrices_d pairs w H T z H' T' z' F)

include hw hom prices in
theoremₛ price_composition (second : ExtendsPrices_d pairs w H' T' z' A R o G)
    (comp : Composite_d M F G K) : ExtendsPrices_d pairs w H T z A R o K := by
  intro σ ps
  obtain_dep ⟨τ,pt,agree⟩ := prices σ ps
  obtain_dep ⟨ρ,pu,agree'⟩ := second τ pt
  refine ⟨ρ,pu,?_⟩
  intro x y r s xy xr ys
  obtain_dep ⟨t,xt,ty⟩ := (comp _ _).mp xy
  obtain_dep ⟨_,_,ff⟩ := pt.1
  obtain_dep ⟨l,_,tl⟩ := ff.2.2 _ (hom.function.output_mem_of_pairMember xt)
  exact value_agreement Z (ps.2.1 _ _ xr).1 (pt.2.1 _ _ tl).1 (pu.2.1 _ _ ys).1
    (agree _ _ _ _ xt xr tl) (agree' _ _ _ _ ty tl ys) hw

include Z in
theoremₛ price_identity (w H T z : M.Domain) (id : ∀ x y, ent x y F → y = x) :
    ExtendsPrices_d pairs w H T z H T z F := by
  intro σ ps
  refine ⟨σ,ps,?_⟩
  intro x y r s xy xr ys
  obtain rfl := id x y xy
  obtain_dep ⟨_,_,ff⟩ := ps.1
  obtain rfl := ff.1.2 _ _ _ xr ys
  exact same_digit_value Z (ps.2.1 _ _ xr).1

include big left' prices in
theoremₛ price_target :
    ExtendsPrices_d pairs w H T z Q' T' z' F := by
  intro σ ps
  obtain_dep ⟨τ,pt,agree⟩ := prices σ ps
  obtain_dep ⟨ρ,pu,read⟩ := ambient_price Z big left' pt
  exact ⟨ρ,pu,fun x y r s xy xr ys => agree _ _ _ _ xy xr ((read _ _).mp ys).2⟩

include alg left big left' hom inj in
theoremₛ public_trace (keep : ∀ x y, ent x y F → M.mem x Q → M.mem y Q') :
    ∃ L, Cbh_d pairs Q T z Q' T' z' L ∧
      (∀ x y p, ent x p L → ent y p L → x = y) ∧
      (∀ x y, ent x y L ↔ M.mem x Q ∧ ent x y F) := by
  obtain_dep ⟨L,h,l⟩ := closed_embedding Z alg big left left' hom keep
  exact ⟨L,h,fun _ _ _ xp yp => inj _ _ _ ((l _ _).mp xp).2 ((l _ _).mp yp).2,l⟩

include alg big left' hom in
theoremₛ change_target (land : ∀ x y, ent x y F → M.mem y Q') :
    Cbh_d pairs H T z Q' T' z' F := by
  obtain_dep ⟨L,h,l⟩ := closed_embedding Z alg big (whole_old Z H T z) left' hom
    (fun x y xy _ => land _ _ xy)
  have same := h.function.1.1.eq_of_pairMember_iff Z.1 hom.function.1.1 fun x y =>
    (l x y).trans ⟨And.right,fun xy => ⟨hom.function.input_mem_of_pairMember xy,xy⟩⟩
  exact same ▸ h

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
