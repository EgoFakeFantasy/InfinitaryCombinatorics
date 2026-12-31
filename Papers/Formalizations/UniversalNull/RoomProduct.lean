import Formalizations.UniversalNull.RoomOperations
import Formalizations.UniversalNull.AmbientSize

/-! The same collection of representatives contains the full relative product and both embedding graphs. -/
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
open Forest Insertion Samples BooleanZF Compression Support
open RandomInput Samples.Pricing
variable {Γ Δ Ω Θ Ξ Φ Ψ : M.Domain}
    (ia : M.IsInfiniteCardinal pairs w a) (sk : Ground.Level_d pairs a k)
    (ik : M.IsInfiniteCardinal pairs w k)
variable (room : Room_d pairs w P u a k Γ Ξ)

include hw ia room in
theoremₛ room_product {R₁ z₁ Θ : M.Domain}
    (sa : Ground.Level_d pairs w a) (left : Cba_d pairs A R z) (part : PositivePart_d M A R z C S)
    (right : Cba_d pairs A₁ R₁ z₁) (pos : PositivePart_d M A₁ R₁ z₁ Q N)
    (a₀ : M.MemberSubset A Ξ) (a' : M.MemberSubset A₁ Ξ)
    (size : card A a) (small : card A₁ a)
    (stage : ProductStage_d pairs D W A R z C S f A₁ R₁ z₁ Q N l X T j m B H o E F Ψ h α Φ g β G)
    (graph : M.IsSetRelation pairs H)
    (price : Probability_d pairs w B H o Θ) :
    M.mem B Ξ ∧ M.MemberSubset B Ξ ∧ M.mem H Ξ ∧ M.mem h Ξ ∧ M.mem g Ξ ∧ card B a := by
  have sb := product_budget Z hw sa left part right pos size small stage price
  obtain ⟨grid,_,_,_,⟨ro,_⟩,⟨_,first,_⟩,⟨_,second,_⟩,_⟩ := stage
  have ca : M.MemberSubset C A := fun _ h => ((part.1 _).mp h).1
  have qa : M.MemberSubset Q A₁ := fun _ h => ((pos.1 _).mp h).1
  obtain ⟨sub,count⟩ := room_grid Z hw ia room (fun _ h => a₀ _ (ca _ h)) (fun _ h => a' _ (qa _ h))
    (CantorMass.trans Z (CantorMass.inc Z ca) size) (CantorMass.trans Z (CantorMass.inc Z qa) small) grid
  have bx := room_regular Z room sub count ro
  exact ⟨room.2.2.2.1 _ bx sb,bx,room_order Z hw ia room bx sb ro graph,
    room_function Z hw ia room a₀ bx size sb first.function,room_function Z hw ia room a' bx small sb second.function,sb⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
