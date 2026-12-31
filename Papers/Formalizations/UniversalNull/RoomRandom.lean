import Formalizations.UniversalNull.AmbientSize
import Formalizations.UniversalNull.RoomOperations
import Formalizations.UniversalNull.HereditaryCodes
import Formalizations.UniversalNull.RandomFamily

/-! Select the full random extension before computing any path maps. Every old cut uses this same choice. -/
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

include hw py ia room in
theoremₛ room_random (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (sa : Ground.Level_d pairs w a) (empty : ∀ x, ¬ M.mem x u) (base : Cba_d pairs U L u)
    (sub : M.MemberSubset U Ξ) (size : card U a) (price : Probability_d pairs w U L u σ)
    (part : PositiveCarrier_d pairs U L u E J c) :
    ∃ K B A T t W C S y f H O G N l Ψ Φ ι τ,
      RandomStage_d pairs w P E J c K B u A T t W C S y f H O G N l Ψ Φ ∧
      M.mem H Ξ ∧ M.MemberSubset H Ξ ∧ M.mem O Ξ ∧ M.mem ι Ξ ∧ card H a ∧
      Cbh_d pairs U L u H O u ι ∧ (∀ i j x, ent i x ι → ent j x ι → i = j) ∧
      (∀ i x, ent i x Φ ↔ M.mem i E ∧ ent i x ι) ∧
      PaidLeg_d pairs w U L u H O u ι ∧ ExtendsPrices_d pairs w U L u H O u ι ∧
      Probability_d pairs w H O u τ ∧ Marginal_d M ι σ τ ∧
      RandomFamily_d pairs w U L u E Φ Ψ H O u ι := by
  obtain ⟨ee,je,ce⟩ := room_carrier Z hw ia room part sub size
  obtain_dep ⟨r,rj⟩ := (pairs).total J c
  obtain_dep ⟨d,de⟩ := (pairs).total E r
  have dx := room_kpair Z hw ia room de ee (room_kpair Z hw ia room rj je ce)
  have ex : ∃ H O, StageRequest_d pairs w P u a d H O := by
    obtain_dep ⟨K,B,A,T,t,W,C,S,y,f,H,O,G,N,l,Ψ,Φ,st⟩ :=
      random_on_carrier Z hw py enum onto base part empty
    obtain_dep ⟨ι,_,_,_,_,extend,_⟩ := random_family Z hw py enum onto base st part
    obtain_dep ⟨τ,p,_⟩ := extend _ price
    exact ⟨H,O,random_budget Z hw py enum onto base st part sa size p,E,r,J,c,de,rj,
      K,B,A,T,t,W,C,S,y,f,G,N,l,Ψ,Φ,st⟩
  obtain_dep ⟨H,O,req,hx,ox⟩ := room.2.2.2.2 d dx ex
  obtain_dep ⟨small,E',r',J',c',de',rj',K,B,A,T,t,W,C,S,y,f,G,N,l,Ψ,Φ,stage⟩ := req
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M de de'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M rj rj'
  obtain_dep ⟨ι,h,inj,read,leg,extend,fam⟩ := random_family Z hw py enum onto base stage part
  obtain_dep ⟨τ,pt,agree⟩ := extend _ price
  exact ⟨K,B,A,T,t,W,C,S,y,f,H,O,G,N,l,Ψ,Φ,ι,τ,stage,room.2.2.2.1 _ hx small,hx,ox,
    room_function Z hw ia room sub hx size small h.function,small,h,inj,read,leg,extend,pt,agree,fam⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
