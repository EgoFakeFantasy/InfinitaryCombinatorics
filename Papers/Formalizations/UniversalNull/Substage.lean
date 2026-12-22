import Formalizations.UniversalNull.RandomStage
import Formalizations.UniversalNull.ClosedAlgebra
import Formalizations.UniversalNull.FixedSection

/-! Construct the full random stage on the fixed prefix, using exactly the bottom of the ambient regular-open algebra. -/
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
open Forest Insertion
open RandomInput Prefix Support
variable {G₀ : M.Domain}

open Support
include hw py in
theoremₛ substage (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (alg : BooleanZF.Cba_d pairs A₀ L o) (act : Action_d pairs A₀ L G₀ U)
    (small : PositivePart_d M U L o D V) (pq : Projection_d pairs E J D V q)
    (hc : M.mem c E) (top : ∀ i, M.mem i E → ent i c J)
    (empty : ∀ x, ¬ M.mem x z) :
    ∃ b K B A T t W C S y f H O G N k Ψ Φ, ent c b q ∧
      RandomStage_d pairs w P D V b K B z A T t W C S y f H O G N k Ψ Φ := by
  obtain_dep ⟨b,hb,cb⟩ := pq.1.2.2 c hc
  have od := part_order Z alg (fun _ h => ((act.2.2.2.2 _).mp h).1) small
  have up i (hi : M.mem i D) : ent i b V := by
    obtain_dep ⟨j,hj,ji⟩ := pq.2.1 _ hi
    exact pq.2.2.1 _ _ _ _ ji cb (top j hj)
  obtain_dep ⟨K,B,z',fam,bot,rel,ground⟩ := ropen_completion_l zf od
  have eq := Z.1.eq_of_same_members z' z fun x =>
    ⟨fun h => (bot x h).elim,fun h => (empty x h).elim⟩
  subst z'
  have ro : Forest.Regular_d M D V K B z := ⟨fam,bot,rel⟩
  obtain_dep ⟨A,T,t,W,C,S,y,f,H,O,G,N,k,Ψ,Φ,st⟩ := random_stage Z hw py od hb up ro ground enum onto
  exact ⟨b,K,B,A,T,t,W,C,S,y,f,H,O,G,N,k,Ψ,Φ,cb,st⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
