import Formalizations.UniversalNull.FixedLeg
import Formalizations.UniversalNull.BooleanLimits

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
open Forest Insertion Samples
variable {θ θ₀ θ₁ u₂ v₀ v₁ v₂ f₀ f₁ F₀ F₁ D₀ D₁ O₀ O₁ R₀ R₁ S₀ S₁ : M.Domain}
variable (line : OrderChain_d pairs θ E A)
local_alias "endpoints" => line.2.2.2.1
local_alias "bond" => line.2.2.2.2.1
local_alias "joins" => line.2.2.2.2.2.1
local_alias "triples" => line.2.2.2.2.2.2
variable {Δ Γ Λ Φ Ψ Ξ Θ z₀ z₁ : M.Domain}
variable (high : ThreadLimit_d pairs θ E A X R)
    (up : OpenPart_d pairs X R K₀ V₀ z₀ X₀ R₀ Φ)
    (upper : ∀ i, M.mem i θ → ∀ D V, OrderAt_d M E i D V → BooleanStage_d pairs D V)
open Support
variable {g₀ g₁ g₂ g₃ h₀ h₁ h₂ h₃ : M.Domain}

open Compression

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate LimitActions_d / limitActions_m () bound in M using I₀ :=
  ⟪∀ w θ E A X R K V z B T Φ S, Formula.satisfies_isOmega_iff(w) →
    booleanLine_sat_l(θ,E,A) → booleanLimit_sat_l(θ,E,A,X,R,K,V,z,B,T,Φ) →
    Formula.satisfies_cardinalLessOrEqual_iff(S,w) →
    (∀ F ∈ S, chainAut_sat_l(θ,E,A,F)) →
    ∃ Λ G U, limitAction_sat_l(w,θ,A,X,R,K,V,S,Λ,G,U) ∧ old_sat_l(K,V,z,U) ∧
      (∀ i ∈ θ, ∀ L, completedLeg_sat_l(θ,E,A,X,B,Φ,i,L) →
        (∀ F g f, entry_sat_l(F,g,Λ) → entry_sat_l(i,f,F) → equivariant_sat_l(L,f,g)) ∧
        ∀ p x, entry_sat_l(p,x,L) → (fixedAt_sat_l(S,i,p) ↔ x ∈ U)) ∧
      ∀ y ∈ B, y ∈ U → ∃ i ∈ θ, ∃ L p x, completedLeg_sat_l(θ,E,A,X,B,Φ,i,L) ∧
        fixedAt_sat_l(S,i,p) ∧ entry_sat_l(p,x,L) ∧ x ∈ U ∧ entry_sat_l(x,y,T)⟫

theoremₛ limit_actions : LimitActions_d pairs := by
  rintro w θ E A X R K V z B T Φ S hw ⟨line,upper⟩ ⟨high,up,_⟩ small gens
  obtain_dep ⟨Λ,G,U,act⟩ := limit_action Z hw line high up gens small
  refine ⟨Λ,G,U,act,fixed_closed Z up.2.1 act.2.2.2.2.1,?_,fun _ =>
    fixed_leg_dense Z line high up upper gens act⟩
  intro i hi L leg
  exact ⟨fun _ _ _ fg fi => completed_leg_motion Z up hi fi leg ((act.2.1 _ _).mp fg).2,
    fun _ _ => fixed_at_leg Z line high up upper gens act hi leg⟩

def limitActions : Sentence := ⟨limitActions_m,limitActions_m_freeClosed⟩

theoremₛ derives_limitActions : Derives ZFC limitActions := by
  apply Values.derive_on_countable_grounds
  intro N z _ _ η
  exact (limitActions_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (limit_actions z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
