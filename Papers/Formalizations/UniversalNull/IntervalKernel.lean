import Formalizations.UniversalNull.EmbeddingFactor
import YesMetaZFC.SetTheory.Boolean.ProjectionKernel

/-! Use the Boolean interval and kernel theorems for cutting down a complete map. -/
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

open BooleanZF

theoremₛ zero_kernel_injective (src : Cba_d pairs D V z) (dst : Cba_d pairs N V z)
    (hom : Cbh_d pairs D V z N V z G) (test : ∀ x, ent x z G → x = z) :
    M.IsSetInjectionFromTo pairs G D N := by
  obtain_dep ⟨_,k,u,A,F,_,_,kz,neg,domain,cut,_,_,inj,_⟩ :=
    hom.kernel_l pairs zf src dst.toBoolean_d
  have eq := test k kz
  subst k
  have keep p q (pq : ent p q G) : ent p q F := by
    have hp := hom.function.input_mem_of_pairMember pq
    exact (cut.2 _ _).mpr ⟨(domain _).mpr ⟨hp,(neg.2 _ hp).mpr
      (fun _ m => (meet_bounds_d pairs src.order m).2)⟩,pq⟩
  exact ⟨hom.function,fun _ _ _ px qx => inj.2 _ _ _ (keep _ _ px) (keep _ _ qx)⟩

theoremₛ interval_projection (ba : Cba_d pairs D V z) (hs : M.mem s D) :
    ∃ N F, Cba_d pairs N V z ∧ Cbh_d pairs D V z N V z F ∧
      (∀ d, M.mem d N ↔ M.mem d D ∧ ent d s V) ∧
      (∀ x d, ent x d F ↔ M.mem x D ∧ Meet_d pairs D V x s d) := by
  obtain_dep ⟨N,interval⟩ := bi_exists_l pairs zf D V s hs
  obtain_dep ⟨F,proj,read⟩ := interval.project_l pairs zf ba.toBoolean_d
  exact ⟨N,F,interval.complete_l pairs ba,proj,interval.carrier,read⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
