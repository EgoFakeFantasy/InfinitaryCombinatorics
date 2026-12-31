import Formalizations.UniversalNull.KeyMovement
import Formalizations.UniversalNull.InputConjugacy

/-! The natural complete map on appended random inputs intertwines lifted actions whenever the base map intertwines the original ones and the spatial chart is shared. -/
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
open RandomInput BooleanZF
variable {Φ Ψ Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
    (split : BitSplit_d pairs w h l)
open Prefix
variable (part₂ : PositivePart_d M D₂ V₂ z I₂ J₂)
open Support Compression
variable {Γ₀ Γ₁ Γ₂ : M.Domain}
variable {π : M.Domain}

variable {Ψ' Φ' Γ' B' V' D' α' β' : M.Domain}
include hw py onto stage bs in
theoremₛ motion_path
    (big : Cba_d pairs D' V' z)
    (path : InputPath_d pairs D V z Φ Ψ D' V' z Φ' Ψ' Δ g)
    (src : Aut_d M D V D α) (dst : Aut_d M D' V' D' α')
    (first : InputMotion_d pairs w P B Φ Ψ β α h)
    (last : InputMotion_d pairs w P B' Φ' Ψ' β' α' h)
    (total : ∀ p, M.mem p B → ∃ q, ent p q β)
    (equ : Equivariant_d M Δ β β') : Equivariant_d M g α α' := by
  obtain_dep ⟨X',Y',o',ba,pos⟩ := bs
  have gen := stage_generated Z hw py ba pos stage enum onto
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alg,_,_,map,ff,_⟩ := stage
  apply input_conjugacy Z gen alg big path.1 src dst
  · intro p x px
    have hp := ff.input_mem_of_pairMember px
    obtain_dep ⟨q,pq⟩ := total _ hp
    obtain_dep ⟨y,_,qy⟩ := ff.2.2 _ (first.1 p hp q pq)
    obtain_dep ⟨r,i,pr,ri,xi⟩ := path.2.1 _ _ px
    obtain_dep ⟨s,j,qs,sj,yj⟩ := path.2.1 _ _ qy
    exact ⟨y,i,j,first.2.1 _ _ _ _ pq px qy,xi,yj,
      last.2.1 _ _ _ _ (equ _ _ _ _ pq pr qs) ri sj⟩
  intro U x ux
  obtain_dep ⟨r,twin⟩ := first.2.2.1
  have cu := (map.2 _ _ ux).1
  obtain_dep ⟨W,back⟩ := pre_exists Z P r U
  have cw := pre_clopen Z twin.2.1 twin.2.2.2.2 cu back
  have front := twin_pre Z (swap_twin Z twin) cu.1 back
  obtain_dep ⟨y,_,wy⟩ := map.1 _ cw
  obtain_dep ⟨i,ui,xi⟩ := path.2.2 _ _ ux
  obtain_dep ⟨j,wj,yj⟩ := path.2.2 _ _ wy
  exact ⟨y,i,j,first.2.2.2 _ _ _ _ front ux wy,xi,yj,last.2.2.2 _ _ _ _ front ui wj⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
