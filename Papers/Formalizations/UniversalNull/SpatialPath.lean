import Formalizations.UniversalNull.SpatialFloor
import Formalizations.UniversalNull.KeyMovement
import Formalizations.UniversalNull.InputConjugacy

/-! Factor a diagonal motion into the spatial part and an input embedding fixing all clopen coordinates. -/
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
open RandomInput
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
open Forest Insertion Samples.Pricing
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ F₀ G₀ k₀ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (adm : Admissible_d pairs w P h l)
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X₁)
open BooleanZF Samples Samples.Mesh Birth
variable {χ π Γ χ₀ : M.Domain}
variable (aut : Aut_d M B R B π)
    (rev : ∀ p q, ent p q π ↔ M.mem p B ∧ ent q p γ)
    (lifted : Aut_d M D V D τ) (mot : InputMotion_d pairs w P B Φ Ψ γ τ l)

include aut in
theoremₛ motion_projection :
    Projection_d pairs B R B R π ∧ ∃ Δ, Section_d pairs B R B R π Δ ∧
      ∀ x y, ent x y Δ ↔ ent y x π := by
  obtain_dep ⟨Δ,inv,law⟩ := aut_inverse_l zf aut
  refine ⟨⟨(aut_bij_l Z.1 (KP.exists_pair kp) aut).1.1,?_,?_,?_⟩,Δ,
    ⟨(aut_bij_l Z.1 (KP.exists_pair kp) inv).1.1,fun _ _ xy => (law _ _).mp xy,?_⟩,law⟩
  · intro x hx
    obtain_dep ⟨p,px⟩ := aut.onto _ hx
    exact ⟨p,(aut.domain _ _ px).1,px⟩
  · exact fun _ _ _ _ px qy => (aut.order _ _ _ _ px qy).mp
  · intro p i pi u hu ui
    obtain_dep ⟨q,qu⟩ := aut.onto _ hu
    exact ⟨q,(aut.domain _ _ qu).1,(aut.order _ _ _ _ qu pi).mpr ui,qu⟩
  exact fun _ _ _ _ pi jq => aut.order _ _ _ _ pi ((law _ _).mp jq)

include Z stage adm aut rev lifted mot in
theoremₛ spatial_path (flip : ∀ x y, ent x y Δ ↔ ent y x π)
    (hom : Cbh_d pairs D V z D V z χ) (bj : M.IsSetBijectionFromTo pairs χ D D)
    (col : ∀ p x, ent p x Φ → ent x x χ)
    (cl : ∀ Y X y x, Pre_d M P h Y X → ent Y y Ψ → ent X x Ψ → ent y x χ) :
    ∃ j, InputPath_d pairs D V z Φ Ψ D V z Φ Ψ Δ j ∧
      ∀ X Y v, ent X Y χ → ent X v τ → ent Y v j := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_,_,cm,ff,_⟩ := stage
  obtain_dep ⟨s,sh,_,back⟩ := inverse_complete Z ba ba hom bj
  have th := complete_motion Z ba lifted
  obtain_dep ⟨j,fj,comp⟩ := compose_graph Z sh th
  have send X Y v (xy : ent X Y χ) (xv : ent X v τ) : ent Y v j :=
    (comp _ _).mpr ⟨X,(back _ _).mpr xy,xv⟩
  refine ⟨j,⟨compose_complete Z sh th comp fj,?_,?_⟩,send⟩
  · intro i x ix
    obtain_dep ⟨v,vi⟩ := aut.onto i (ff.input_mem_of_pairMember ix)
    obtain_dep ⟨y,_,vy⟩ := ff.2.2 v (aut.domain _ _ vi).1
    exact ⟨v,y,(flip _ _).mpr vi,vy,
      send _ _ _ (col _ _ ix) (mot.2.1 _ _ _ _ ((rev _ _).mp vi).2 ix vy)⟩
  intro U x ux
  have cu := (cm.2 _ _ ux).1
  obtain_dep ⟨Q,pre⟩ := pre_exists Z P l U
  have back := twin_pre Z (swap_twin Z adm.1) cu.1 pre
  obtain_dep ⟨y,_,qy⟩ := cm.1 _ (pre_clopen Z adm.1.2.1 adm.1.2.2.2.2 cu pre)
  exact ⟨x,ux,send _ _ _ (cl _ _ _ _ back qy ux) (mot.2.2.2 _ _ _ _ pre qy ux)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
