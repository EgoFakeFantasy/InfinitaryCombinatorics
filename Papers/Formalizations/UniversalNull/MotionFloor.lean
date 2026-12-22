import Formalizations.UniversalNull.SpatialPath
import Formalizations.UniversalNull.ProjectedFloor

/-! A positive ground mark transports to a uniform positive lower bound on every moved principal column it contains. -/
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

include hw py onto stage part adm table aut rev lifted mot in
theoremₛ motion_floor (hx : M.mem X D) (m : Mesh Z hw) (hd : M.mem d w)
    (pos : ∃ i, M.mem i d) (mark : Mark_d M X₁ X m.val d L)
    (pl : M.mem p L) (pq : ent p q γ) (hq : M.mem q B)
    (qu : Rpr_d B R B q U) (xy : ent X y τ) : MarkFloor_d M w X₁ y U := by
  have st := stage
  obtain_dep ⟨_,_,_,base,_⟩ := st
  have tab : Pricing.Table_d M w D K X₁ := by
    obtain_dep ⟨_,_,_,_,_,_,_,tt⟩ := table
    exact tt
  have hl := mark_mem tab hx m.mem hd mark
  obtain_dep ⟨χ,hom,bj,col,cl,lower⟩ := spatial_floor Z hw py enum onto stage part adm table hx m hd pos mark
  obtain_dep ⟨u,_,xu⟩ := hom.function.2.2 _ hx
  obtain_dep ⟨pr,Δ,sec,flip⟩ := motion_projection Z aut
  obtain_dep ⟨j,path,send⟩ := spatial_path Z stage adm aut rev lifted mot flip hom bj col cl
  apply projected_floor Z hw py enum onto stage stage pr sec path table table (send _ _ _ xu xy)
    hl _ (lower _ xu)
  obtain_dep ⟨N,pull⟩ := rpull_exists_l zf B B π L
  have op := pull_regular Z pr pull ((base.1 _).mp hl)
  have qn := (read_pull Z pr pull ((rev _ _).mpr ⟨hq,pq⟩)).mpr pl
  intro t tu
  obtain_dep ⟨_,_,v,tv,vl⟩ := (pull _).mp (qu.2.2 _ op qn _ tu)
  exact ⟨v,vl,tv⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
