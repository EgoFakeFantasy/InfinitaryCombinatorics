import Formalizations.UniversalNull.InputConjugacy
import Formalizations.UniversalNull.TableChange
import Formalizations.UniversalNull.InputPath
import Formalizations.UniversalNull.PriceColumns

/-! A possibly noninvertible change of random input commutes with base extension. Columns and clopen sets suffice by complete generation. -/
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
variable (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ F₀ G₀ k₀ : M.Domain}
    (old : RandomStage_d pairs w P B₀ R₀ b₀ K₃ H₀ o A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ K₀ E₀ F₀ G₀ k₀ Ψ₁ Φ₁)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (path : InputPath_d pairs K₀ E₀ o Φ₁ Ψ₁ D V z Φ Ψ Δ h)
open BooleanZF Samples Samples.Average Samples.Disintegration Birth Prefix Support
variable {χ₀ χ δ₀ L₀ L₁ j₀ j₁ m₀ J₀ I₀ I₁ J₁ Q₀ : M.Domain}
    (src : Cba_d pairs Y₀ L₀ a₀) (pos : PositivePart_d M Y₀ L₀ a₀ B₀ R₀)
    (dst : Cba_d pairs Y₁ L₁ a₁) (pos₁ : PositivePart_d M Y₁ L₁ a₁ B R)
    (chart : RealizesChange_d pairs w P U m)
    (act₀ : InputChange_d pairs P K₀ E₀ o Φ₁ Ψ₁ m r₀ χ₀)
    (act : InputChange_d pairs P D V z Φ Ψ m r₁ χ)

include hw py stage old onto path src pos chart act₀ act in
theoremₛ chart_square (xy : ent x y h) :
    ∃ i j, ent x i χ₀ ∧ ent y j χ ∧ ent i j h := by
  have gen := stage_generated Z hw py src pos old enum onto
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cm,_⟩ := old
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_⟩ := stage
  obtain_dep ⟨F,ff,fg⟩ := compose_graph Z act₀.1 path.1
  obtain_dep ⟨G,gg,gh⟩ := compose_graph Z path.1 act.1
  have eq : F = G := by
    apply rigid_input Z gen ba (compose_complete Z act₀.1 path.1 fg ff)
      (compose_complete Z path.1 act.1 gh gg)
    · intro p i pi v iv
      obtain_dep ⟨q,j,_,qj,ij⟩ := path.2.1 _ _ pi
      have vi := (fg _ _).mpr ⟨i,act₀.2.1 _ _ pi,ij⟩
      exact ff.1.2 _ _ _ vi iv ▸ (gh _ _).mpr ⟨j,ij,act.2.1 _ _ qj⟩
    intro W i wi v iv
    obtain_dep ⟨Y,pre,cl⟩ := chart.1 W (cm.2 _ _ wi).1
    obtain_dep ⟨j,_,yj⟩ := cm.1 _ cl
    obtain_dep ⟨a,wa,ia⟩ := path.2.2 _ _ wi
    obtain_dep ⟨b,yb,jb⟩ := path.2.2 _ _ yj
    have vi := (fg _ _).mpr ⟨j,act₀.2.2.1 _ _ _ _ pre wi yj,jb⟩
    exact ff.1.2 _ _ _ vi iv ▸ (gh _ _).mpr ⟨a,ia,act.2.2.1 _ _ _ _ pre wa yb⟩
  subst G
  obtain_dep ⟨i,hi,xi⟩ := act₀.1.function.2.2 _ (path.1.function.input_mem_of_pairMember xy)
  obtain_dep ⟨j,_,ij⟩ := path.1.function.2.2 _ hi
  obtain_dep ⟨r,xr,rj⟩ := (gh _ _).mp ((fg _ _).mpr ⟨i,xi,ij⟩)
  exact ⟨i,j,xi,path.1.function.1.2 _ _ _ xr xy ▸ rj,ij⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
