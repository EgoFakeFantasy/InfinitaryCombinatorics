import Formalizations.UniversalNull.RandomLayer
import Formalizations.UniversalNull.SectionFubini
import Formalizations.UniversalNull.ExchangeBack

/-! Successive full random layers have an involutive interchange, with a projection and section on the positive orders. -/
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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
open Forest Insertion Samples.Disintegration RandomInput
variable {Φ Ψ Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
variable {Q₂ u₂ Z₁ L₁ O₁ Ω φ κ : M.Domain}
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X)
    (table₂ : ActualTable_d zf w I J b₂ W₂ t₂ A₂ T₂ D₂ F₂ z V₂ K₂ Q₂ X₂)
    (cols : PriceColumns_d pairs D V z I J K₂ H₂ z D₂ V₂ F₂ Φ₂ δ j)
open Prefix Compression
variable {I₀ J₀ h₀ h₂ Λ g₀ : M.Domain}
    (basis : CellBasis_d pairs w P N O I₀ J₀ z g₀ Λ Θ)
    (mask : MaskColumn_d pairs w P N I₀ Λ B R b t C S D h₀)
    (mask₂ : MaskColumn_d pairs w P N I₀ Λ I J b₂ t₂ C₂ S₂ D₂ h₂)
open Support
variable {Z₀ L₀ a' : M.Domain}
variable {δ' j' : M.Domain}
    (lo : RandomLayer_d zf w P N I₀ J₀ Λ z Z₀ L₀ a₀ B R b K H D V I J C Φ Ψ F δ' j' h₀ X)
    (hi : RandomLayer_d zf w P N I₀ J₀ Λ z D V z I J C K₂ H₂ D₂ V₂ I₂ J₂ C₂ Φ₂ Ψ₂ F₂ δ j h₂ X₂)

variable (Ξ : kpair_convention_l.Interpretation M) in
set_predicate InputSwap_d / inputSwap_m (D V z Φ Ψ D₂ V₂ Φ₂ Ψ₂ j g s) in M using Ξ :=
  ⟪inputPath_sat_l(D,V,z,Φ,Ψ,D₂,V₂,z,Φ₂,Ψ₂,Φ,g) ∧
    BooleanZF.cbh_sat_l(D₂,V₂,z,D₂,V₂,z,s) ∧ Formula.satisfies_isBijectionFromTo_iff(s,D₂,D₂) ∧
    (∀ x v i, entry_sat_l(x,v,g) → entry_sat_l(x,i,j) → entry_sat_l(v,i,s) ∧ entry_sat_l(i,v,s)) ∧
    ∀ x y, entry_sat_l(x,y,s) → entry_sat_l(y,x,s)⟫

include hw py onto lo hi in
theoremₛ input_swap : ∃ g s, InputSwap_d pairs D V z Φ Ψ D₂ V₂ Φ₂ Ψ₂ j g s := by
  obtain_dep ⟨ba,car,pt,A,T,t,W,S,c,f,E,k,st,_,_,_,Q,tab⟩ := lo
  obtain_dep ⟨_,_,_,A₂,T₂,t₂,W₂,S₂,c₂,f₂,E₂,k₂,st₂,col,_,_,Q₂,tab₂⟩ := hi
  have bs : BooleanStage_d pairs B R := ⟨_,_,_,ba,car.1⟩
  obtain_dep ⟨g,s,path,sw,bij,flip,_⟩ :=
    section_fubini Z enum onto w P B R b K H z A T t W C S c f D V F E k Ψ Φ I J C K₂ H₂ A₂ T₂ t₂
      W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂ Q X Q₂ X₂ δ j hw py bs st pt.1 st₂ tab tab₂ col
  exact ⟨g,s,path,sw,bij,flip,fun _ _ =>
    exchange_back Z hw py enum onto st pt.1 st₂ col path sw flip⟩

include hi in
theoremₛ input_swap_section (ex : InputSwap_d pairs D V z Φ Ψ D₂ V₂ Φ₂ Ψ₂ j g s) :
    ∃ p l, ProjectSection_d pairs I₂ J₂ I₂ J₂ p l ∧
      ∀ x y, ent x y l ↔ M.mem x I₂ ∧ ent x y s := by
  obtain_dep ⟨_,_,part,_,_,_,_,_,_,_,_,_,st,_⟩ := hi
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alg,_⟩ := st
  have full := whole_old Z D₂ V₂ z
  exact closed_section Z alg alg full full ex.2.1 ex.2.2.1.1.2
    (fun _ _ xy _ => ex.2.1.function.output_mem_of_pairMember xy) part.1 part.1

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
