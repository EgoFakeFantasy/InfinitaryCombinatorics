import Formalizations.UniversalNull.PriceColumns
import Formalizations.UniversalNull.InputPath
import Formalizations.UniversalNull.OrbitProduct

/-! The identification of a Boolean algebra with the regular opens of its positive order commutes with the cylinder of a projection. -/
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
    (leg : ProjectSection_d pairs B R B₀ R₀ q Δ)
    (move : Cbh_d pairs Y₀ L₀ a₀ Y₁ L₁ a₁ m₀)
    (cut : ∀ i j, ent i j Δ ↔ M.mem i B₀ ∧ ent i j m₀)
    (col₀ : PriceColumns_d pairs Y₀ L₀ a₀ B₀ R₀ K₃ H₀ o K₀ E₀ F₀ Φ₁ δ₀ j₀)
    (col₁ : PriceColumns_d pairs Y₁ L₁ a₁ B R K H z D V F Φ δ j₁)
    (pull : Embedding_d pairs B q K₃ H₀ o K H L Y)

include stage old src pos leg move cut col₀ col₁ pull in
theoremₛ column_square (xy : ent x y L) :
    ∃ p r, ent x p δ₀ ∧ ent y r δ ∧ ent p r m₀ := by
  obtain_dep ⟨od,_,_,reg₀,_,_⟩ := old
  obtain_dep ⟨_,_,_,reg,_⟩ := stage
  have eq := Z.1.eq_of_same_members z o (fun a => iff_of_false (reg.2.1 a) (reg₀.2.1 a))
  subst z
  have ox := (reg₀.1 _).mp (pull.1.function.input_mem_of_pairMember xy)
  have oy := (reg.1 _).mp (pull.1.function.output_mem_of_pairMember xy)
  obtain_dep ⟨p,hp,read⟩ := represented_part Z src pos ox
  by_cases zero : p = a₀
  · have empty : x = o := by
      apply Z.1.eq_of_same_members
      intro i
      refine iff_of_false (fun ix => ?_) (reg₀.2.1 i)
      obtain ⟨ib,ip⟩ := (read i).mp ix
      obtain ⟨hi,ne⟩ := (pos.1 _).mp ib
      exact ne (src.order.antisymm _ _ hi src.bot_mem (zero ▸ ip) (src.bot_le _ hi))
    subst x
    obtain rfl := pull.1.function.1.2 _ _ _ xy pull.1.zero
    exact ⟨_,_,col₀.1.zero,col₁.1.zero,move.zero⟩
  have pb := (pos.1 _).mpr ⟨hp,zero⟩
  obtain_dep ⟨r,hr,pr⟩ := leg.2.1.2.2 _ pb
  have px : Rpr_d B₀ R₀ B₀ p x := by
    refine ⟨ox,(read _).mpr ⟨pb,src.order.refl _ hp⟩,?_⟩
    intro W ow pw i ix
    obtain ⟨ib,ip⟩ := (read i).mp ix
    exact ow.2.1 _ _ pb ⟨ib,Insertion.proper Z ib,(pos.2 _ _).mpr ⟨ib,pb,ip⟩⟩ pw
  have ry := section_principal Z od leg.1 leg.2 pr px oy ((pull.2.1 _ _).mp xy).2
  obtain_dep ⟨X,op,xp⟩ := col₀.2.2.2.2.1 _ pb
  obtain_dep ⟨Y,op',yr⟩ := col₁.2.2.2.2.1 _ hr
  exact ⟨_,_,op.unique_l zf px ▸ xp,op'.unique_l zf ry ▸ yr,((cut _ _).mp pr).2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
