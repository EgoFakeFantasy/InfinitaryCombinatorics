import Formalizations.UniversalNull.FullChart
import Formalizations.UniversalNull.SpatialPullback
import Formalizations.UniversalNull.TrackMap

/-! Uniform positivity after any admissible spatial pullback fixing the base. -/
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

include hw py onto stage part adm in
theoremₛ spatial_transport :
    ∃ χ, Cbh_d pairs D V z D V z χ ∧ M.IsSetBijectionFromTo pairs χ D D ∧
      (∀ p x, ent p x Φ → ent x x χ) ∧
      (∀ Y X y x, Pre_d M P h Y X → ent Y y Ψ → ent X x Ψ → ent y x χ) ∧
      ∃ r, ent P r Ψ ∧ InputChange_d pairs P D V z Φ Ψ h r χ := by
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_,_,cm,_⟩ := st
  obtain_dep ⟨r,hr,pr⟩ := cm.1 _ (CantorMass.full hw P)
  obtain_dep ⟨χ,hom,bj,col,cl⟩ := spatial_pullback Z hw py enum onto stage adm
  refine ⟨χ,hom,bj,col,cl,r,pr,hom,col,cl,?_⟩
  intro x hx
  have cut := meet_of_le_l pairs ba.order hx hr (full_clopen_column Z hw py enum onto stage part pr hx)
  constructor
  · intro xz
    exact bj.1.2 _ _ _ xz hom.zero ▸ cut
  intro m
  exact (cut.unique_l pairs ba.order m).symm ▸ hom.zero

include hw py onto stage part adm table in
theoremₛ spatial_floor (hx : M.mem X D) (m : Mesh Z hw) (hd : M.mem d w)
    (pos : ∃ i, M.mem i d) (mark : Mark_d M X₁ X m.val d L) :
    ∃ χ, Cbh_d pairs D V z D V z χ ∧ M.IsSetBijectionFromTo pairs χ D D ∧
      (∀ p x, ent p x Φ → ent x x χ) ∧
      (∀ Y X y x, Pre_d M P h Y X → ent Y y Ψ → ent X x Ψ → ent y x χ) ∧
      ∀ y, ent X y χ → MarkFloor_d M w X₁ y L := by
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_⟩ := st
  obtain_dep ⟨n,chart⟩ := full_chart Z hw py adm
  obtain_dep ⟨χ,hom,bj,col,cl,r,pr,change⟩ := spatial_transport Z hw py enum onto stage part adm
  refine ⟨χ,hom,bj,col,cl,fun y yy => ?_⟩
  exact mark_floor Z hw py stage enum onto change table chart pr (ba.order.refl X hx)
    (full_clopen_column Z hw py enum onto stage part pr hx) yy m hd pos mark

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
