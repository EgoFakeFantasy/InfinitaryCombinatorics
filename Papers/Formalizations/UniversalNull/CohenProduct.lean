import Formalizations.UniversalNull.CohenDom
import Formalizations.UniversalNull.Ordinary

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

include hw in
theoremₛ cohen_product (O : Cond_order_d M D V D) (hb : M.mem b D) (T : M.Domain) :
    ∃ Y F J C S f g A R z B U, prod Y T w ∧ (∀ p, M.mem p F ↔ Fn_d pairs w w Y p) ∧
      (∀ p q, ent p q J ↔ M.mem p F ∧ M.mem q F ∧ M.MemberSubset q p) ∧
      Cond_order_d M F J F ∧ OrdinaryAlgebra_d pairs D V F J C S f g A R z B U := by
  obtainₛ Y,prodY := ⟪T × w⟫ using pairs
  obtain_dep ⟨F,strings⟩ := ZF.fn_set_l pairs zf w w Y
  obtain_dep ⟨J,read,ord,_⟩ := subset_order_l M zf F
  obtain_dep ⟨o,empty,_⟩ := hw.1.1
  have ho := (strings o).mpr (ZF.fn_empty_l pairs zf hw empty)
  obtain_dep ⟨C,S,f,g,A,R,z,B,U,h⟩ := ordinary_in_model Z D V F J O ord ⟨b,hb⟩ ⟨o,ho⟩
  exact ⟨Y,F,J,C,S,f,g,A,R,z,B,U,prodY,strings,read,ord,h⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
