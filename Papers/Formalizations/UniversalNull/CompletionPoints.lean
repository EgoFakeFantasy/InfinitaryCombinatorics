import Formalizations.UniversalNull.LabelledGeneric
import Formalizations.UniversalNull.OpenPart
import Formalizations.UniversalNull.PathSquare
import Formalizations.UniversalNull.ClosedEmbedding

/-! The principal embedding into the positive completion, even for orders lacking a largest point. -/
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
open Forest Insertion Samples BooleanZF Compression Support

theoremₛ completion_points (ord : Cond_order_d M C S C) (ro : Regular_d M C S A R z)
    (alg : Cba_d pairs A R z) (pos : PositivePart_d M A R z U T) :
    ∃ h, OpenPart_d pairs C S A R z U T h ∧ Dmap_d C S C U T U h := by
  obtain_dep ⟨L,p,_,id⟩ := identity_section Z U T
  have iso : M.IsSetBijectionFromTo pairs L U U :=
    ⟨⟨p.1,fun _ _ _ ix jx => ((id _ _).mp ix).2.symm.trans ((id _ _).mp jx).2⟩,p.2.1⟩
  have code := opens_on Z ro pos iso (R := T) (by
    intro a b X Y ax by'
    rw [((id _ _).mp ax).2,((id _ _).mp by').2])
  obtain_dep ⟨h,fh,read⟩ := principal_labels Z ord code
  refine ⟨h,⟨ro,alg,pos,fh,?_⟩,label_dense Z ord code fh read⟩
  intro a x ax
  obtain_dep ⟨_,y,xy,pr⟩ := (read _ _).mp ax
  exact ((id _ _).mp xy).2 ▸ pr

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
