import Formalizations.UniversalNull.QuotientRatings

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

theoremₛ rate_for_restriction (res : Restricted_d M C S T) (rate : RatedOn_d pairs w C S H) :
    Rating_d pairs w C T H := by
  obtain_dep ⟨V,old,_,A,R,z,f,ro,big,pf,law⟩ := rate
  have same p q : ent p q V ↔ ent p q T := (old _ _).trans (res _ _).symm
  have opens (X : M.Domain) : Ropen_d C V C X ↔ Ropen_d C T C X := by
    simp only [Ropen_d,YesMetaZFC.Model.Forcing.Internal.Regular_d,YesMetaZFC.Model.Forcing.Internal.Lower_d,Dense_d,Below_d,same]
  refine ⟨A,R,z,f,⟨fun X => (ro.1 _).trans (opens _),ro.2⟩,big,pf,?_⟩
  intro p r
  refine (law _ _).trans ?_
  simp only [Rpr_d,opens]

theoremₛ rated_suborder (sub : M.MemberSubset Y C) (res : Restricted_d M C S T)
    (rate : RatedOn_d pairs w Y T H) : RatedOn_d pairs w Y S H := by
  obtain_dep ⟨V,old,ord,r⟩ := rate
  refine ⟨V,?_,ord,r⟩
  exact fun x y => (old _ _).trans ⟨fun h => ⟨h.1,h.2.1,((res _ _).mp h.2.2).2.2⟩,
    fun h => ⟨h.1,h.2.1,(res _ _).mpr ⟨sub _ h.1,sub _ h.2.1,h.2.2⟩⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
