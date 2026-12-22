import Formalizations.UniversalNull.FastStage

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

variable (le : ∀ p, M.mem p B → ∀ q, M.mem q B → (ent p q R ↔ ent p q J))
include le

theoremₛ says_order (sub : M.MemberSubset X B) (hp : M.mem p B) :
    Says_d M X R H n i p ↔ Says_d M X J H n i p := by
  constructor
  · rintro ⟨q,hq,pq,a⟩
    exact ⟨q,hq,(le _ hp _ (sub _ hq)).mp pq,a⟩
  rintro ⟨q,hq,pq,a⟩
  exact ⟨q,hq,(le _ hp _ (sub _ hq)).mpr pq,a⟩

theoremₛ total_order (sub : M.MemberSubset e B) (tot : Total_d M w e R C) :
    Total_d M w e J C := by
  constructor
  · intro n hn p hp
    obtain_dep ⟨q,hq,qp,out⟩ := tot.1 n hn p hp
    exact ⟨q,hq,(le _ (sub _ hq) _ (sub _ hp)).mp qp,out⟩
  intro p hp n hn i hi j hj a b
  exact tot.2 p hp n hn i hi j hj ((says_order le sub (sub p hp)).mpr a)
    ((says_order le sub (sub p hp)).mpr b)

theoremₛ fast_order (sub : M.MemberSubset e B) (lower : M.MemberSubset X B)
    (speed : Fast_d M w B e X R C) : Fast_d M w B e X J C := by
  intro H l hl p hp
  obtain_dep ⟨q,hq,qp,yes⟩ := speed H l hl p hp
  refine ⟨q,hq,(le _ hq _ hp).mp qp,?_⟩
  rcases yes with ⟨n,hn,no⟩ | ⟨n,hn,nl,j,hj,i,hi,ij,one,two⟩
  · exact .inl ⟨n,hn,fun r hr rq i hi ans => no r hr ((le _ hr _ hq).mpr rq) i hi
      ((says_order le lower hr).mpr ans)⟩
  exact .inr ⟨n,hn,nl,j,hj,i,hi,ij,(says_order le sub hq).mp one,(says_order le lower hq).mp two⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
