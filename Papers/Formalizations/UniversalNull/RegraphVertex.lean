import Formalizations.UniversalNull.RegraphAlgebra
import Formalizations.UniversalNull.CohenVertex
import Formalizations.UniversalNull.ColumnPrices

/-! Replacing a representative by the graph with the same ordered pairs preserves all the null cut tests and arbitrary incoming prices. -/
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
open BooleanZF Compression Insertion Support
variable {A' B' T' H' V' D' Q' C' U' S' b' c' R' X' Y' z' f' g' h' I' : M.Domain}
open Forest Samples
variable (law : ∀ x y, ent x y T ↔ ent x y R)
open RandomInput Samples.Pricing

include law in
theoremₛ regraph_vertex (vertex : CohenVertex_d pairs w P K L o A T z X G F E W) :
    CohenVertex_d pairs w P K L o A R z X G F E W := by
  obtain ⟨alg,hom,inj,img,old,size,⟨aut,group⟩,⟨behaves,fixed⟩,pos,part,total,pay⟩ := vertex
  refine ⟨regraph_algebra Z law alg,regraph_embedding Z law hom,inj,img,regraph_old Z law old,
    size,⟨?_,group⟩,⟨?_,fixed⟩,pos,part,?_,?_⟩
  · intro g hg
    have a := aut g hg
    exact ⟨a.graph,a.domain,a.total,a.onto,a.functional,a.injective,
      fun x y s t xs yt => (law _ _).symm.trans ((a.order x y s t xs yt).trans (law _ _)),a.zero⟩
  · intro g hg
    exact ⟨(behaves g hg).1,fun _ _ _ _ xs yt =>
      (law _ _).symm.trans (((behaves g hg).2 _ _ _ _ xs yt).trans (law _ _))⟩
  · simpa only [Total_d,Fast_d,Failure_d,Overtakes_d,Says_d,law] using total
  simpa only [Paid_d,Earns_d,Ticket_d,Offer_d,Present_d,Fast_d,Failure_d,Overtakes_d,
    Says_d,law] using pay

include law in
theoremₛ regraph_extension (all : ExtendsPrices_d pairs w K L o A T z F) :
    ExtendsPrices_d pairs w K L o A R z F := by
  intro σ ps
  obtain_dep ⟨τ,pt,agree⟩ := all _ ps
  exact ⟨τ,regraph_price Z law pt,agree⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
