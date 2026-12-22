import Formalizations.UniversalNull.MappedMeans

/-! Read the smaller table on the restriction of the very same voters. A common vote supplies a pair of conditions related by the projection. -/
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
open Forest Insertion Samples Samples.Pricing Samples.Mesh Samples.Average Samples.Disintegration Birth BooleanZF
variable (oq : Projection_d pairs C R D V q)
    (reg : Forest.Regular_d M C R A E z)
    (emb : Embedding_d pairs C q B S z A E L Y)
    (ag : ProjectedDigits_d M w T U h q)
    (pan : Panel_d pairs A E z J F)
    (proj : Panel_d pairs B S z J G)
    (lift : ∀ j, M.mem j J → ∀ X x, ent X x L →
      (Samples.Vote_d M G X j ↔ Samples.Vote_d M F x j))
    (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)

include oq reg emb ag pan proj lift hw tr ultra in
theoremₛ projected_means (xy : ent x y h)
    (a : Column_d pairs w J G T x f) (b : Column_d pairs w J F U y g)
    (mr : Mean_d pairs w H f r) (ms : Mean_d pairs w H g s) :
    ValueEq_d M r s := by
  have op : OrderedOpens_d M E z := ⟨reg.2.1,fun _ _ e => ((reg.2.2 _ _).mp e).2.2⟩
  refine mapped_means Z hw op emb.1.toBh_d ?_ ag pan proj lift tr ultra xy a b mr ms
  intro X X' xx c hc
  have hb := ((reg.1 _).mp (emb.1.function.output_mem_of_pairMember xx)).1 _ hc
  obtain_dep ⟨r,_,cr⟩ := oq.1.2.2 _ hb.1
  exact ⟨r,(read_pull Z oq ((emb.2.1 _ _).mp xx).2 cr).mp hc,cr⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
