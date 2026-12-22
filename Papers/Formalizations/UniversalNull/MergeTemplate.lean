import Formalizations.UniversalNull.MergeNames
import Formalizations.UniversalNull.PrintTop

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
variable {θ θ₀ θ₁ Δ Λ Γ Ψ Φ Ω Θ : M.Domain}
variable (oc : M.IsOrdinal c) (sk : M.IsCardinalSuccessor pairs k a)
variable {F₀ F₁ N₀ N₁ R₀ R₁ D₀ D₁ H₀ H₁ h₀ h₁ v₀ v₁ : M.Domain}
variable (col : M.IsSetInjectionFromTo pairs Λ D k)
variable (idx : ∀ i, M.mem i I ↔ Layout_d pairs c u Λ i)
open Forest RandomInput Insertion Samples

variable (od : M.IsOrdinal δ) (oq : M.IsOrdinal q)
    (cut : ∀ z, (M.mem z q ∧ M.mem z X) ↔ (M.mem z δ ∧ M.mem z Y))
    (left : Or_subset_rank_d pairs X θ r₀) (right : Or_subset_rank_d pairs Y θ r₁)
    (low : M.MemberSubset X δ) (un : M.IsUnionOfTwo U X Y) (rank : Or_subset_rank_d pairs U η r)
variable (reg : M.IsRegularCardinal pairs k) (wk : M.mem w k) (layer : H_d pairs k Γ)
    (tp : Template_d M d θ E v h W) (dh : M.mem d Γ)
    (good : Printable_d pairs w a k θ E v h)

theoremₛ pair_components (tr : M.TransitiveSet Γ) (hp : M.mem p Γ) (pab : KPair_d M p a b) :
    M.mem a Γ ∧ M.mem b Γ := by
  obtain_dep ⟨_,q,_,hq,pq⟩ := pab
  have hq' := tr _ hp q ((pq q).mpr (.inr rfl))
  exact ⟨tr _ hq' _ ((hq a).mpr (.inl rfl)),tr _ hq' _ ((hq b).mpr (.inr rfl))⟩

include layer tp dh in
theoremₛ template_components : M.mem E Γ ∧ M.mem v Γ ∧ M.mem W Γ := by
  have tr := ZF.h_transitive_l pairs zf layer
  obtain_dep ⟨p,q,l,dp,pq,ql,lw⟩ := tp
  have ph := (pair_components tr dh dp).2
  obtain ⟨eh,qh⟩ := pair_components tr ph pq
  obtain ⟨vh,lh⟩ := pair_components tr qh ql
  exact ⟨eh,vh,(pair_components tr lh lw).2⟩

include hw wk reg layer tp dh good od oq left right low cut sk oc in
theoremₛ merge_template (ia : M.IsInfiniteCardinal pairs w a)
    (xc : M.MemberSubset X c) (yc : M.MemberSubset Y c) :
    ∃ U η r g b, M.IsUnionOfTwo U X Y ∧ M.MemberSubset U c ∧ Or_subset_rank_d pairs U η r ∧
      MergedTags_d M E h r₀ r₁ r g ∧ M.mem b Γ ∧ Template_d M b η E v g W ∧
      Printable_d pairs w a k η E v g ∧ M.IsSetRelation pairs g := by
  obtainₛ U,join := ⟪X ∪ Y⟫
  have uc : M.MemberSubset U c := fun x hx => ((join _).mp hx).elim (xc x) (yc x)
  have size := ZF.infinite_union_two_l pairs zf hw ia (rank_size Z sk good.1 left)
    (rank_size Z sk good.1 right) join
  obtain_dep ⟨η,r,hη,rk⟩ := support_rank Z oc sk uc size
  obtain_dep ⟨g,gr,merged⟩ := merge_tags Z rk E h r₀ r₁
  obtain_dep ⟨b,shape⟩ := template_exists Z η E v g W
  obtain ⟨eh,vh,wh⟩ := template_components Z layer tp dh
  have oh := ZF.h_ordinal_l pairs zf reg.isLimitOrdinal layer hη
  have gh : M.mem g Γ := by
    apply ZFC.h_relation_l Z hw reg wk layer eh oh
    intro p hp
    obtain_dep ⟨x,j,px⟩ := gr _ hp
    obtain_dep ⟨hx,_,_,_,aj,_⟩ := (merged _ _).mp ⟨p,px,hp⟩
    exact ⟨x,hx,j,rk.2.1.1.1.output_mem_of_pairMember aj,px⟩
  exact ⟨U,η,r,g,b,join,uc,rk,merged,template_small Z hw reg wk layer shape oh eh vh gh wh,shape,
    merged_printable Z od oq cut left right low join rk good merged hη,gr⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
