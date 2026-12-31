import Formalizations.UniversalNull.MergeMarks
import Formalizations.UniversalNull.MergeTemplate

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

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate TagStep_d / tagStep_m (c u P Λ i j) in M using I₀ :=
  ⟪∃ d X θ r E v h W e Y η s g B L, placed_sat_l(c,u,Λ,i,d,X,θ,r,E,v,h,W) ∧
    placed_sat_l(c,u,Λ,j,e,Y,η,s,E,v,g,W) ∧ diagramBody_sat_l(P,W,E,v,B,L) ∧
    addsTags_sat_l(B,E,X,h,r,Y,g,s)⟫

variable (family : Diagrams_d pairs w a k u P Γ D)
    (layer : H_d pairs k Γ) (ia : M.IsInfiniteCardinal pairs w a)
    (empty : ∀ x, ¬ M.mem x u)
    (left : Placed_d pairs c u Λ j d X θ r₀ E v h W)
    (right : Placed_d pairs c u Λ i d Y θ r₁ E v h W)
    (qd : M.mem q δ) (dc : M.mem δ c)
    (low : M.MemberSubset X δ)
    (cut : ∀ z, (M.mem z q ∧ M.mem z X) ↔ (M.mem z δ ∧ M.mem z Y))

include hw oc sk col family layer ia empty left right qd dc low cut in
theoremₛ union_index (wk : M.mem w k) (body : DiagramBody_d M P W E v B L)
    (root : RootMarks_d M B r₀ q) :
    ∃ b d₀ U η r g, Placed_d pairs c u Λ b d₀ U η r E v g W ∧ M.IsUnionOfTwo U X Y ∧
      MergedTags_d M E h r₀ r₁ r g ∧ TagStep_d pairs c u P Λ i b ∧ TagStep_d pairs c u P Λ j b := by
  obtain_dep ⟨_,_,db⟩ := left.1
  obtain_dep ⟨dh,ok,B',L',body',fits⟩ :=
    decorated_template Z family (col.1.input_mem_of_pairMember db) left.2.2.2.1
  obtain ⟨rfl,rfl⟩ := body_unique body body'
  have od := oc.mem dc
  have oq := od.mem qd
  have reg := ZFC.cardinal_succ_regular_l pairs Z hw ia sk
  have rk := left.2.2.2.2
  have rk' := right.2.2.2.2
  obtain_dep ⟨U,η,r,g,d₀,join,uc,rank,both,d₀h,tp,good,_⟩ :=
    merge_template Z hw oc sk od oq cut rk rk' low reg wk layer left.2.2.2.1 dh ok ia left.2.1 right.2.1
  obtain ⟨valid,first,second⟩ := merge_fits Z od oq cut rk rk' join rank qd root fits both
    empty left.2.2.1
  have dd := (family d₀).mpr ⟨d₀h,η,E,v,g,W,B,L,tp,good,body,valid⟩
  obtain_dep ⟨l,_,dl⟩ := col.1.2.2 _ dd
  obtain_dep ⟨b,bl⟩ := (pairs).total l U
  have placed : Placed_d pairs c u Λ b d₀ U η r E v g W :=
    ⟨⟨l,bl,dl⟩,uc,(join _).mpr (.inl left.2.2.1),tp,rank⟩
  exact ⟨b,d₀,U,η,r,g,placed,join,both,
    ⟨d,Y,θ,r₁,E,v,h,W,d₀,U,η,r,g,B,L,right,placed,body,second⟩,
    ⟨d,X,θ,r₀,E,v,h,W,d₀,U,η,r,g,B,L,left,placed,body,first⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
