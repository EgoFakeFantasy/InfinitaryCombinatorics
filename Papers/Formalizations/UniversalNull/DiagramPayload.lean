import Formalizations.UniversalNull.PushedFit
import Formalizations.UniversalNull.MergeTemplate

/-! The support ranks, serials and mark rows can be packed together with any small diagram record. -/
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
variable (reg : M.IsRegularCardinal pairs k) (wk : M.mem w k) (layer : H_d pairs k Γ)

variable (M : Structure.{u}) in
set_predicate SmallFields_d / smallFields_m (Γ θ E v h I Q) in M :=
  ⟪θ ∈ Γ ∧ E ∈ Γ ∧ v ∈ Γ ∧ h ∈ Γ ∧ I ∈ Γ ∧ Q ∈ Γ⟫

include hw reg wk layer in
theoremₛ small_fields (tp : Template_d M d η E v h W) (dh : M.mem d Γ)
    (num : TaggedTop_d pairs E v A T z g) (fits : FitsMarks_d M u η E v h J O)
    (rows : PushedMarks_d M I Q θ f F g J O) (gr : M.IsSetRelation pairs O) :
    SmallFields_d M Γ η E v h J O := by
  have tr := ZF.h_transitive_l pairs zf layer
  obtain ⟨eh,vh,_⟩ := template_components Z layer tp dh
  obtain_dep ⟨p,q,b,dp,pq,qb,bw⟩ := tp
  obtain ⟨th,ph⟩ := pair_components tr dh dp
  have qh := (pair_components tr ph pq).2
  have hh := (pair_components tr (pair_components tr qh qb).2 bw).1
  have jh := ZF.h_subsets_l pairs zf reg.isLimitOrdinal layer th J fits.1
  refine ⟨th,eh,vh,hh,jh,ZFC.h_relation_l Z hw reg wk layer jh eh ?_⟩
  intro t ht
  obtain_dep ⟨j,p,jp⟩ := gr _ ht
  obtain_dep ⟨hj,_,_,_,_,_,py,_⟩ := (rows.2 _ _).mp ⟨t,jp,ht⟩
  exact ⟨j,hj,p,num.1.1.input_mem_of_pairMember py,jp⟩

include hw reg wk layer in
theoremₛ diagram_payload (fields : SmallFields_d M Γ θ E v h I Q) (th : M.mem t Γ) :
    ∃ W p d, KPair_d M W I p ∧ KPair_d M p Q t ∧
      Template_d M d θ E v h W ∧ M.mem d Γ ∧ M.mem W Γ := by
  obtain ⟨oh,eh,vh,hh,ih,qh⟩ := fields
  obtain_dep ⟨p,pq⟩ := (pairs).total Q t
  obtain_dep ⟨W,wp⟩ := (pairs).total I p
  have wh := ZFC.h_kpair_l Z hw reg wk layer wp ih (ZFC.h_kpair_l Z hw reg wk layer pq qh th)
  obtain_dep ⟨d,tp⟩ := template_exists Z θ E v h W
  exact ⟨W,p,d,wp,pq,tp,template_small Z hw reg wk layer tp oh eh vh hh wh,wh⟩

include col in
theoremₛ diagram_index (family : Diagrams_d pairs w a k u Ω Γ D)
    (tp : Template_d M d θ E v h W) (dh : M.mem d Γ)
    (ok : Printable_d pairs w a k θ E v h) (fits : FitsMarks_d M u θ E v h I Q)
    (body : DiagramBody_d M Ω W E v I Q)
    (sub : M.MemberSubset X c) (ux : M.mem u X) (rk : Or_subset_rank_d pairs X θ r) :
    ∃ i, Placed_d pairs c u Λ i d X θ r E v h W := by
  have dd := (family d).mpr ⟨dh,θ,E,v,h,W,I,Q,tp,ok,body,fits⟩
  obtain_dep ⟨l,_,dl⟩ := col.1.2.2 _ dd
  obtain_dep ⟨i,ix⟩ := (pairs).total l X
  exact ⟨i,⟨l,ix,dl⟩,sub,ux,tp,rk⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
