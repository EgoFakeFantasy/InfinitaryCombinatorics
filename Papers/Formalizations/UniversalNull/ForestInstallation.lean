import Formalizations.UniversalNull.ForestSampling
import Formalizations.UniversalNull.ForestCarrier

/-! Build the relative forest, its paid completion and the random sample from the given projection. -/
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
open Forest Insertion BooleanZF Support
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth
open Samples.Disintegration RandomInput Prefix Compression

section
variable (Z' : M.Models ZF)
local_alias "Ω₀" => kpair_interpretation_l M (And.left Z') (KP.exists_pair (ZF.modelsKP Z'))

set_predicate ForestInstallation_d / forestInstallation_m () bound in M using Ω₀,Z',Z'.1 :=
  ⟪∀ w P N O₀ I₀ J₀ z g₀ Λ Θ K₀ L₀ z₀ v L d K₄ L₄ z₄ s R b G j,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    cellBasis_sat_l(w,P,N,O₀,I₀,J₀,z,g₀,Λ,Θ) →
    BooleanZF.cba_sat_l(K₀,L₀,z₀) → positiveCarrier_sat_l(K₀,L₀,z₀,v,L,d) →
    BooleanZF.cba_sat_l(K₄,L₄,z₄) → positiveCarrier_sat_l(K₄,L₄,z₄,s,R,b) →
    projectSection_sat_l(s,R,v,L,G,j) → fa_sat_l(w,v,L,d,s,R,G) →
    ∃ A T t U C K x f, forestNames_sat_l(w,s,G,R,b,v,L,d,A,T,t) ∧
      two_step_sat_l(v,L,v,d,A,T,U,C,K) ∧ cond_order_sat_l(C,K,C) ∧ name_pool_sat_l(v,A,t,U) ∧
      kpair_sat_l(x,d,t) ∧ x ∈ C ∧ (∀ y ∈ C, entry_sat_l(y,x,K)) ∧
      Insertion.projection_sat_l(C,K,v,L,f) ∧
      (∀ y p, entry_sat_l(y,p,f) ↔ y ∈ C ∧ ∃ r, kpair_sat_l(y,p,r)) ∧
      ∃ Y O e J W h g i, openPart_sat_l(C,K,Y,O,z,e,J,W) ∧ positiveCarrier_sat_l(Y,O,z,e,J,C) ∧
        columnMap_sat_l(K₀,L₀,z₀,Y,O,z,f,h) ∧ BooleanZF.cbh_sat_l(K₀,L₀,z₀,Y,O,z,h) ∧
        projectSection_sat_l(e,J,v,L,g,i) ∧ (∀ p y, entry_sat_l(p,y,i) ↔ p ∈ v ∧ entry_sat_l(p,y,h)) ∧
        composite_sat_l(W,g,f) ∧ fa_sat_l(w,v,L,d,e,J,g) ∧
        forestSampling_sat_l(w,P,N,I₀,J₀,Λ,z,K₄,L₄,z₄,s,R,j,v,L,d,C,W,Y,O,e,J,i)⟫
end

theoremₛ forest_installation (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    ForestInstallation_d zf := by
  intro w P N O₀ I₀ J₀ z g₀ Λ Θ K₀ L₀ z₀ v L d K₄ L₄ z₄ s R b G j
    hw py basis start base labels pos col fa
  have ord := part_order Z start (fun _ h => h) base.1
  have os := part_order Z labels (fun _ h => h) pos.1
  have hd := base.2.2.1
  have top := base.2.2.2
  have hb := pos.2.2.1
  have high := pos.2.2.2
  have covers : ∀ r, M.mem r v → ∃ q, ent b q G ∧ ent r q L := by
    intro r hr
    obtain_dep ⟨q,_,bq⟩ := col.1.1.2.2 b hb
    obtain_dep ⟨u,hu,ur⟩ := col.1.2.1 r hr
    exact ⟨q,bq,col.1.2.2.1 _ _ _ _ ur bq (high u hu)⟩
  obtain_dep ⟨A,T,t,U,C,K,x,f,na,nt,nh,values,_,step,dst,pool,xt,hx,mx,raw,coord⟩ :=
    relative_step Z hw ord hd os hb high covers enum onto col.1.1 top
  have names := force_forest Z ord hd top enum onto na nt nh values
  obtain_dep ⟨Y,O,e,J,W,h,g,i,op,car,dense,column,hom,leg,inc,comp,pay⟩ :=
    forest_carrier Z hw ord os hb high (positive_meets Z labels pos.1) col.1 fa enum onto
      nt nh values step dst raw coord start base hx basis.2.1.2.1
  exact ⟨A,T,t,U,C,K,x,f,names,step,dst,pool,xt,hx,mx,raw,coord,
    Y,O,e,J,W,h,g,i,op,car,column,hom,leg,inc,comp,pay,
    forest_sampling Z hw py basis ord hd top names step dst coord op car dense leg comp col
      labels pos enum onto⟩

def forestInstallation : Sentence := ⟨forestInstallation_m,forestInstallation_m_freeClosed⟩

theoremₛ derives_forestInstallation : Derives ZFC forestInstallation := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (forestInstallation_sat_l (ZFC.models_zf_l z) η).mpr (forest_installation z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
