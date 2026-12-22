import Formalizations.UniversalNull.OriginCode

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

variable (family : Diagrams_d pairs w a k u Ω Γ D)

include col family in
theoremₛ origin_index (empty : ∀ x, ¬ M.mem x u)
    (code : OriginCode_d pairs w a k c u Γ W q d E v) (add : ent W q Ω) :
    ∃ i, Placed_d pairs c u Λ i d E E v E v v W ∧
      ∀ j, Layout_d pairs c u Λ j → ∃ F, LiftsTop_d pairs c u Λ i j F := by
  obtain_dep ⟨_,_,dh,qe,⟨p,wp,pu⟩,single,diag,sub,rk,tp,ok,fits,A,T,z,f,reg,alg,old,uf⟩ := code
  have body : DiagramBody_d M Ω W E v u u := ⟨p,q,u,wp,pu,qe,add⟩
  obtain_dep ⟨i,pl⟩ := diagram_index Z col family tp dh ok fits body sub ((single _).mpr rfl) rk
  refine ⟨i,pl,?_⟩
  rintro j ⟨e,X,θ,r,B,S,h,W₀,dst⟩
  obtain_dep ⟨_,_,eb⟩ := dst.1
  obtain_dep ⟨_,good,I,Q,_,marks⟩ :=
    decorated_template Z family (col.1.input_mem_of_pairMember eb) dst.2.2.2.1
  obtain_dep ⟨_,_,_,_,_,K,L,o,g,_,base,num,_⟩ := good
  obtain_dep ⟨F,hom,inj,keep⟩ := origin_morphism Z single diag empty reg alg old uf dst marks base num
  exact ⟨F,A,T,z,f,v,v,K,L,o,g,r,h,⟨alg,d,E,E,E,v,W,pl,old⟩,
    ⟨base,e,X,θ,B,S,W₀,dst,num⟩,hom,inj,keep⟩

include Z in
theoremₛ adjoin_origin (P W q : M.Domain) :
    ∃ Ω, ∀ x y, ent x y Ω ↔ ent x y P ∨ x = W ∧ y = q := by
  obtain_dep ⟨b,bw⟩ := (pairs).total W q
  obtainₛ J,one := ⟪{b}⟫
  obtainₛ Ω,un := ⟪P ∪ J⟫
  refine ⟨Ω,?_⟩
  intro x y
  constructor
  · rintro ⟨t,xy,ht⟩
    rcases (un _).mp ht with hp | hj
    · exact .inl ⟨t,xy,hp⟩
    obtain rfl := (one _).mp hj
    exact .inr (kpair_injective_l M xy bw)
  rintro (⟨t,xy,ht⟩ | ⟨rfl,rfl⟩)
  · exact ⟨t,xy,(un _).mpr (.inl ht)⟩
  exact ⟨b,bw,(un _).mpr (.inr ((one _).mpr rfl))⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
