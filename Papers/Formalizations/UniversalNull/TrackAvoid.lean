import Formalizations.UniversalNull.SplitSources

/-! Simultaneous avoidance of separated copies. Both section sources and every factorization are constructed here. -/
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
open RandomInput BooleanZF
variable {Φ Ψ Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
    (split : BitSplit_d pairs w h l)
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ G₀ F₀ k₀ D₀ V₀ Φ₀ Ψ₀ I₀ J₀ Δ₄ : M.Domain}
    (bs₀ : BooleanStage_d pairs B₀ R₀)
    (old : RandomStage_d pairs w P B₀ R₀ b₀ K₃ H₀ z A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ D₀ V₀ F₀ G₀ k₀ Ψ₀ Φ₀)
    (pos : PositivePart_d M D₀ V₀ z I₀ J₀)
    (path : InputPath_d pairs D₀ V₀ z Φ₀ Ψ₀ D V z Φ Ψ Δ g)
    (leg : ProjectSection_d pairs I J I₀ J₀ q Δ₄)
    (res : ∀ i j, ent i j Δ₄ → ent i j g)

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate SeparatedCopies_d / separatedCopies_m (w P D V z Φ Ψ p N) in M using Λ :=
  ⟪∀ i ∈ N, ∃ h l G, bitSplit_sat_l(w,h,l) ∧ trackMap_sat_l(w,P,h,D,V,z,Φ,Ψ,G) ∧
    entry_sat_l(p,i,G) ∧
    ∀ j ∈ N, ¬ Formula.satisfies_extensionalEq_iff_eq(j,i) →
      ∃ k a m T, bitSplit_sat_l(w,k,a) ∧ composite_sat_l(k,l,m) ∧
        trackMap_sat_l(w,P,m,D,V,z,Φ,Ψ,T) ∧ entry_sat_l(p,j,T)⟫

include hw py onto bs stage part bs₀ old pos path leg res in
theoremₛ one_track_avoid (hp : M.mem p I) (no : ¬ HasRectangle_d M I J Δ₄ Φ p)
    (ux : ent u x g) (sv : ent s v Φ) (meet : Meet_d pairs D V x v d) (nz : d ≠ z)
    (sub : M.MemberSubset N D) (small : fin N) (family : SeparatedCopies_d pairs w P D V z Φ Ψ p N) :
    FiniteResidual_d pairs D V z x v N := by
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_,_,_,ff,_⟩ := st
  obtain_dep ⟨K₂,H₂,A₂,T₂,t₂,W₂,C₂,S₂,c₂,f₂,D₂,V₂,F₂,E₂,k₂,Ψ₂,Φ₂,stage₂⟩ :=
    random_after_stage Z hw py enum onto stage part
  have two := stage₂
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ff₂,_⟩ := two
  obtain_dep ⟨H',vert,side⟩ := vertical_source Z hw py enum onto bs stage part stage₂
  apply coordinate_avoid Z enum onto w P D V z x v N d hw py ba
    (path.1.function.output_mem_of_pairMember ux) (ff.output_mem_of_pairMember sv) sub small meet nz
  intro i hi
  obtain_dep ⟨h,l,G,split,track,pi,rest⟩ := family i hi
  obtain_dep ⟨r,hom,bij,act⟩ :=
    random_fubini Z enum onto w P B R b K H z A T t W C S c f D V F E k Ψ Φ I J C K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂ h l hw py bs stage part stage₂ split
  obtain_dep ⟨Y,_,xy⟩ := hom.function.2.2 _ (path.1.function.output_mem_of_pairMember ux)
  have src := packed_source Z hw py enum onto bs stage part stage₂ split bs₀ old pos path leg res hom bij act ux xy
  obtain_dep ⟨t,_,pt⟩ := ff₂.2.2 _ hp
  have it := track_in_split Z hw py enum onto bs stage part stage₂ split hom bij act track _ _ _ pi pt
  obtain_dep ⟨b',vb',vb''⟩ := vertical_column Z stage vert act sv
  refine ⟨I,J,C,K₂,H₂,z,A₂,T₂,t₂,W₂,C₂,S₂,c₂,f₂,D₂,V₂,F₂,E₂,k₂,Ψ₂,Φ₂,Δ₄,Φ,r,Y,p,t,D,V,z,H',
    ⟨D,V,z,ba,part⟩,stage₂,hom,bij.1.2,xy,src,it,pt,no,ba,vert.1,side,⟨b',v,vb',vb''⟩,?_⟩
  intro j hj ne
  obtain_dep ⟨k,a,m,T,inner,comp,other,pj⟩ := rest j hj ne
  exact vertical_track Z hw py enum onto bs stage stage₂ split vert hom act other inner comp pj

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
