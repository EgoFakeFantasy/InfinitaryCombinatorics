import Formalizations.UniversalNull.StateLevels
import Formalizations.UniversalNull.StateSummand

/-! Only successive squares are required to extend states. At nonzero limits the upper union is dense. Coherence makes every tail dense too. -/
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
variable {θ θ₀ θ₁ u₂ v₀ v₁ v₂ f₀ f₁ F₀ F₁ D₀ D₁ O₀ O₁ R₀ R₁ S₀ S₁ : M.Domain}

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate PricedVertex_d / pricedVertex_m (U T c X R h) in M using I₀ :=
  ⟪cond_order_sat_l(U,T,U) ∧ c ∈ U ∧ (∀ i ∈ U, entry_sat_l(i,c,T)) ∧
    Insertion.projection_sat_l(X,R,U,T,h) ∧ cond_order_sat_l(X,R,X)⟫

set_predicate ChainFaces_d / chainFaces_m (w θ E A) in M using I₀ :=
  ⟪∀ j ∈ θ, ∀ i ∈ j, ∀ D V b C S f U T c X R h L I, priceLevel_sat_l(E,i,D,V,b,C,S,f) →
    priceLevel_sat_l(E,j,U,T,c,X,R,h) → priceLink_sat_l(A,i,j,L,I) →
    limitFace_sat_l(D,V,b,C,S,f,U,T,X,R,h,L,I) ∧
    (Formula.satisfies_isSuccessor_iff(j,i) → stateSquare_sat_l(w,D,V,b,C,S,f,U,T,c,X,R,h,L,I))⟫

set_predicate StateChain_d / stateChain_m (w θ E A) in M using I₀ :=
  ⟪Formula.satisfies_isOrdinal_iff(θ) ∧ singleRow_sat_l(E) ∧ singleRow_sat_l(A) ∧
    (∀ j ∈ θ, ∃ U T c X R h, priceLevel_sat_l(E,j,U,T,c,X,R,h) ∧ PricedVertex_d(U,T,c,X,R,h)) ∧
    (∀ j ∈ θ, ∀ i ∈ j, ∃ L I, priceLink_sat_l(A,i,j,L,I)) ∧
    ChainFaces_d(w,θ,E,A) ∧
    (∀ k ∈ θ, ∀ j ∈ k, ∀ i ∈ j, ∀ L I F G H K, priceLink_sat_l(A,i,j,L,I) →
      priceLink_sat_l(A,j,k,F,G) → priceLink_sat_l(A,i,k,H,K) →
      composite_sat_l(L,F,H) ∧ composite_sat_l(I,G,K)) ∧
    ∀ k ∈ θ, (∃ i, i ∈ k) → (∀ j ∈ k, ∃ i ∈ k, j ∈ i) →
      ∀ U T c X R h, priceLevel_sat_l(E,k,U,T,c,X,R,h) →
      ∀ y ∈ X, ∃ x ∈ X, ∃ i ∈ k, ∃ L I p, priceLink_sat_l(A,i,k,L,I) ∧
        entry_sat_l(p,x,I) ∧ entry_sat_l(x,y,R)⟫
end

variable (chain : StateChain_d pairs w θ E A)
include chain

theoremₛ level_face (hj : M.mem j θ) (ij : M.mem i j)
    (a : PriceLevel_d M E i D V b C S f) (b' : PriceLevel_d M E j U T c X R h)
    (map : PriceLink_d M A i j L I) : LimitFace_d pairs D V b C S f U T X R h L I :=
  (chain.2.2.2.2.2.1 _ hj _ ij _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b' map).1

theoremₛ level_square (hj : M.mem j θ) (ij : M.mem i j)
    (a : PriceLevel_d M E i D V b C S f) (b' : PriceLevel_d M E j U T c X R h)
    (map : PriceLink_d M A i j L I) (succ : M.SuccessorOf j i) :
    StateSquare_d M w D V b C S f U T c X R h L I :=
  (chain.2.2.2.2.2.1 _ hj _ ij _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b' map).2 succ

theoremₛ level_composite (hk : M.mem k θ) (jk : M.mem j k) (ij : M.mem i j)
    (a : PriceLink_d M A i j L I) (b' : PriceLink_d M A j k F G) (c' : PriceLink_d M A i k H K) :
    Composite_d M L F H ∧ Composite_d M I G K :=
  chain.2.2.2.2.2.2.1 _ hk _ jk _ ij _ _ _ _ _ _ a b' c'

theoremₛ later_image (hk : M.mem k θ) (rk : M.mem r k)
    (lim : ∀ j, M.mem j k → ∃ i, M.mem i k ∧ M.mem j i)
    (level : PriceLevel_d M E k U T c X R h) (hy : M.mem y X) :
    ∃ x, M.mem x X ∧ ∃ i, M.mem i k ∧ (r = i ∨ M.mem r i) ∧
      ∃ L I p, PriceLink_d M A i k L I ∧ ent p x I ∧ ent x y R := by
  obtain_dep ⟨x,hx,i,ik,L,I,p,a,px,xy⟩ :=
    chain.2.2.2.2.2.2.2 _ hk ⟨r,rk⟩ lim _ _ _ _ _ _ level _ hy
  rcases (chain.1.mem hk).compare_eq_l Z.1 rk ik with eq | ri | ir
  · exact ⟨x,hx,i,ik,.inl eq,L,I,p,a,px,xy⟩
  · exact ⟨x,hx,i,ik,.inr ri,L,I,p,a,px,xy⟩
  obtain_dep ⟨F,G,mid⟩ := chain.2.2.2.2.1 _ (chain.1.transitive _ hk _ rk) _ ir
  obtain_dep ⟨H,K,last⟩ := chain.2.2.2.2.1 _ hk _ rk
  obtain_dep ⟨q,_,qx⟩ := ((level_composite Z chain hk rk ir mid last a).2 _ _).mp px
  exact ⟨x,hx,r,rk,.inl rfl,H,K,q,last,qx,xy⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
