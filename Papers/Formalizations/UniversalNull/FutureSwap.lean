import Formalizations.UniversalNull.SwapLaw
import Formalizations.UniversalNull.SectionFubini

/-! The actual coordinate permutation and its interchange law persist for all new finitely additive probabilities in every pointed forcing extension. -/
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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
open Forest Insertion Samples.Disintegration RandomInput
variable {Φ Ψ Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
variable {Q₂ u₂ Z₁ L₁ O₁ Ω φ κ : M.Domain}
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X)
    (table₂ : ActualTable_d zf w I J b₂ W₂ t₂ A₂ T₂ D₂ F₂ z V₂ K₂ Q₂ X₂)
    (cols : PriceColumns_d pairs D V z I J K₂ H₂ z D₂ V₂ F₂ Φ₂ δ j)
    (ord : Cond_order_d M N O N) (hb : M.mem a N) (top : ∀ p, M.mem p N → ent p a O)
    (nt : NamedCharge_d M w N O a K H z τ)
    (nu : NamedCharge_d M w N O a D V z u)
    (nv : NamedCharge_d M w N O a K₂ H₂ z v)
    (nt₂ : NamedCharge_d M w N O a D₂ V₂ z u₂)
    (sect : SectionView Z ord w a K H z X τ u)
    (pull : NamedCompositeView Z (D := N) (V := O) a u δ v)
    (sect₂ : SectionView Z ord w a K₂ H₂ z X₂ v u₂)
    (sw : Cbh_d pairs D₂ V₂ z D₂ V₂ z s)

section
variable (L₀ : M.Models ZF)
local_alias "Q₀" => kpair_interpretation_l M (And.left L₀) (KP.exists_pair (ZF.modelsKP L₀))
set_predicate FutureSwap_d / futureSwap_m () bound in M using Q₀,L₀,L₀.1 :=
  ⟪∀ w P B R b K H z A T t W C S c f D V F E k Ψ Φ I J b₂ K₂ H₂ A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂ Q X Q₂ X₂ δ j,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) → booleanStage_sat_l(B,R) →
    randomStage_sat_l(w,P,B,R,b,K,H,z,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ) →
    positivePart_sat_l(D,V,z,I,J) →
    randomStage_sat_l(w,P,I,J,b₂,K₂,H₂,z,A₂,T₂,t₂,W₂,C₂,S₂,c₂,f₂,D₂,V₂,F₂,E₂,k₂,Ψ₂,Φ₂) →
    actualTable_sat_l(w,B,R,b,W,t,A,T,D,F,z,V,K,Q,X) →
    actualTable_sat_l(w,I,J,b₂,W₂,t₂,A₂,T₂,D₂,F₂,z,V₂,K₂,Q₂,X₂) →
    priceColumns_sat_l(D,V,z,I,J,K₂,H₂,z,D₂,V₂,F₂,Φ₂,δ,j) →
    ∃ g s, inputPath_sat_l(D,V,z,Φ,Ψ,D₂,V₂,z,Φ₂,Ψ₂,Φ,g) ∧
      BooleanZF.cbh_sat_l(D₂,V₂,z,D₂,V₂,z,s) ∧ Formula.satisfies_isBijectionFromTo_iff(s,D₂,D₂) ∧
      (∀ x v i, entry_sat_l(x,v,g) → entry_sat_l(x,i,j) → entry_sat_l(v,i,s) ∧ entry_sat_l(i,v,s)) ∧
      swapPersists_sat_l(w,K,H,z,D,V,K₂,H₂,D₂,V₂,X,X₂,δ,s)⟫
end

include onto in
theoremₛ future_swap : FutureSwap_d zf := by
  intro w P B R b K H z A T t W C S c f D V F E k Ψ Φ I J b₂ K₂ H₂ A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂
    F₂ E₂ k₂ Ψ₂ Φ₂ Q X Q₂ X₂ δ j hw py bs stage part stage₂ table table₂ cols
  obtain_dep ⟨g,s,path,sw,bij,flip,available,swap⟩ :=
    section_fubini Z enum onto w P B R b K H z A T t W C S c f D V F E k Ψ Φ I J b₂ K₂ H₂ A₂ T₂ t₂
      W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂ Q X Q₂ X₂ δ j hw py bs stage part stage₂ table table₂ cols
  refine ⟨g,s,path,sw,bij,flip,swap_persists Z hw py enum onto stage stage₂ table table₂ cols sw ?_⟩
  intro γ cost
  obtain_dep ⟨σ,τ,φ,p,q,r,d,a,h⟩ := available _ cost
  exact ⟨σ,τ,φ,p,q,r,d,a,h,swap γ σ τ φ p q r d a h⟩

def futureSwap : Sentence := ⟨futureSwap_m,futureSwap_m_freeClosed⟩

theoremₛ derives_futureSwap : Derives ZFC futureSwap := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (futureSwap_sat_l (ZFC.models_zf_l z) η).mpr (future_swap z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
