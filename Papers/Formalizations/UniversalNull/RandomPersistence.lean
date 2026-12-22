import Formalizations.UniversalNull.ForceReopening

/-! One ground table for every later extension. The weak base charge is universally quantified inside the forcing assertion, after the new full random algebra has been computed. -/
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
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh Birth RandomInput
open Samples.Disintegration
open YesMetaZFC.SetTheory.Internal
open Forest Insertion Samples.Pricing
open Samples.Average

section
variable (L₀ : M.Models ZF)
local_alias "Q₀" => kpair_interpretation_l M (And.left L₀) (KP.exists_pair (ZF.modelsKP L₀))
set_predicate PersistentInput_d / persistentInput_m (w P N O I J z B R b K H A T t W C S D V F)
    in M using Q₀,L₀,L₀.1 :=
  ⟪∃ L k l G h g, closedBook_sat_l(w,P,L) ∧ check_sat_l(b,w,k) ∧ check_sat_l(b,L,l) ∧
      coreTable_sat_l(w,P,N,I,B,R,b,k,t,l,C,G) ∧ Formula.satisfies_isFunctionFromTo_iff(h,I,D) ∧
      (∀ a Y, entry_sat_l(a,Y,h) ↔ a ∈ I ∧ eventClosure_sat_l(C,S,G,a,Y)) ∧
      cellPrice_sat_l(w,P,N,I,J,z,g) ∧
      BooleanZF.cbh_sat_l(I,J,z,D,V,z,h) ∧
      (∀ a c x, entry_sat_l(a,x,h) → entry_sat_l(c,x,h) → Formula.satisfies_extensionalEq_iff_eq(a,c)) ∧
      positiveRect_sat_l(D,V,z,F,h) ∧
      ∃ Q X, rectRows_sat_l(K,D,V,F,h,g,Q) ∧ actualTable_sat_l(w,B,R,b,W,t,A,T,D,F,z,V,K,Q,X) ∧
      (∀ σ, charge_sat_l(w,K,H,z,σ) → ∃ u v, conditionedInput_sat_l(w,K,H,z,σ,X,N,O,P,I,J,D,V,F,h,g,u,v)) ∧
      ∃ Δ, maskBook_sat_l(w,P,N,I,Δ) ∧ ∀ E₀ V₀ d, cond_order_sat_l(E₀,V₀,E₀) → d ∈ E₀ →
        (∀ p ∈ E₀, entry_sat_l(p,d,V₀)) → persists_sat_l(w,K,H,z,D,V,F,I,J,h,g,L,Δ,X,E₀,V₀,d)⟫

set_predicate RandomPersistence_d / randomPersistence_m () bound in M using Q₀,L₀,L₀.1 :=
  ⟪∀ w P N O I J z B R b K H A T t W C S D V f F E,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    RandomInput.full_sat_l(w,P,N,O) → regular_sat_l(N,O,I,J,z) → BooleanZF.cba_sat_l(I,J,z) →
    cond_order_sat_l(B,R,B) → (∀ p ∈ B, entry_sat_l(p,b,R)) →
    regular_sat_l(B,R,K,H,z) → BooleanZF.cba_sat_l(K,H,z) →
    factorNames_sat_l(B,R,A,T,t) → two_step_sat_l(B,R,B,b,A,T,W,C,S) →
    cond_order_sat_l(C,S,C) → regular_sat_l(C,S,D,V,z) → BooleanZF.cba_sat_l(D,V,z) →
    projection_sat_l(C,S,B,R,f) → (∀ x p, entry_sat_l(x,p,f) ↔ x ∈ C ∧ ∃ s, kpair_sat_l(x,p,s)) →
    embedding_sat_l(C,f,K,H,z,D,V,F,E) →
    persistentInput_sat_l(w,P,N,O,I,J,z,B,R,b,K,H,A,T,t,W,C,S,D,V,F)⟫
end

theoremₛ random_persistence (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    RandomPersistence_d zf := by
  intro w P N O I J z B R b K H A T t W C S D V f F E hw py rand old ground ord top base ba
    names step big reg alg pr coord emb
  obtain_dep ⟨Λ,k₀,l₀,G₀,h₀,g,book,ck₀,cl₀,tab,ff₀,map₀,data,hom,mono,rect,Q,X,rows,table,cond⟩ :=
    random_conditioning Z enum onto w P N O I J z B R b K H A T t W C S D V f F E hw py rand old ground
      ord top base ba names step big reg alg pr coord emb
  obtain_dep ⟨Δ,code⟩ := mask_book Z w P N I
  refine ⟨Λ,k₀,l₀,G₀,h₀,g,book,ck₀,cl₀,tab,ff₀,map₀,data,hom,mono,rect,Q,X,rows,table,cond,Δ,code,?_⟩
  intro E₀ V₀ d od hd up
  exact force_reopening Z hw py ord step big reg alg top names pr coord base emb book rand old ck₀ cl₀ tab ff₀ map₀
    ba table ground data enum onto code od hd up

def randomPersistence : Sentence := ⟨randomPersistence_m,randomPersistence_m_freeClosed⟩

theoremₛ derives_randomPersistence : Derives ZFC randomPersistence := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (randomPersistence_sat_l (ZFC.models_zf_l z) η).mpr (random_persistence z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
