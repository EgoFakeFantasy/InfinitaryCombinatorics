import Formalizations.UniversalNull.RandomTransfer

/-! The common random square in the extension by the common base.
Both embeddings are fixed before any particular strictly positive state
on the first factor is considered. The forced quotient law quantifies
over the entire graph of that state. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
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
open Mesh Birth
open Samples.Disintegration
open YesMetaZFC.SetTheory.Internal
open Forest Insertion Samples.Pricing

section
variable (L₀ : M.Models ZF)
local_alias "Q₀" => kpair_interpretation_l M (And.left L₀) (KP.exists_pair (ZF.modelsKP L₀))
set_predicate RandomSquare_d / randomSquare_m () bound in M using Q₀,L₀,L₀.1 :=
  ⟪∀ w P N O I J z B R b K H A T t W C S D V f F E,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    RandomInput.full_sat_l(w,P,N,O) → regular_sat_l(N,O,I,J,z) → BooleanZF.cba_sat_l(I,J,z) →
    cond_order_sat_l(B,R,B) → (∀ p ∈ B, entry_sat_l(p,b,R)) →
    regular_sat_l(B,R,K,H,z) → BooleanZF.cba_sat_l(K,H,z) →
    factorNames_sat_l(B,R,A,T,t) → two_step_sat_l(B,R,B,b,A,T,W,C,S) →
    cond_order_sat_l(C,S,C) → regular_sat_l(C,S,D,V,z) → BooleanZF.cba_sat_l(D,V,z) →
    projection_sat_l(C,S,B,R,f) → (∀ x p, entry_sat_l(x,p,f) ↔ x ∈ C ∧ ∃ s, kpair_sat_l(x,p,s)) →
    embedding_sat_l(C,f,K,H,z,D,V,F,E) →
    ∃ L k l G h g, closedBook_sat_l(w,P,L) ∧ check_sat_l(b,w,k) ∧ check_sat_l(b,L,l) ∧
      coreTable_sat_l(w,P,N,I,B,R,b,k,t,l,C,G) ∧ Formula.satisfies_isFunctionFromTo_iff(h,I,D) ∧
      (∀ a Y, entry_sat_l(a,Y,h) ↔ a ∈ I ∧ eventClosure_sat_l(C,S,G,a,Y)) ∧
      cellPrice_sat_l(w,P,N,I,J,z,g) ∧
      ∀ σ, probability_sat_l(w,K,H,z,σ) → randomTransfer_sat_l(w,N,O,P,I,J,z,D,V,F,h,g,σ)⟫
end

theoremₛ random_square (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    RandomSquare_d zf := by
  intro w P N O I J z B R b K H A T t W C S D V f F E hw py rand old ground ord top base src
    names step big reg alg pr coord emb
  obtain ⟨L,book⟩ := closed_book Z w P
  obtain_dep ⟨k,ck,_⟩ := zf_check_l M zf step.base w
  obtain_dep ⟨l,cl,_⟩ := zf_check_l M zf step.base L
  obtain ⟨G,tab⟩ := core_table Z w P N I B R b k t l C
  obtain ⟨h,ff,map⟩ := occurrence_map Z big reg I G
  obtain ⟨g,data⟩ := exhaustive_probability Z w P N O I J z hw rand old ground
  refine ⟨L,k,l,G,h,g,book,ck,cl,tab,ff,map,data,?_⟩
  intro σ ps
  exact random_transfer Z ord step big reg alg pr coord base emb hw py names book rand old
    ck cl tab ff map ground data enum onto top src ps

def randomSquare : Sentence := ⟨randomSquare_m,randomSquare_m_freeClosed⟩

theoremₛ derives_randomSquare : Derives ZFC randomSquare := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (randomSquare_sat_l (ZFC.models_zf_l z) η).mpr (random_square z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
