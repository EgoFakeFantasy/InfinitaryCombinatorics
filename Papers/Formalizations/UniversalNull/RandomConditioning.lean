import Formalizations.UniversalNull.SectionIntegral
import Formalizations.UniversalNull.AbsoluteRandom
import Formalizations.UniversalNull.RandomSquare

/-! Identity random input over the current completion. A single joint charge computes the integral of the actual sections and the integral of the new state. Applying both equalities to meets gives the identity for arbitrary random masks. -/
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

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate ConditionedInput_d / conditionedInput_m (w K H z σ X N O P I J D V F h g u v) in M using I₀ :=
  ⟪charge_sat_l(w,D,V,z,u) ∧ marginal_sat_l(F,σ,u) ∧ marginal_sat_l(h,g,u) ∧
    RandomInput.rectangleLaw_sat_l(w,D,V,F,h,g,u) ∧ sectionIntegral_sat_l(w,K,H,z,σ,X,u) ∧
    namedCharge_sat_l(w,N,O,P,D,V,z,v) ∧ integratesTo_sat_l(w,N,O,P,I,J,z,D,V,z,g,v,u) ∧
    (∀ x ∈ D, ∀ a y d, entry_sat_l(a,y,h) → BooleanZF.meet_sat_d(D,V,x,y,d) →
      ((∃ r, entry_sat_l(d,r,u) ∧ nonzeroValue_sat_l(r)) ↔ ∃ p ∈ a, chargeAt_sat_l(N,O,P,v,x,p))) ∧
    ∃ c, check_sat_l(P,σ,c) ∧ namedAgreement_sat_l(N,O,P,c,F,v)⟫

section
variable (L₀ : M.Models ZF)
local_alias "Q₀" => kpair_interpretation_l M (And.left L₀) (KP.exists_pair (ZF.modelsKP L₀))
set_predicate RandomConditioning_d / randomConditioning_m () bound in M using Q₀,L₀,L₀.1 :=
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
      BooleanZF.cbh_sat_l(I,J,z,D,V,z,h) ∧
      (∀ a c x, entry_sat_l(a,x,h) → entry_sat_l(c,x,h) → Formula.satisfies_extensionalEq_iff_eq(a,c)) ∧
      positiveRect_sat_l(D,V,z,F,h) ∧
      ∃ Q X, rectRows_sat_l(K,D,V,F,h,g,Q) ∧ actualTable_sat_l(w,B,R,b,W,t,A,T,D,F,z,V,K,Q,X) ∧
      ∀ σ, charge_sat_l(w,K,H,z,σ) → ∃ u v, conditionedInput_sat_l(w,K,H,z,σ,X,N,O,P,I,J,D,V,F,h,g,u,v)⟫
end

theoremₛ random_conditioning (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    RandomConditioning_d zf := by
  intro w P N O I J z B R b K H A T t W C S D V f F E hw py rand old ground ord top base src
    names step big reg alg pr coord emb
  obtain_dep ⟨L,k,l,G,h,g,book,ck,cl,tab,ff,map,data,_⟩ := random_square Z enum onto
    w P N O I J z B R b K H A T t W C S D V f F E hw py rand old ground ord top base src
    names step big reg alg pr coord emb
  obtain_dep ⟨hom,inj,rect⟩ := absolute_random Z ord step big reg alg pr coord base emb hw py names
    book rand old ck cl tab ff map ground data enum onto top
  obtain_dep ⟨Q,X,rows,actual,integrate⟩ := section_integral Z ord step big reg alg pr coord base emb
    hw py names book rand old ck cl tab ff map ground data top enum onto src
  refine ⟨L,k,l,G,h,g,book,ck,cl,tab,ff,map,data,hom,inj,rect,Q,X,rows,actual,?_⟩
  intro σ ps
  obtain_dep ⟨u,pu,first,second,law,integral⟩ := integrate σ ps
  obtain_dep ⟨v,nv,mean,support,agree⟩ := joint_disintegration Z enum onto
    w N O P I J z D V z h g u hw rand.2.2.1 rand.2.1.2.1 rand.2.2.2.2 old ground alg hom inj
    data.1 data.2.1 pu second
  obtain_dep ⟨c,cc,_,_⟩ := zf_check_l M zf rand.2.1.2.1 σ
  exact ⟨u,v,pu,first,second,law,integral,nv,mean,support,c,cc,agree σ c F cc
    (fun _ _ _ yy ys => column_factor Z emb hw data ps pu first second law yy ys)⟩

def randomConditioning : Sentence := ⟨randomConditioning_m,randomConditioning_m_freeClosed⟩

theoremₛ derives_randomConditioning : Derives ZFC randomConditioning := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (randomConditioning_sat_l (ZFC.models_zf_l z) η).mpr (random_conditioning z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
