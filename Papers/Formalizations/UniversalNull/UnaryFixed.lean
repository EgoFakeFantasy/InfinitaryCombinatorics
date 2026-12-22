import Formalizations.UniversalNull.JointFixed
import Formalizations.UniversalNull.SingleInput
import Formalizations.UniversalNull.SampleEvaluation

/-! A common witness for both fixed algebras, the sample injection
and its action on names. The random forcing is computed over the forest. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Insertion
variable {C O N u v d α β γ : M.Domain}
local_alias "down" => Below_d M C S C
local_alias "cmp" => Cmp_d M C S C
local_alias "properC" => Insertion.proper Z
open RandomInput Guardrail.Prediction
variable {o ξ η θ r₀ r₁ a₀ a₁ : M.Domain}
local_alias "low" => Below_d M D V D
local_alias "full" => M.IsPowerSetOf
open Support

section
variable (L₀ : M.Models ZF)
local_alias "Q₀" => kpair_interpretation_l M (And.left L₀) (KP.exists_pair (ZF.modelsKP L₀))
set_predicate UnaryFixed_d / unaryFixed_m () bound in M using Q₀,L₀,L₀.1 :=
  ⟪∀ w P T R b, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    cond_order_sat_l(T,R,T) → b ∈ T → (∀ p ∈ T, entry_sat_l(p,b,R)) →
    ∃ X D V d E U z K L, baseForest_sat_l(w,P,X,T,R,b,D,V,d,E,U,z) ∧
      regular_sat_l(T,R,K,L,z) ∧ BooleanZF.cba_sat_l(K,L,z) ∧
    ∃ A J j W C S c p B O G Y k l,
      factorNames_sat_l(D,V,A,J,j) ∧ name_pool_sat_l(D,A,j,W) ∧ two_step_sat_l(D,V,D,d,A,J,W,C,S) ∧
      cond_order_sat_l(C,S,C) ∧ kpair_sat_l(c,d,j) ∧ c ∈ C ∧ (∀ y ∈ C, entry_sat_l(y,c,S)) ∧
      (ccc_sat_l(w,D,V,D) → ccc_sat_l(w,C,S,C)) ∧
      projection_sat_l(C,S,D,V,p) ∧ (∀ x y, entry_sat_l(x,y,p) ↔ x ∈ C ∧ ∃ s, kpair_sat_l(x,y,s)) ∧
      regular_sat_l(C,S,B,O,z) ∧ BooleanZF.cba_sat_l(B,O,z) ∧ embedding_sat_l(C,p,E,U,z,B,O,G,Y) ∧
      evaluates_sat_l(w,P,D,V,d,A,C,B,k,l) ∧ clopenMap_sat_l(w,P,E,z,B,O,G,l) ∧
      ∃ H F Q t f Z, labelTable_sat_l(w,P,T,R,D,V,d,A,k,C,H) ∧
        sampleImage_sat_l(T,R,b,C,S,c,K,L,B,O,z,H,F,Q,t,f,Z) ∧
        evaluatedSamples_sat_l(w,P,T,R,b,D,V,C,S,B,O,z,l,F) ∧
        ∃ F₀ G₀ r Y₀ π G₁ ψ, Prefix.family_sat_l(w,P,X,F₀) ∧
          Prefix.acts_sat_l(w,P,D,V,E,U,F₀,G₀,r) ∧ action_sat_l(E,U,G₀,Y₀) ∧
          Formula.satisfies_cardinalLessOrEqual_iff(F₀,w) ∧ Formula.satisfies_cardinalLessOrEqual_iff(G₀,w) ∧
          (∀ x, x ∈ Y₀ ↔ Formula.satisfies_extensionalEq_iff_eq(x,z) ∨
            Formula.satisfies_extensionalEq_iff_eq(x,D)) ∧
          Prefix.unaryBook_sat_l(w,P,F₀,π) ∧
          Prefix.jointAction_sat_l(w,P,X,π,D,V,d,A,J,C,B,O,F₀,G₁,ψ) ∧
          Formula.satisfies_cardinalLessOrEqual_iff(G₁,w) ∧ action_sat_l(B,O,G₁,Z) ∧
          Prefix.extendsAction_sat_l(F₀,r,G,G₁,ψ) ∧ Prefix.jointEvents_sat_l(P,π,F₀,ψ,l)⟫
end

theoremₛ unary_fixed (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    UnaryFixed_d zf := by
  intro w P T R b hw py src hb top
  obtain_dep ⟨X,D,V,d,E,U,z,K,L,base,small,left,A,J,j,W,C,S,c,p,B,O,G,Y,k,l,
    names,pool,step,big,cp,hc,high,ccc,proj,readp,reg,alg,emb,ev,map,H,F,Q,t,f,Y₁,table,img⟩ :=
    single_input Z enum onto w P T R b hw py src hb top
  refine ⟨X,D,V,d,E,U,z,K,L,base,small,left,A,J,j,W,C,S,c,p,B,O,G,Y,k,l,
    names,pool,step,big,cp,hc,high,ccc,proj,readp,reg,alg,emb,ev,map,H,F,Q,t,f,Y₁,table,img,?_⟩
  obtain_dep ⟨sys,ord,_,great,fixed,_,_,⟨F₀,G₀,r,Y₀,fam,act,a₀,s₀,h₀,_,triv⟩,_⟩ := base
  have values := sample_evaluation Z enum onto w P T R b X D V d A J j W C S c B O z k l H F
    hw py src hb top sys ord names step big hc high reg alg ev table img.1 img.2.1 img.2.2.1
  obtain_dep ⟨π,G₁,ψ,U₁,tapes,group,size,action,ext,events,_⟩ :=
    Prefix.unary_diagonal Z enum onto w P X T R b D V d A J j W C S c B O z k H K L F Q t f Y₁ p l
      hw py sys ord great fixed names pool step big hc high reg ev table img readp
      F₀ G₀ r E U G Y fam act s₀ emb
  have eq := Prefix.joint_fixed Z enum onto hw py sys ord great names pool step big reg fam src top
    tapes group hc high ev.1 table img action hb alg small
  exact ⟨values,F₀,G₀,r,Y₀,π,G₁,ψ,fam,act,a₀,s₀,h₀,triv,tapes,group,size,eq ▸ action,ext,events⟩

def unaryFixed : Sentence := ⟨unaryFixed_m,unaryFixed_m_freeClosed⟩

theoremₛ derives_unaryFixed : Derives ZFC unaryFixed := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (unaryFixed_sat_l (ZFC.models_zf_l z) η).mpr (unary_fixed z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
