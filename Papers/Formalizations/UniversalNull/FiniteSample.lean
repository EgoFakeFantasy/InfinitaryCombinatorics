import Formalizations.UniversalNull.TupleInvariant
import Formalizations.UniversalNull.SingleInput
import Formalizations.UniversalNull.JointGroup

/-! All finite nonempty input sets on the same two-step forcing.
Every indexing of their bits gives a complete embedding of the
regular open algebra of the label product into the fixed algebra. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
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
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}

section
variable (L₀ : M.Models ZF)
local_alias "Q₀" => kpair_interpretation_l M (And.left L₀) (KP.exists_pair (ZF.modelsKP L₀))
set_predicate FiniteSample_d / finiteSample_m () bound in M using Q₀,L₀,L₀.1 :=
  ⟪∀ w P K L a, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    cond_order_sat_l(K,L,K) → a ∈ K → (∀ x ∈ K, entry_sat_l(x,a,L)) →
    ∃ X B R b D' V' z A T t W C S c p D₀ V₀ h Y Q l F G' r Y' π,
      baseForest_sat_l(w,P,X,K,L,a,B,R,b,D',V',z) ∧
      factorNames_sat_l(B,R,A,T,t) ∧ name_pool_sat_l(B,A,t,W) ∧ two_step_sat_l(B,R,B,b,A,T,W,C,S) ∧
      cond_order_sat_l(C,S,C) ∧ kpair_sat_l(c,b,t) ∧ c ∈ C ∧ (∀ x ∈ C, entry_sat_l(x,c,S)) ∧
      (ccc_sat_l(w,B,R,B) → ccc_sat_l(w,C,S,C)) ∧
      projection_sat_l(C,S,B,R,p) ∧ (∀ x q, entry_sat_l(x,q,p) ↔ x ∈ C ∧ ∃ s, kpair_sat_l(x,q,s)) ∧
      regular_sat_l(C,S,D₀,V₀,z) ∧ BooleanZF.cba_sat_l(D₀,V₀,z) ∧ embedding_sat_l(C,p,D',V',z,D₀,V₀,h,Y) ∧
      evaluates_sat_l(w,P,B,R,b,A,C,D₀,Q,l) ∧ clopenMap_sat_l(w,P,D',z,D₀,V₀,h,l) ∧
      family_sat_l(w,P,X,F) ∧ acts_sat_l(w,P,B,R,D',V',F,G',r) ∧ action_sat_l(D',V',G',Y') ∧
      Formula.satisfies_cardinalLessOrEqual_iff(F,w) ∧ Formula.satisfies_cardinalLessOrEqual_iff(G',w) ∧
      (∀ x, x ∈ Y' ↔ Formula.satisfies_extensionalEq_iff_eq(x,z) ∨ Formula.satisfies_extensionalEq_iff_eq(x,B)) ∧
      unaryBook_sat_l(w,P,F,π) ∧
    ∀ E, finite_sat_l(w,E) → (∃ i, i ∈ E) →
      (∃ J, tapeIndex_sat_l(w,E,J)) ∧
      ∀ J, tapeIndex_sat_l(w,E,J) →
      ∃ D V e K₁ L₁ I F₁ q₁ t₁ f₁ Z₁ τ G ψ U,
        rowPower_sat_l(E,K,L,D,V) ∧ cond_order_sat_l(D,V,D) ∧ e ∈ D ∧
        (∀ i ∈ E, entry_sat_l(i,a,e)) ∧ (∀ f ∈ D, entry_sat_l(f,e,V)) ∧
        regular_sat_l(D,V,K₁,L₁,z) ∧ BooleanZF.cba_sat_l(K₁,L₁,z) ∧
        tupleTable_sat_l(w,P,E,J,D,L,B,R,b,A,Q,C,I) ∧
        sampleImage_sat_l(D,V,e,C,S,c,K₁,L₁,D₀,V₀,z,I,F₁,q₁,t₁,f₁,Z₁) ∧
        tensorBook_sat_l(w,P,E,J,F,π,τ) ∧
        jointAction_sat_l(w,P,X,τ,B,R,b,A,T,C,D₀,V₀,F,G,ψ) ∧
        Formula.satisfies_cardinalLessOrEqual_iff(G,w) ∧ action_sat_l(D₀,V₀,G,U) ∧
        extendsAction_sat_l(F,r,h,G,ψ) ∧ jointEvents_sat_l(P,τ,F,ψ,l) ∧ Z₁ ⊆ U⟫
end

theoremₛ finite_sample (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    FiniteSample_d zf := by
  intro w P K L a hw py labels ha great
  obtain_dep ⟨X,B,R,b,D',V',z,_,_,base,_,_,A,T,t,W,C,S,c,p,D₀,V₀,h,Y,Q,l,
    names,pool,step,dst,cp,hc,high,ccc,proj,readp,reg,alg,emb,ev,map,_⟩ :=
    single_input Z enum onto w P K L a hw py labels ha great
  have baseData := base
  obtain_dep ⟨sys,ord,_,top,fixed,_,_,⟨F,G',r,Y',fam,act,a₀,s₀,h₀,_,triv⟩,_⟩ := baseData
  obtain_dep ⟨π,single⟩ := unary_book Z hw py sys.1 fam
  refine ⟨X,B,R,b,D',V',z,A,T,t,W,C,S,c,p,D₀,V₀,h,Y,Q,l,F,G',r,Y',π,
    base,names,pool,step,dst,cp,hc,high,ccc,proj,readp,reg,alg,emb,ev,map,fam,act,a₀,s₀,h₀,triv,single,?_⟩
  rintro E fe ⟨i,hi⟩
  refine ⟨tape_index Z hw (ZF.finite_countable_l pairs zf hw fe) hi,?_⟩
  intro J index
  obtain_dep ⟨D,V,e,rows,src,he,constE,highE⟩ := row_power Z labels ha great E
  obtain_dep ⟨K₁,L₁,z',family,empty,read,left⟩ := ropen_completion_l zf src
  have eq := Z.1.eq_of_same_members z' z (fun x => iff_of_false (empty x) (reg.2.1 x))
  subst z'
  have small : Forest.Regular_d M D V K₁ L₁ z := ⟨family,empty,read⟩
  obtain_dep ⟨I,table⟩ := tuple_table Z w P E J D L B R b A Q C
  have occ := tuple_occurrences Z hw py fe index labels ha rows sys ord top names pool step dst
    ev.1 enum onto table
  obtain_dep ⟨F₁,q₁,t₁,f₁,Z₁,img⟩ := sample_image Z src he highE dst hc high reg alg occ enum onto
    (fun p x h => ((table p x).mp h).1) small left
  obtain_dep ⟨τ,many⟩ := tensor_book Z hw py fe index sys.1 fam single
  obtain_dep ⟨G,ψ,U,group,size,action⟩ :=
    joint_group Z enum onto hw py sys ord top names pool step dst reg fixed fam many.1
  exact ⟨D,V,e,K₁,L₁,I,F₁,q₁,t₁,f₁,Z₁,τ,G,ψ,U,rows,src,he,constE,highE,small,left,table,img,many,
    group,CantorMass.trans Z size s₀,action,joint_extends Z group act emb readp,
    joint_events Z enum onto hw py ord top names pool step reg many.1 group ev,
    tuple_invariant Z hw py index ord top names pool step dst ev.1 enum onto reg hc high table
      img single many group action⟩

def finiteSample : Sentence := ⟨finiteSample_m,finiteSample_m_freeClosed⟩

theoremₛ derives_finiteSample : Derives ZFC finiteSample := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (finiteSample_sat_l (ZFC.models_zf_l z) η).mpr (finite_sample z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
