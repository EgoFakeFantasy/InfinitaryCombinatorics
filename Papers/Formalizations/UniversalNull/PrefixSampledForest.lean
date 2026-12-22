import Formalizations.UniversalNull.PrefixSampledRun

/-! The forest and the full random factor in a single two-step order.
The compression event is positive for the actual cylinder moves,
and the same calculation applies to any extension of these moves. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate SampledForest_d / sampledForest_m () bound in M using K₀ :=
  ⟪∀ w P T R b, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    cond_order_sat_l(T,R,T) → b ∈ T → (∀ x ∈ T, entry_sat_l(x,b,R)) →
    ∃ X D V A S z F G r U D₂ V₂ A₂ S₂ z₂ p B M₁ t K D₁ V₁ f A₁ S₁ H₁ Y₁ k B₁ H₂ G₁ ψ,
    system_sat_l(w,P,X,T,R,b,D,V) ∧ cond_order_sat_l(D,V,D) ∧
    regular_sat_l(D,V,A,S,z) ∧ BooleanZF.cba_sat_l(A,S,z) ∧
    family_sat_l(w,P,X,F) ∧ acts_sat_l(w,P,D,V,A,S,F,G,r) ∧
    Support.action_sat_l(A,S,G,U) ∧ Formula.satisfies_cardinalLessOrEqual_iff(F,w) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(G,w) ∧
    RandomInput.full_sat_l(w,P,D₂,V₂) ∧ regular_sat_l(D₂,V₂,A₂,S₂,z₂) ∧
    BooleanZF.cba_sat_l(A₂,S₂,z₂) ∧
    p ∈ D ∧ (∀ d ∈ D, entry_sat_l(d,p,V)) ∧
    factorNames_sat_l(D,V,B,M₁,t) ∧ name_pool_sat_l(D,B,t,K) ∧ two_step_sat_l(D,V,D,p,B,M₁,K,D₁,V₁) ∧
    cond_order_sat_l(D₁,V₁,D₁) ∧ (∃ x ∈ D₁, ∀ y ∈ D₁, entry_sat_l(y,x,V₁)) ∧
    (ccc_sat_l(w,D,V,D) → ccc_sat_l(w,D₁,V₁,D₁)) ∧ Insertion.projection_sat_l(D₁,V₁,D,V,f) ∧
    regular_sat_l(D₁,V₁,A₁,S₁,z) ∧ BooleanZF.cba_sat_l(A₁,S₁,z) ∧
    Insertion.embedding_sat_l(D₁,f,A,S,z,A₁,S₁,H₁,Y₁) ∧
    evaluates_sat_l(w,P,D,V,p,B,D₁,A₁,k,B₁) ∧ clopenMap_sat_l(w,P,A,z,A₁,S₁,H₁,B₁) ∧
    clopenLink_sat_l(w,P,D₂,B₁,H₂) ∧ Formula.satisfies_isFunctionFromTo_iff(ψ,F,G₁) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(G₁,w) ∧ extendsAction_sat_l(F,r,H₁,G₁,ψ) ∧
    (∀ g h u, entry_sat_l(g,h,r) → entry_sat_l(g,u,ψ) → onCylinders_sat_l(H₁,h,u)) ∧
    ∀ q ∈ A, ¬ Formula.satisfies_extensionalEq_iff_eq(q,z) →
      ∃ W ∈ A, ¬ Formula.satisfies_extensionalEq_iff_eq(W,z) ∧ entry_sat_l(W,q,S) ∧
      ∃ n ∈ w, ∀ L ∈ w, ∀ j ∈ w, n ⊆ j → ∀ Y, selected_sat_l(P,L,j,Y) → ∀ d ∈ w,
      ∃ s ∈ w, d ∈ s ∧ ∃ m ∈ w, Formula.satisfies_isOrdinalAddition_iff(m,j,s) ∧ j ∈ m ∧
      ∃ C, finite_sat_l(w,C) ∧ sources_sat_l(L,j,m,Y,C) ∧ remainder_sat_l(w,P,L,j,m,Y,C) ∧
      ∃ I, ∃ a ∈ w, j ⊆ a ∧ Formula.satisfies_isInjectionFromTo_iff(I,C,P) ∧
        (∀ E, near_sat_l(P,C,I,a,E) → targets_sat_l(P,j,C,E)) ∧
        ∃ J o e, bits_sat_l(w,C,J,o,e) ∧ ∃ W₂ ∈ A₂,
          ¬ Formula.satisfies_extensionalEq_iff_eq(W₂,z₂) ∧ boxVal_sat_l(w,P,D₂,C,J,o,e,a,I,W₂) ∧
          sampleTests_sat_l(w,P,F,q,W,D₂,C,J,o,e,I,a,W₂,A₁,S₁,z,H₁,H₂,G₁,ψ) ∧
          ∀ G' ψ', extendsAction_sat_l(F,r,H₁,G',ψ') →
            sampleTests_sat_l(w,P,F,q,W,D₂,C,J,o,e,I,a,W₂,A₁,S₁,z,H₁,H₂,G',ψ')⟫

theoremₛ sampledForest_in_model (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    SampledForest_d pairs := by
  intro w P T R b hw power labels hb top
  obtain_dep ⟨X,D,V,A,S,z,F,G,r,U,sys,ord,reg,src,fam,act,group,cf,cg⟩ :=
    countablePieces_in_model Z w P T R b hw power labels hb top
  obtain_dep ⟨D₂,V₂,A₂,S₂,z₂,random,reg₂,big₂,_⟩ := randomBoxes_in_model Z w P hw power
  obtain_dep ⟨p,hp,high⟩ := Forest.top Z sys hw hb top
  obtain_dep ⟨B,M₁,t,K,D₁,V₁,x,f,A₁,S₁,H₁,Y₁,k,B₁,names,pool,step,ord₁,_,hx,top₁,ccc,pr,_,
    reg₁,big,emb,ev,map⟩ := sampling_in_model Z enum onto w P D V p A S z hw power ord hp high reg src
  obtain_dep ⟨H₂,lk⟩ := clopen_link Z hw power random reg₂ map
  obtain_dep ⟨G₁,ψ,fn,size,ext,rule⟩ := cylinder_moves Z act.1 emb.1
  refine ⟨X,D,V,A,S,z,F,G,r,U,D₂,V₂,A₂,S₂,z₂,p,B,M₁,t,K,D₁,V₁,f,A₁,S₁,H₁,Y₁,k,B₁,H₂,G₁,ψ,
    sys,ord,reg,src,fam,act,group,cf,cg,random,reg₂,big₂,hp,high,names,pool,step,ord₁,
    ⟨x,hx,top₁⟩,ccc,pr,reg₁,big,emb,ev,map,lk,fn,CantorMass.trans Z size cf,ext,rule,?_⟩
  intro q hq ne
  obtain_dep ⟨W,hw',nw,wq,n,hn,base⟩ := uniformForest_in_model Z w P X T R b D V A S z F G r
    hw power sys ord reg fam act q hq ne
  refine ⟨W,hw',nw,wq,n,hn,?_⟩
  intro L hL j hj nj Y sel d hd
  obtain_dep ⟨s,hs,ds,m,hm,sum,lt,C,fin,source',rem,I,a,ha,ja,inj,tgt,uni⟩ := base L hL j hj nj Y sel d hd
  obtain_dep ⟨N,hN,lay⟩ := layout Z hw hL hm (((hw.isOrdinal kp).mem hm).transitive.memberSubset lt) source' P
  obtain_dep ⟨J,o,e,grid⟩ := bits Z hw fin
  obtain_dep ⟨W₂,hw₂,nw₂,box⟩ := event_value Z hw power random reg₂ fin grid hN lay ha inj.1
  refine ⟨s,hs,ds,m,hm,sum,lt,C,fin,source',rem,I,a,ha,ja,inj,tgt,J,o,e,grid,W₂,hw₂,nw₂,box,?_,?_⟩
  · exact sample_tests Z hw power src big emb.1 random reg₂ map lk fin grid hN lay ha inj.1 box hq hw' nw uni ext
  intro G' ψ' ext'
  exact sample_tests Z hw power src big emb.1 random reg₂ map lk fin grid hN lay ha inj.1 box hq hw' nw uni ext'

def sampledForest : Sentence := ⟨sampledForest_m,sampledForest_m_freeClosed⟩

theoremₛ derives_sampledForest : Derives ZFC sampledForest := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact (sampledForest_sat_l I₀ z.1 (ZFC.models_zf_l z) η).mpr (sampledForest_in_model z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
