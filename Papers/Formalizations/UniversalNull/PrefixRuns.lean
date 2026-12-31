import Formalizations.UniversalNull.PrefixTests
import Formalizations.UniversalNull.PrefixGroup
import Formalizations.UniversalNull.PrefixUniformForest

/-! Compression in any common complete algebra receiving the forest
and random algebras independently, with an action extending the forest
action. No density of ordinary product rectangles is assumed. -/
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
variable {A₁ S₁ z₁ A₂ S₂ z₂ H₁ H₂ D₂ V₂ q₁ W₁ W₂ W₃ G₁ R₁ : M.Domain}

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate Independent_d / independent_m (A S z B R t K V b H L) in M using K₀ :=
  ⟪BooleanZF.cbh_sat_l(A,S,z,K,V,b,H) ∧ BooleanZF.cbh_sat_l(B,R,t,K,V,b,L) ∧
    ∀ x y u v d, entry_sat_l(x,u,H) → entry_sat_l(y,v,L) →
      ¬ Formula.satisfies_extensionalEq_iff_eq(x,z) → ¬ Formula.satisfies_extensionalEq_iff_eq(y,t) →
      BooleanZF.meet_sat_d(K,V,v,u,d) → ¬ Formula.satisfies_extensionalEq_iff_eq(d,b)⟫

set_predicate CommonRuns_d / commonRuns_m
    (w P A S z F r q W D₂ A₂ S₂ z₂ C J o e I a W₂) in M using K₀ :=
  ⟪∀ A₁ S₁ z₁ H₁ H₂ G₁ ψ, BooleanZF.cba_sat_l(A₁,S₁,z₁) →
    Independent_d(A,S,z,A₂,S₂,z₂,A₁,S₁,z₁,H₁,H₂) →
    Formula.satisfies_isFunctionFromTo_iff(ψ,F,G₁) → extendsAction_sat_l(F,r,H₁,G₁,ψ) →
    ∃ L q₁ W₁ W₃ t, tests_sat_l(w,P,D₂,C,J,o,e,I,a,F,ψ,H₂,G₁,A₁,L) ∧
      (∃ R, R ∈ L) ∧ entry_sat_l(q,q₁,H₁) ∧ entry_sat_l(W,W₁,H₁) ∧ entry_sat_l(W₂,W₃,H₂) ∧
      BooleanZF.meet_sat_d(A₁,S₁,W₃,W₁,t) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(t,z₁) ∧
      Compression.runs_sat_l(A₁,S₁,G₁,L,q₁,t)⟫

set_predicate ForestRuns_d / forestRuns_m () bound in M using K₀ :=
  ⟪∀ w P T R b, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    cond_order_sat_l(T,R,T) → b ∈ T → (∀ x ∈ T, entry_sat_l(x,b,R)) →
    ∃ X D V A S z F G r U D₂ V₂ A₂ S₂ z₂,
    system_sat_l(w,P,X,T,R,b,D,V) ∧ cond_order_sat_l(D,V,D) ∧
    regular_sat_l(D,V,A,S,z) ∧ BooleanZF.cba_sat_l(A,S,z) ∧
    family_sat_l(w,P,X,F) ∧ acts_sat_l(w,P,D,V,A,S,F,G,r) ∧
    Support.action_sat_l(A,S,G,U) ∧ Formula.satisfies_cardinalLessOrEqual_iff(F,w) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(G,w) ∧
    RandomInput.full_sat_l(w,P,D₂,V₂) ∧ regular_sat_l(D₂,V₂,A₂,S₂,z₂) ∧
    BooleanZF.cba_sat_l(A₂,S₂,z₂) ∧
    ∀ q ∈ A, ¬ Formula.satisfies_extensionalEq_iff_eq(q,z) →
      ∃ W ∈ A, ¬ Formula.satisfies_extensionalEq_iff_eq(W,z) ∧ entry_sat_l(W,q,S) ∧
      ∃ n ∈ w, ∀ L ∈ w, ∀ j ∈ w, n ⊆ j → ∀ Y, selected_sat_l(P,L,j,Y) → ∀ d ∈ w,
      ∃ s ∈ w, d ∈ s ∧ ∃ m ∈ w, Formula.satisfies_isOrdinalAddition_iff(m,j,s) ∧ j ∈ m ∧
      ∃ C, finite_sat_l(w,C) ∧ sources_sat_l(L,j,m,Y,C) ∧ remainder_sat_l(w,P,L,j,m,Y,C) ∧
      ∃ I, ∃ a ∈ w, j ⊆ a ∧ Formula.satisfies_isInjectionFromTo_iff(I,C,P) ∧
        (∀ E, near_sat_l(P,C,I,a,E) → targets_sat_l(P,j,C,E)) ∧
        ∃ J o e, bits_sat_l(w,C,J,o,e) ∧ ∃ W₂ ∈ A₂,
          ¬ Formula.satisfies_extensionalEq_iff_eq(W₂,z₂) ∧ boxVal_sat_l(w,P,D₂,C,J,o,e,a,I,W₂) ∧
          CommonRuns_d(w,P,A,S,z,F,r,q,W,D₂,A₂,S₂,z₂,C,J,o,e,I,a,W₂)⟫
end

theoremₛ forestRuns_in_model : ForestRuns_d pairs := by
  intro w P T R b hw power labels hb top
  obtain_dep ⟨X,D,V,A,S,z,F,G,r,U,sys,ord,reg,src,fam,act,group,cf,cg⟩ :=
    countablePieces_in_model Z w P T R b hw power labels hb top
  obtain_dep ⟨D₂,V₂,A₂,S₂,z₂,random,reg₂,big₂,_⟩ := randomBoxes_in_model Z w P hw power
  refine ⟨X,D,V,A,S,z,F,G,r,U,D₂,V₂,A₂,S₂,z₂,sys,ord,reg,src,fam,act,group,cf,cg,random,reg₂,big₂,?_⟩
  intro q hq ne
  obtain_dep ⟨W,hw',nw,wq,n,hn,base⟩ := uniformForest_in_model Z w P X T R b D V A S z F G r
    hw power sys ord reg fam act q hq ne
  refine ⟨W,hw',nw,wq,n,hn,?_⟩
  intro L hL j hj nj Y sel d hd
  obtain_dep ⟨s,hs,ds,m,hm,sum,lt,C,fin,source',rem,I,a,ha,ja,inj,tgt,uni⟩ := base L hL j hj nj Y sel d hd
  obtain_dep ⟨N,hN,lay⟩ := layout Z hw hL hm (((hw.isOrdinal kp).mem hm).transitive.memberSubset lt) source' P
  obtain_dep ⟨J,o,e,grid⟩ := bits Z hw fin
  obtain_dep ⟨W₂,hw₂,nw₂,box⟩ := event_value Z hw power random reg₂ fin grid hN lay ha inj.1
  refine ⟨s,hs,ds,m,hm,sum,lt,C,fin,source',rem,I,a,ha,ja,inj,tgt,J,o,e,grid,W₂,hw₂,nw₂,box,?_⟩
  rintro A₁ S₁ z₁ H₁ H₂ G₁ ψ alg ⟨left,right,free⟩ _ ext
  obtain_dep ⟨L',spec,has⟩ := tests Z w P D₂ C J o e I a F ψ H₂ G₁ A₁ hw
  obtain_dep ⟨q₁,_,qq⟩ := left.function.2.2 q hq
  obtain_dep ⟨W₁,hw₁,ww⟩ := left.function.2.2 W hw'
  obtain_dep ⟨W₃,hw₃,vu⟩ := right.function.2.2 W₂ hw₂
  obtain_dep ⟨t,meet⟩ := alg.meet W₃ W₁ hw₃ hw₁
  exact ⟨L',q₁,W₁,W₃,t,spec,has,qq,ww,vu,meet,free W W₂ W₁ W₃ t ww vu nw nw₂ meet,
    run Z hw power src alg left random reg₂ right fin grid hN lay ha inj.1 box uni ext spec qq ww vu meet⟩

def forestRuns : Sentence := ⟨forestRuns_m,forestRuns_m_freeClosed⟩

theoremₛ derives_forestRuns : Derives ZFC forestRuns := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (forestRuns_sat_l I₀ z.1 (ZFC.models_zf_l z)
    (⟨Fin.elim0,f⟩ : Env N 0)).mpr (forestRuns_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
