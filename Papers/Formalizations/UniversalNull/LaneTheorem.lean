import Formalizations.UniversalNull.LaneCompatible

/-! Existence of the two-step algebra and of the entire countable family
of diagonal automorphisms for every finite input layout. The same family
acts on the embedded forest and the evaluated old clopens. -/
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

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (py : pow P w) (sys : System_d pairs w P X K L a B R)
    (grid : Bits_d M w I J o e) (fin : Finite_d pairs w I)
    (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate ForestDiagonal_d / forestDiagonal_m () bound in M using I₀ :=
  ⟪∀ w P K L a, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    cond_order_sat_l(K,L,K) → a ∈ K → (∀ x ∈ K, entry_sat_l(x,a,L)) →
    ∃ X B R D₀ V₀ z F G₀ r U₀ b A T t W C S p D V H Y k Q,
      system_sat_l(w,P,X,K,L,a,B,R) ∧ cond_order_sat_l(B,R,B) ∧
      regular_sat_l(B,R,D₀,V₀,z) ∧ BooleanZF.cba_sat_l(D₀,V₀,z) ∧
      family_sat_l(w,P,X,F) ∧ acts_sat_l(w,P,B,R,D₀,V₀,F,G₀,r) ∧
      Support.action_sat_l(D₀,V₀,G₀,U₀) ∧ Formula.satisfies_cardinalLessOrEqual_iff(F,w) ∧
      b ∈ B ∧ (∀ x ∈ B, entry_sat_l(x,b,R)) ∧ factorNames_sat_l(B,R,A,T,t) ∧
      name_pool_sat_l(B,A,t,W) ∧ two_step_sat_l(B,R,B,b,A,T,W,C,S) ∧
      cond_order_sat_l(C,S,C) ∧ (∃ x ∈ C, ∀ y ∈ C, entry_sat_l(y,x,S)) ∧
      (ccc_sat_l(w,B,R,B) → ccc_sat_l(w,C,S,C)) ∧ Insertion.projection_sat_l(C,S,B,R,p) ∧
      regular_sat_l(C,S,D,V,z) ∧ BooleanZF.cba_sat_l(D,V,z) ∧
      embedding_sat_l(C,p,D₀,V₀,z,D,V,H,Y) ∧
      evaluates_sat_l(w,P,B,R,b,A,C,D,k,Q) ∧ clopenMap_sat_l(w,P,D₀,z,D,V,H,Q) ∧
      ∀ I J o e, bits_sat_l(w,I,J,o,e) → finite_sat_l(w,I) →
        ∃ G ψ U, fullAction_sat_l(w,P,X,I,J,o,e,B,R,b,A,T,C,D,V,F,G,ψ) ∧
          Formula.satisfies_cardinalLessOrEqual_iff(G,w) ∧ Support.action_sat_l(D,V,G,U) ∧
          extendsAction_sat_l(F,r,H,G,ψ) ∧ onEvents_sat_l(w,P,X,I,J,o,e,F,ψ,Q)⟫

include enum onto in
theoremₛ forestDiagonal_in_model : ForestDiagonal_d pairs := by
  intro w P K L a hw py labels ha greatest
  obtain_dep ⟨X,B,R,D₀,V₀,z,F,G₀,r,U₀,sys,ord,small,alg,fam,act,base,cf,_⟩ :=
    countablePieces_in_model Z w P K L a hw py labels ha greatest
  obtain_dep ⟨b,hb,top,fixed⟩ := invariant_top Z hw sys ha greatest
  obtain_dep ⟨A,T,t,W,C,S,x,p,D,V,H,Y,k,Q,names,pool,step,big,_,hx,high,ccc,proj,read,
    reg,cba,emb,values,map⟩ := sampling_in_model Z enum onto w P B R b D₀ V₀ z hw py ord hb top small alg
  refine ⟨X,B,R,D₀,V₀,z,F,G₀,r,U₀,b,A,T,t,W,C,S,p,D,V,H,Y,k,Q,sys,ord,small,alg,fam,act,base,
    cf,hb,top,names,pool,step,big,⟨x,hx,high⟩,ccc,proj,reg,cba,emb,values,map,?_⟩
  intro I J o e grid fin
  obtain_dep ⟨G,ψ,group,size⟩ := full_action Z enum onto hw py sys grid fin ord top names pool step big
    reg fixed fam
  obtain_dep ⟨U,action⟩ := full_group Z enum onto hw py sys grid fin ord top names pool step reg fam group
  exact ⟨G,ψ,U,group,CantorMass.trans Z size cf,action,full_extends Z group act emb read,
    full_events Z enum onto hw py sys grid fin ord top names pool step reg group values⟩

def forestDiagonal : Sentence := ⟨forestDiagonal_m,forestDiagonal_m_freeClosed⟩

theoremₛ derives_forestDiagonal : Derives ZFC forestDiagonal := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact (forestDiagonal_sat_l I₀ z.1 (ZFC.models_zf_l z) η).mpr (forestDiagonal_in_model z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
