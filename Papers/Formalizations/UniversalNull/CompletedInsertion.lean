import Formalizations.UniversalNull.Commuting

/-! The completed insertion in §8. The source is the nested product
H ×_B (B ×_U A), the target the flat product H ×_U A. The common
isomorphism is the same on the H and A diagrams. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {A B E F G H I J K L S U W Y z : M.Domain}

variable {C O N Q u v o : M.Domain}

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate Diagram_d / diagram_m (H R A S L W l D V E K f) in M using I₀ :=
  ⟪∃ a b c d m g X Y N O C Q z F G U,
    coords_sat_l(D,a,b) ∧ coords_sat_l(E,c,d) ∧ coords_sat_l(L,l,m) ∧
    projection_sat_l(D,V,H,R,a) ∧ projection_sat_l(D,V,A,S,b) ∧
    projection_sat_l(E,K,H,R,c) ∧ projection_sat_l(E,K,L,W,d) ∧
    projection_sat_l(L,W,A,S,m) ∧ projection_sat_l(E,K,A,S,g) ∧
    regular_sat_l(D,V,X,Y,z) ∧ regular_sat_l(E,K,N,O,z) ∧ regular_sat_l(L,W,C,Q,z) ∧
    BooleanZF.cba_sat_l(X,Y,z) ∧ BooleanZF.cba_sat_l(N,O,z) ∧ BooleanZF.cba_sat_l(C,Q,z) ∧
    embedding_sat_l(D,f,N,O,z,X,Y,F,X) ∧ Formula.satisfies_isBijectionFromTo_iff(F,N,X) ∧
    embedding_sat_l(E,d,C,Q,z,N,O,G,U) ∧
    commutes_sat_l(E,L,A,S,d,m,g,C,Q,N,O,z,G) ∧
    commutes_sat_l(D,E,H,R,f,c,a,N,O,X,Y,z,F) ∧
    commutes_sat_l(D,E,A,S,f,g,b,N,O,X,Y,z,F)⟫

set_predicate CompletedInsertion_d / completedInsertion_m () bound in M using I₀ :=
  ⟪∀ H R B J A S U T p g q,
    cond_order_sat_l(H,R,H) → cond_order_sat_l(B,J,B) → cond_order_sat_l(A,S,A) →
    cond_order_sat_l(U,T,U) → projection_sat_l(H,R,B,J,p) → projection_sat_l(B,J,U,T,g) →
    projection_sat_l(A,S,U,T,q) →
    ∃ r L W l D V E K f, projection_sat_l(H,R,U,T,r) ∧ composite_sat_l(p,g,r) ∧
      grid_sat_l(B,J,A,S,g,q,L,W) ∧ cond_order_sat_l(L,W,L) ∧
      projection_sat_l(L,W,B,J,l) ∧
      grid_sat_l(H,R,A,S,r,q,D,V) ∧ cond_order_sat_l(D,V,D) ∧
      grid_sat_l(H,R,L,W,p,l,E,K) ∧ cond_order_sat_l(E,K,E) ∧
      iso_sat_l(p,D,V,E,K,f) ∧ Diagram_d(H,R,A,S,L,W,l,D,V,E,K,f)⟫
end

theoremₛ completed_insertion_in_model : CompletedInsertion_d pairs := by
  intro H R B J A S U T p g q oh ob oa ou top base other
  obtain_dep ⟨r,L,W,l,D,V,E,K,f,proj,comp,mid,ol,pr,fst,flat,od,nest,oe,_,_,_,iso⟩ :=
    insert_rectangles Z H R B J A S U T p g q oh ob oa ou top base other
  refine ⟨r,L,W,l,D,V,E,K,f,proj,comp,mid,ol,pr,flat,od,nest,oe,iso,?_⟩
  obtain_dep ⟨a,b,_,pa,pb,_,flatCoords,_,_⟩ := common_coordinates Z proj other flat
  obtain_dep ⟨c,d,_,pc,pd,_,outerCoords,_,_⟩ := common_coordinates Z top pr nest
  obtain_dep ⟨m,pm,snd⟩ := second Z base other mid
  obtain_dep ⟨h,ph,path⟩ := compose Z pd pm
  have inner : Coords_d M L l m := ⟨fst,snd⟩
  obtain ⟨old,petal⟩ := coordinates_after Z iso flatCoords outerCoords inner pd ph path
  obtain_dep ⟨X,Y,z,fam,empty,ord,ca⟩ := ropen_completion_l zf od
  have rd : Regular_d M D V X Y z := ⟨fam,empty,ord⟩
  have pf := iso_projection Z iso
  obtain_dep ⟨_,⟨N,O,_,re,cb,_⟩,_,_⟩ := complete_coordinate Z od oe pf rd ca
  obtain_dep ⟨F,ef,bij⟩ := iso_complete Z iso od oe rd re ca cb
  obtain_dep ⟨I,⟨C,Q,G,rl,cc,eg⟩,_,_⟩ := complete_coordinate Z oe ol pd re cb
  exact ⟨a,b,c,d,m,h,X,Y,N,O,C,Q,z,F,G,I,flatCoords,outerCoords,inner,
    pa,pb,pc,pd,pm,ph,rd,re,rl,ca,cb,cc,ef,bij,eg,
    commute Z oe ol oa pd pm ph path re rl cb cc eg,
    commute Z od oe oh pf pc pa old rd re ca cb ef,
    commute Z od oe oa pf ph pb petal rd re ca cb ef⟩

def completedInsertion : Sentence := ⟨completedInsertion_m,completedInsertion_m_freeClosed⟩

theoremₛ derives_completedInsertion : Derives ZFC completedInsertion := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (completedInsertion_sat_l I₀ z.1 (ZFC.models_zf_l z)
    (⟨Fin.elim0,f⟩ : Env N 0)).mpr (completed_insertion_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
