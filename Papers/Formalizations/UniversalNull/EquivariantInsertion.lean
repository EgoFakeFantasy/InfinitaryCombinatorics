import Formalizations.UniversalNull.RebracketMotion
import Formalizations.UniversalNull.CorrectSquare

/-! Choose the insertion and its completed maps once, before the
coherent motions. The induced actions commute with both the Boolean
reassociation isomorphism and the embedded intermediate factor. -/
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
variable {α β γ δ ε ζ η θ α' β' γ' δ' ε' ζ' : M.Domain}


variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate EquivariantInsertion_d / equivariantInsertion_m () bound in M using I₀ :=
  ⟪∀ H R B J A S U T p g q,
    cond_order_sat_l(H,R,H) → cond_order_sat_l(B,J,B) → cond_order_sat_l(A,S,A) →
    cond_order_sat_l(U,T,U) → projection_sat_l(H,R,B,J,p) → projection_sat_l(B,J,U,T,g) →
    projection_sat_l(A,S,U,T,q) →
    ∃ r L W l D V E K f, projection_sat_l(H,R,U,T,r) ∧ composite_sat_l(p,g,r) ∧
      grid_sat_l(B,J,A,S,g,q,L,W) ∧ cond_order_sat_l(L,W,L) ∧
      projection_sat_l(L,W,B,J,l) ∧
      grid_sat_l(H,R,A,S,r,q,D,V) ∧ cond_order_sat_l(D,V,D) ∧
      grid_sat_l(H,R,L,W,p,l,E,K) ∧ cond_order_sat_l(E,K,E) ∧
      iso_sat_l(p,D,V,E,K,f) ∧ diagram_sat_l(H,R,A,S,L,W,l,D,V,E,K,f) ∧
      correct_sat_l(B,J,A,S,U,T,g,q,L,W) ∧ correct_sat_l(H,R,A,S,U,T,r,q,D,V) ∧
      correct_sat_l(H,R,L,W,B,J,p,l,E,K) ∧
      ∃ d X Y N O C Q z F G I,
        projection_sat_l(E,K,L,W,d) ∧ (∀ y t, entry_sat_l(y,t,d) ↔ y ∈ E ∧ ∃ h, kpair_sat_l(y,h,t)) ∧
        regular_sat_l(D,V,X,Y,z) ∧ regular_sat_l(E,K,N,O,z) ∧ regular_sat_l(L,W,C,Q,z) ∧
        embedding_sat_l(D,f,N,O,z,X,Y,F,X) ∧ Formula.satisfies_isBijectionFromTo_iff(F,N,X) ∧
        embedding_sat_l(E,d,C,Q,z,N,O,G,I) ∧
        ∀ α β γ δ, aut_sat_l(H,R,H,α) → aut_sat_l(B,J,B,β) → aut_sat_l(A,S,A,γ) →
          aut_sat_l(U,T,U,δ) → equivariant_sat_l(p,α,β) → equivariant_sat_l(g,β,δ) →
          equivariant_sat_l(q,γ,δ) →
          ∃ ε ζ η ε' ζ' η',
            aut_sat_l(L,W,L,ε) ∧ pairMotion_sat_l(L,β,γ,ε) ∧
            aut_sat_l(D,V,D,ζ) ∧ pairMotion_sat_l(D,α,γ,ζ) ∧
            aut_sat_l(E,K,E,η) ∧ pairMotion_sat_l(E,α,ε,η) ∧
            equivariant_sat_l(l,ε,β) ∧ equivariant_sat_l(d,η,ε) ∧ equivariant_sat_l(f,ζ,η) ∧
            lift_sat_l(L,C,Q,ε,ε') ∧ lift_sat_l(D,X,Y,ζ,ζ') ∧ lift_sat_l(E,N,O,η,η') ∧
            equivariant_sat_l(F,η',ζ') ∧ equivariant_sat_l(G,ε',η')⟫

theoremₛ equivariantInsertion_in_model : EquivariantInsertion_d pairs := by
  intro H R B J A S U T p g q oh ob oa ou top base other
  obtain_dep ⟨r,L,W,l,D,V,E,K,f,proj,comp,mid,ol,pr,flat,od,nest,oe,iso,diag,cm,cf,cn⟩ :=
    correct_insertion_in_model Z H R B J A S U T p g q oh ob oa ou top base other
  refine ⟨r,L,W,l,D,V,E,K,f,proj,comp,mid,ol,pr,flat,od,nest,oe,iso,diag,cm,cf,cn,?_⟩
  obtain_dep ⟨a,b,c,d,m,h,X,Y,N,O,C,Q,z,F,G,I,_,outer,inner,
    _,_,_,pd,_,_,rd,re,rl,_,_,_,ef,bij,eg,_⟩ := diag
  refine ⟨d,X,Y,N,O,C,Q,z,F,G,I,pd,outer.2,rd,re,rl,ef,bij,eg,?_⟩
  intro α β γ δ ha hb hc hd ep eg' eq
  obtain_dep ⟨ε,he,me⟩ := grid_motion Z base other mid hb hc hd eg' eq
  obtain_dep ⟨ζ,hz,mz⟩ := grid_motion Z proj other flat ha hc hd (motion_composite comp ep eg') eq
  have el := motion_first me inner.1
  obtain_dep ⟨η,ht,mt⟩ := grid_motion Z top pr nest ha he hb ep el
  have ed := motion_second mt outer.2
  have ex := motion_rebracket Z ep nest iso me mz mt
  obtain_dep ⟨ε',le⟩ := lift_motion Z ol rl he
  obtain_dep ⟨ζ',lz⟩ := lift_motion Z od rd hz
  obtain_dep ⟨η',lt⟩ := lift_motion Z oe re ht
  exact ⟨ε,ζ,η,ε',ζ',η',he,me,hz,mz,ht,mt,el,ed,ex,le,lz,lt,
    motion_pull Z (iso_projection Z iso) hz ht ex lz lt rd ef,
    motion_pull Z pd ht he ed lt le re eg⟩

def equivariantInsertion : Sentence := ⟨equivariantInsertion_m,equivariantInsertion_m_freeClosed⟩

theoremₛ derives_equivariantInsertion : Derives ZFC equivariantInsertion := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (equivariantInsertion_sat_l I₀ z.1 (ZFC.models_zf_l z)
    (⟨Fin.elim0,f⟩ : Env N 0)).mpr (equivariantInsertion_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
