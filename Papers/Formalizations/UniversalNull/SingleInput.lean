import Formalizations.UniversalNull.LabelValues
import Formalizations.UniversalNull.EmptyInput
import Formalizations.UniversalNull.TemplateName
import Formalizations.UniversalNull.ForcedSampler
import Formalizations.UniversalNull.DenseRead

/-! A single forest for all names, together with its full random extension
and the complete Boolean injection induced by the sampled labels. -/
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
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate AllReadings_d / allReadings_m (w P T R b D V d) in M using I₀ :=
  ⟪∀ t, name_sat_l(T,t) → ∃ H K, decisions_sat_l(w,T,R,H,K) ∧ codesName_sat_l(w,T,R,b,t,H) ∧
    ∀ C S f g, ordinary_sat_l(T,R,T,R,C,S) → cond_order_sat_l(C,S,C) →
      projection_sat_l(C,S,T,R,f) → projection_sat_l(C,S,T,R,g) → coords_sat_l(C,f,g) →
      independent_sat_l(w,H,C,S,f,g) → ∀ k ∈ w, namesChart_sat_l(w,P,H,k,D,V,d)⟫

set_predicate BaseForest_d / baseForest_m (w P X T R b D V d E U z) in M using I₀ :=
  ⟪system_sat_l(w,P,X,T,R,b,D,V) ∧ cond_order_sat_l(D,V,D) ∧ d ∈ D ∧
    (∀ p ∈ D, entry_sat_l(p,d,V)) ∧
    (∀ u v, Prefix.reorders_sat_l(w,P,D,V,u,v) → entry_sat_l(d,d,v)) ∧
    regular_sat_l(D,V,E,U,z) ∧ BooleanZF.cba_sat_l(E,U,z) ∧
    (∃ F G r Y, Prefix.family_sat_l(w,P,X,F) ∧ Prefix.acts_sat_l(w,P,D,V,E,U,F,G,r) ∧
      action_sat_l(E,U,G,Y) ∧ Formula.satisfies_cardinalLessOrEqual_iff(F,w) ∧
      Formula.satisfies_cardinalLessOrEqual_iff(G,w) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(z,D) ∧
      ∀ x, x ∈ Y ↔ Formula.satisfies_extensionalEq_iff_eq(x,z) ∨ Formula.satisfies_extensionalEq_iff_eq(x,D)) ∧
    AllReadings_d(w,P,T,R,b,D,V,d)⟫
end

include Z in
theoremₛ all_readings (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (py : full P w) (src : Cond_order_d M T R T) (hb : M.mem b T)
    (top : ∀ p, M.mem p T → ent p b R) (sys : System_d pairs w P X T R b D V)
    (hd : M.mem d D) (high : ∀ p, M.mem p D → ent p d V) :
    AllReadings_d pairs w P T R b D V d := by
  intro t nt
  obtain_dep ⟨H,K,dec,codes⟩ := template_bits Z enum onto src hb top nt w
  refine ⟨H,K,dec,codes,?_⟩
  intro C S f g sq co left right axes force
  have bits := to_bits src dec
  have split := split_of_product Z enum onto src bits sq co left right axes
    (different_in_product Z src bits co left right force)
  exact fun _ hk => force_reading Z enum onto hw py src hb sys hd high bits split hk

section
variable (L₀ : M.Models ZF)
local_alias "Q₀" => kpair_interpretation_l M (And.left L₀) (KP.exists_pair (ZF.modelsKP L₀))
set_predicate SingleInput_d / singleInput_m () bound in M using Q₀,L₀,L₀.1 :=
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
        sampleImage_sat_l(T,R,b,C,S,c,K,L,B,O,z,H,F,Q,t,f,Z)⟫
end

theoremₛ single_input (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    SingleInput_d zf := by
  intro w P T R b hw py src hb top
  obtain_dep ⟨X,D,V,E,U,z,F₀,G₀,r,Y₀,sys,ord,_,dom,algD,act⟩ :=
    Prefix.emptyInput_in_model Z w P T R b hw py src hb top
  obtain_dep ⟨d,hd,high,fixed⟩ := Prefix.invariant_top Z hw sys hb top
  obtain_dep ⟨K,L,z',fam,empty,read,left⟩ := ropen_completion_l zf src
  have eq := Z.1.eq_of_same_members z' z (fun x => iff_of_false (empty x) (dom.2.1 x))
  subst z'
  have small : Regular_d M T R K L z := ⟨fam,empty,read⟩
  obtain_dep ⟨A,J,j,W,C,S,c,p,B,O,G,Y,k,l,names,pool,step,dst,cp,hc,great,ccc,proj,readp,
    reg,alg,emb,ev,map⟩ := sampling_in_model Z enum onto w P D V d E U z hw py ord hd high dom algD
  obtain_dep ⟨H,table⟩ := label_table Z w P T R D V d A k C
  have occ := label_occurrences Z hw py src hb sys ord high names pool step dst ev.1 enum onto table
  obtain_dep ⟨F,Q,t,f,Y',img⟩ := sample_image Z src hb top dst hc great reg alg occ enum onto
    (fun a x h => ((table a x).mp h).1) small left
  exact ⟨X,D,V,d,E,U,z,K,L,⟨sys,ord,hd,high,fixed,dom,algD,⟨F₀,G₀,r,Y₀,act⟩,
    all_readings Z enum onto hw py src hb top sys hd high⟩,small,left,
    A,J,j,W,C,S,c,p,B,O,G,Y,k,l,names,pool,step,dst,cp,hc,great,ccc,proj,readp,
    reg,alg,emb,ev,map,H,F,Q,t,f,Y',table,img⟩

def singleInput : Sentence := ⟨singleInput_m,singleInput_m_freeClosed⟩

theoremₛ derives_singleInput : Derives ZFC singleInput := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (singleInput_sat_l (ZFC.models_zf_l z) η).mpr (single_input z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
