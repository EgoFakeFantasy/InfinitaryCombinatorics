import Formalizations.UniversalNull.RandomProjection

/-! Adjoin the full random factor to any pointed forcing. The actual
first coordinate gives a projection and a complete Boolean embedding
into the regular-open algebra of the two-step order. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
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

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate RandomStep_d / randomStep_m () bound in M using K₀ :=
  ⟪∀ B R b K H z, cond_order_sat_l(B,R,B) → b ∈ B → (∀ p ∈ B, entry_sat_l(p,b,R)) →
    regular_sat_l(B,R,K,H,z) → BooleanZF.cba_sat_l(K,H,z) →
    ∃ A T t W C S x f D V F Y,
      name_sat_l(B,A) ∧ name_sat_l(B,T) ∧ name_sat_l(B,t) ∧
      norm_name_sat_l(B,R,B,A,A) ∧ norm_name_sat_l(B,R,B,T,T) ∧ norm_name_sat_l(B,R,B,t,t) ∧
      force_all_anchor_sat_l[⟨factor.code.erase,factor.code.closed⟩] (rowₛ[t,A,T],B,R,B) ∧
      name_pool_sat_l(B,A,t,W) ∧ two_step_sat_l(B,R,B,b,A,T,W,C,S) ∧
      cond_order_sat_l(C,S,C) ∧ kpair_sat_l(x,b,t) ∧ x ∈ C ∧ (∀ y ∈ C, entry_sat_l(y,x,S)) ∧
      (∀ w, Formula.satisfies_isOmega_iff(w) → ccc_sat_l(w,B,R,B) → ccc_sat_l(w,C,S,C)) ∧
      projection_sat_l(C,S,B,R,f) ∧ (∀ u p, entry_sat_l(u,p,f) ↔ u ∈ C ∧ ∃ s, kpair_sat_l(u,p,s)) ∧
      regular_sat_l(C,S,D,V,z) ∧ BooleanZF.cba_sat_l(D,V,z) ∧ embedding_sat_l(C,f,K,H,z,D,V,F,Y)⟫

theoremₛ randomStep_in_model : RandomStep_d pairs := by
  intro B R b K H z ord hb top reg src
  obtain_dep ⟨A,T,t,na,nt,nh,xa,xt,xh,force,pre,ccc,ft⟩ := random_names Z ord hb
  obtain_dep ⟨W,C,S,step,big,pool,x,bt,hx,top'⟩ := two_step_pointed_l ord zf na nt nh hb
    (Insertion.proper Z hb) pre ft
  obtain_dep ⟨f,pr,read⟩ := project_step Z ord top step nt big bt hx
  obtain_dep ⟨D,V,z',fam,empty,order,alg⟩ := ropen_completion_l zf big
  have eq := Z.1.eq_of_same_members z' z (fun u =>
    ⟨fun h => (empty u h).elim,fun h => (reg.2.1 u h).elim⟩)
  subst z'
  have reg' : Regular_d M C S D V z := ⟨fam,empty,order⟩
  obtain_dep ⟨F,Y,emb⟩ := cylinder_in_model Z C S B R f K H z D V big ord pr reg reg' src alg
  refine ⟨A,T,t,W,C,S,x,f,D,V,F,Y,na,nt,nh,xa,xt,xh,?_,pool,step,big,bt,hx,top',
    fun w hw chain => two_step_ccc_l ord Z hw chain step nt pre ccc,pr,read,reg',alg,emb⟩
  have eq : (⟨Surface.sp_cons t (Surface.sp_cons A (Surface.sp_cons T Fin.elim0)),fun _ => B⟩ : Env M 3) =
      (((Definable.nilEnv B).push T).push A).push t := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))),rfl⟩
  intro p hp ne
  rw [eq]
  exact force p hp ne

def randomStep : Sentence := ⟨randomStep_m,randomStep_m_freeClosed⟩

theoremₛ derives_randomStep : Derives ZFC randomStep := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (randomStep_sat_l I₀ z.1 (ZFC.models_zf_l z)
    (⟨Fin.elim0,f⟩ : Env N 0)).mpr (randomStep_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
