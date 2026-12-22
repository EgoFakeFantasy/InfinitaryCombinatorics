import Formalizations.UniversalNull.RandomClopens

/-! Add the full random factor, preserving ccc and realizing all old
clopen events at once in the same completion as the first factor. -/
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
set_predicate Sampling_d / sampling_m () bound in M using K₀ :=
  ⟪∀ w P B R b K H z, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) → cond_order_sat_l(B,R,B) → b ∈ B → (∀ p ∈ B, entry_sat_l(p,b,R)) →
    regular_sat_l(B,R,K,H,z) → BooleanZF.cba_sat_l(K,H,z) →
    ∃ A T t W C S x f D V F Y k L,
      factorNames_sat_l(B,R,A,T,t) ∧ name_pool_sat_l(B,A,t,W) ∧ two_step_sat_l(B,R,B,b,A,T,W,C,S) ∧
      cond_order_sat_l(C,S,C) ∧ kpair_sat_l(x,b,t) ∧ x ∈ C ∧ (∀ y ∈ C, entry_sat_l(y,x,S)) ∧
      (ccc_sat_l(w,B,R,B) → ccc_sat_l(w,C,S,C)) ∧
      projection_sat_l(C,S,B,R,f) ∧ (∀ u p, entry_sat_l(u,p,f) ↔ u ∈ C ∧ ∃ s, kpair_sat_l(u,p,s)) ∧
      regular_sat_l(C,S,D,V,z) ∧ BooleanZF.cba_sat_l(D,V,z) ∧ embedding_sat_l(C,f,K,H,z,D,V,F,Y) ∧
      evaluates_sat_l(w,P,B,R,b,A,C,D,k,L) ∧ clopenMap_sat_l(w,P,K,z,D,V,F,L)⟫

theoremₛ sampling_in_model (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    Sampling_d pairs := by
  intro w P B R b K H z hw py ord hb top small src
  obtain_dep ⟨A,T,t,W,C,S,x,f,D,V,F,Y,na,nt,nh,_,_,_,force,pool,step,big,bt,hx,top',
    ccc,pr,read,reg,alg,emb⟩ := randomStep_in_model Z B R b K H z ord hb top small src
  have names : FactorNames_d M B R A T t := ⟨na,nt,nh,force⟩
  obtain_dep ⟨k,L,ev,map⟩ := clopen_map Z enum onto hw py ord hb top names pool step big
    small reg alg read emb
  exact ⟨A,T,t,W,C,S,x,f,D,V,F,Y,k,L,names,pool,step,big,bt,hx,top',ccc w hw,
    pr,read,reg,alg,emb,ev,map⟩

def sampling : Sentence := ⟨sampling_m,sampling_m_freeClosed⟩

theoremₛ derives_sampling : Derives ZFC sampling := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact (sampling_sat_l I₀ z.1 (ZFC.models_zf_l z) η).mpr (sampling_in_model z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
