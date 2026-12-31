import Formalizations.CHBracket.AlternatingRule

/-!
# Coding names by positive membership decisions

The test set L and the dense set E are old. The value of a name
need only be a subset of the image of L in the particular generic
under consideration.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

variable {κ X Y A B R C Q : S.Domain}

set_predicate Sees_d / sees_m (B R b s d a) in S :=
  ⟪∃ v, check_sat_l(b,a,v) ∧ mem_force_sat_l(B,R,B,d,v,s)⟫

set_predicate Trace_d / trace_m (B R b E L s t) in S :=
  ⟪∀ d ∈ E, ∀ a ∈ L, entry_sat_l(d,a,t) ↔ Sees_d(B,R,b,s,d,a)⟫

variable {E L b s t : S.Domain}
include Z

theoremₛ trace_exists (prod : S.IsCartesianProduct pairs A E L) (B R b s : S.Domain) :
    ∃ t, S.MemberSubset t A ∧ Trace_d (S := S) B R b E L s t := by
  obtainₛ t, read := ⟪u ∈ A | ∃ d a, kpair_sat_l(u,d,a) ∧ sees_sat_l(B,R,b,s,d,a)⟫
  refine ⟨t,fun _ h => ((read _).mp h).1,fun d de a al => ?_⟩
  constructor
  · rintro ⟨u,k,m⟩
    obtain ⟨_,d',a',k',h⟩ := (read u).mp m
    obtain ⟨rfl,rfl⟩ := kpair_injective_l S k k'
    exact h
  · intro h
    obtain ⟨u,k⟩ := (pairs).total d a
    exact ⟨u,k,(read u).mpr ⟨(prod u).mpr ⟨d,de,a,al,k⟩,d,a,k,h⟩⟩

theoremₛ trace_truth {U : S.Domain → Prop} {x : Name_quot_l S B R B U}
    (O : Cond_order_d S B R B) (gen : Generic_d S B R B U) (gb : U b)
    (dense : ∀ p, S.mem p B → ∃ q, YesMetaZFC.Model.Forcing.Internal.Below_d S B R B q p ∧ S.mem q E)
    (tr : Trace_d (S := S) B R b E L s t)
    (e : S.Domain → Name_quot_l S B R B U)
    (check : ∀ a r, Check_d S b a r → Qval_d S B R B U r (e a))
    (v : Qval_d S B R B U s x) {a} (al : S.mem a L) :
    e a ∈ x ↔ ∃ d, U d ∧ S.mem d E ∧ Entry_d S d a t := by
  constructor
  · intro m
    obtain ⟨r,c,_,_⟩ := zf_check_l S zf (gen.proper b gb).1 a
    obtain ⟨p,hp,f⟩ := (qval_mem_forcing_l O zf gen (check a r c) v).mpr m
    obtain ⟨q,gq,qe,qp⟩ := dense_hits Z O gen dense hp
    exact ⟨q,gq,qe,(tr q qe a al).mpr ⟨r,c,(regular_mem_l O r s).1 p q (gen.proper p hp).1 qp f⟩⟩
  · rintro ⟨q,gq,qe,u⟩
    obtain ⟨r,c,f⟩ := (tr q qe a al).mp u
    exact (qval_mem_forcing_l O zf gen (check a r c) v).mp ⟨q,gq,f⟩

end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
