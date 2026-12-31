import Formalizations.CHBracket.RowMembership
import Formalizations.CHBracket.RowRepresentatives

/-!
# Small codes for two-step conditions

Code the first coordinate by any equivalent representative and
the second by its membership tests. Representatives may be chosen
independently for each condition.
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

set_predicate StepCode_d / stepCode_m (B R b E L c x) in S :=
  ⟪∃ d ∈ E, ∃ v p s, kpair_sat_l(c,d,v) ∧ kpair_sat_l(x,p,s) ∧
    entry_sat_l(p,d,R) ∧ entry_sat_l(d,p,R) ∧ trace_sat_l(B,R,b,E,L,s,v)⟫

variable {E L b A T W V : S.Domain}
include Z

theoremₛ step_codes (lt : Inaccessible_d pairs κ) (r : Reps_d pairs κ B R E)
    (l : SmallSet_d pairs κ L) (h : Two_step_d S B R B b A T W C V) :
    ∃ X, SmallSet_d pairs κ X ∧
      ∀ x, S.mem x C → ∃ c, S.mem c X ∧ StepCode_d (S := S) B R b E L c x := by
  obtain ⟨P,prod⟩ := ZF.exists_cartesianProduct zf pairs E L
  obtain ⟨Y,pow⟩ := ZF.exists_powerSet zf P
  obtain ⟨D,pr⟩ := ZF.exists_cartesianProduct zf pairs E Y
  have bound := SmallSet_d.power Z lt (SmallSet_d.product Z lt r.2.1 l prod) pow
  refine ⟨D,SmallSet_d.product Z lt r.2.1 bound pr,fun x hx => ?_⟩
  obtain ⟨p,s,k,_,pb,_⟩ := (h.conditions x).mp hx
  obtain ⟨d,de,pd,dp⟩ := r.2.2 p pb.1
  obtain ⟨v,sub,f⟩ := trace_exists Z prod B R b s
  obtain ⟨c,u⟩ := (pairs).total d v
  exact ⟨c,(pr c).mpr ⟨d,de,v,(pow v).mpr sub,u⟩,d,de,v,p,s,u,k,pd,dp,f⟩

theoremₛ trace_agree {U : S.Domain → Prop} {s t v : S.Domain}
    (O : Cond_order_d S B R B) (gen : Generic_d S B R B U) (gb : U b)
    (r : Reps_d pairs κ B R E)
    (u : Trace_d (S := S) B R b E L s v) (w : Trace_d (S := S) B R b E L t v)
    (e : S.Domain → Name_quot_l S B R B U)
    (check : ∀ a m, Check_d S b a m → Qval_d S B R B U m (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ c, S.mem c a ∧ e c = y)
    {x y} (sx : Qval_d S B R B U s x) (ty : Qval_d S B R B U t y)
    (hx : ∀ a, a ∈ x → a ∈ e L) (hy : ∀ a, a ∈ y → a ∈ e L) : x = y := by
  obtain ⟨_,_,d⟩ := Reps_d.basis Z r
  apply (extension_ext_l O zf gen).eq_of_same_members x y
  intro a
  by_cases m : a ∈ e L
  · obtain ⟨i,ii,rfl⟩ := (full L a).mp m
    exact (trace_truth Z O gen gb d.2.2 u e check sx ii).trans
      (trace_truth Z O gen gb d.2.2 w e check ty ii).symm
  · exact ⟨fun a => (m (hx _ a)).elim,fun a => (m (hy _ a)).elim⟩

end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
