import Formalizations.CHBracket.RowCatalog
import Formalizations.CHBracket.RowFactorBounds

/-!
# A ground set of at most κ codes for reals

Take the union over the chosen sets E of earlier representatives of
the full old power sets of E × ω. The bound uses the inaccessible
length. No restriction on the ground continuum is needed.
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

variable (I : kpair_convention_l.Interpretation S) in
set_predicate CodeSpace_d / codeSpace_m (w E Q) in S using I :=
  ⟪∃ T, Formula.satisfies_isCartesianProduct_iff(T,E,w) ∧ Formula.satisfies_isPowerSet_iff(Q,T)⟫

variable {κ ω H : S.Domain}

theoremₛ code_space (lt : Inaccessible_d pairs κ) (hw : S.IsOmega ω) (wk : S.mem ω κ)
    (le : S.CardinalLessOrEqual pairs H κ) (sm : ∀ E, S.mem E H → SmallSet_d pairs κ E) :
    ∃ C, S.CardinalLessOrEqual pairs C κ ∧ ∀ E, S.mem E H →
      ∃ T, S.IsCartesianProduct pairs T E ω ∧ ∀ t, S.MemberSubset t T → S.mem t C := by
  obtainₛ A, a, F, fn, law := ⟪E ∈ H ↦ Q | codeSpace_sat_l(ω,E,Q)⟫ using pairs
  case total =>
    intro E _
    obtain ⟨T,t⟩ := ZF.exists_cartesianProduct zf pairs E ω
    obtain ⟨Q,q⟩ := ZF.exists_powerSet zf T
    exact ⟨Q,T,t,q⟩
  case unique =>
    rintro E _ B C ⟨X,x,p⟩ ⟨Y,y,q⟩
    have eq := Z.1.eq_of_same_members X Y (fun u => (x u).trans (y u).symm)
    subst Y
    exact Z.1.eq_of_same_members B C (fun u => (p u).trans (q u).symm)
  have onto : S.IsSetSurjectiveOnto pairs F H A := by
    intro Q hq
    obtain ⟨E,t,u⟩ := (a Q).mp hq
    exact ⟨E,t,(law E Q).mpr ⟨t,u⟩⟩
  have b := le_comp zf (ZFC.surjection_bound_l pairs Z fn onto) le
  obtain ⟨C,un⟩ := KP.exists_union kp A
  have o := lt.2.1.1.1
  have inf : S.IsInfiniteCardinal pairs ω κ :=
    ⟨lt.2.1.1,ZF.exists_inclusionInjection zf pairs (o.transitive.memberSubset wk)⟩
  refine ⟨C,ZFC.infinite_union_l pairs Z hw inf b un ?_,fun E he => ?_⟩
  · intro Q q
    obtain ⟨E,h,T,t,p⟩ := (a Q).mp q
    obtain ⟨ν,l,j⟩ := SmallSet_d.power Z lt
      (SmallSet_d.product Z lt (sm E h) (SmallSet_d.ordinal Z wk) t) p
    exact le_comp zf j (ZF.exists_inclusionInjection zf pairs (o.transitive.memberSubset l))
  · obtain ⟨Q,hq,u⟩ := fn.2.2 E he
    obtain ⟨_,T,t,p⟩ := (law E Q).mp u
    exact ⟨T,t,fun x m => (un x).mpr ⟨Q,hq,(p x).mpr m⟩⟩

namespace Run
variable (P : Run S κ)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))

def RealCodes (C : S.Domain) : Prop :=
  ∀ i B R, S.mem i κ → P.Row i B R →
    ∃ E T, Reps_d I κ B R E ∧ S.IsCartesianProduct I T E P.ω ∧
      ∀ t, S.MemberSubset t T → S.mem t C

theorem real_codes {D V} (lt : Inaccessible_d I κ) (h : P.Row κ D V)
    (few : P.ShortRows κ) : ∃ C, S.CardinalLessOrEqual I C κ ∧ P.RealCodes C := by
  obtain ⟨H,_,b,s,_,_,all,_⟩ := P.picked h few
  obtain ⟨C,c,u⟩ := code_space P.z lt P.hw (P.omega_lt lt) b s
  refine ⟨C,c,fun i B R t r => ?_⟩
  obtain ⟨E,m,d⟩ := all i B R t r
  obtain ⟨T,p,v⟩ := u E m
  exact ⟨E,T,d,p,v⟩

end Run
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
