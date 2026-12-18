import GuardedThread
import ThreadFusion

/-! The proper master and both colours at limits. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.SetTheory.Internal

variable {ω α β γ δ b B R C S D V A T P H K J Q L χ I N X Y W F E v w p q r s t
  a i j k n m f g h d u' y z : M.Domain}
variable {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U

/-- Limit step for the splitting interval lemma, including the case
where the support of N stops strictly below the right endpoint. -/
theorem guarded_limit {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hull : Hsub_d pairs ω χ I N) (fn : M.mem F N) (tn : M.mem T N) (wn : M.mem ω N)
    (rule : Row_rule_d pairs true ω φ ρ) (it : Row_iteration_d pairs true ω b φ ρ δ F T)
    (lim : M.IsLimitOrdinal γ) (gn : M.mem γ N) (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (prep : Prepared Z ω b F T N P L) (room : M.MemberSubset D L)
    (earlier : SplitIntervals Z ω b F T γ N X)
    (an : M.mem α N) (ag : M.mem α γ) (hb : Entry_d M α B F) (hr : Entry_d M α R T) :
    SplitInterval Z ω α B R b D V N X := by
  intro m master keep τ K quot name hit
  have sys := it.1
  have fin := sys.stages γ D V hd hv
  have row := sys.stages α B R hb hr
  have dn := hull_lookup Z hull sys.conditions.2.1 fn gn hd
  obtain_dep ⟨w,cw,_⟩ := zf_check_l M zf row.base ω
  obtain_dep ⟨a,cx,_⟩ := zf_check_l M zf row.base X
  obtain_dep ⟨E,W,sched,tasks,dense,cover⟩ :=
    split_schedule Z hull.1 hull.2.2.2.2.1 dn fin.order b P X
  have run : ∀ γ₀ A x, M.IsCofinalNondecreasingOrdinalSequence pairs A ω γ₀ →
      (∀ i a, Entry_d M i a A → M.mem a N ∧ M.mem a γ) →
      Entry_d M b α A → KPair_d M x m τ →
      ∃ X Q, M.IsSetFunctionFromTo pairs Q ω X ∧ Entry_d M b x Q ∧
        (∀ i y, Entry_d M i y Q → Row_pr_thread_d pairs F T b D N A i y) ∧
        ∀ i j y z, M.SuccessorOf j i → Entry_d M i y Q → Entry_d M j z Q →
          Row_pr_advance_d pairs F T b D V N A E i y z := by
    intro γ₀ A x weak idx start code
    have init : GuardedState_d pairs splitFormula (Definable.nilEnv b) F T b D N A w a b x :=
      ⟨α,B,R,m,τ,start,hb,hr,⟨m,τ,K,code,master,name,quot,hit⟩,code,
        (guarded_iff Z enum onto row cw cx).mpr ⟨master,keep⟩⟩
    exact guarded_thread Z enum onto hull fn tn gn sys hd hv prep earlier cw cx weak idx
      sched tasks init
  obtain_dep ⟨q,hq,rest,low,make,hits⟩ :=
    fuse_schedule Z hull fn wn rule it lim gn hd hv an ag hb hr master name E run
  have good := make sched.1 dense
  refine ⟨q,hq,rest,good,low,?_⟩
  intro U gen gq
  apply split_by_readings Z fin (prep.1 γ D V gn hd hv room) good gen gq
  intro H hp hn openH i hi
  obtain_dep ⟨j,Y,hj,jy,law⟩ := cover H hp hn openH i hi
  obtain_dep ⟨Y',r,jy',gr,ry⟩ := hits U gen gq j hj
  have eq := sched.1.2 j Y Y' jy jy'
  subst Y'
  obtain_dep ⟨_,⟨s,hs,above,sx,left⟩,t,ht,it',tx,right⟩ := (law r).mp ry
  exact ⟨⟨s,hs,above,sx,r,gr,left⟩,t,ht,it',tx,r,gr,right⟩

end RowQuotient
end InfinitaryCombinatorics.CountableSupport
