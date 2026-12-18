import GuardedInduction
import SplitSerial

/-! From adjacent preservation to all rows, including zero and arbitrary limits. -/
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

/-- A countable set of parameters chosen before the hull and before
the splitter. The lift, and the family of possible tables for every
prefix, are available when proving the adjacent step. -/
def LiftedSplitSuccessors (ω b δ F T γ D : M.Domain) : Prop :=
  ∀ P, ∃ E, M.CardinalLessOrEqual pairs E ω ∧
    ∀ χ I N, Hsub_d pairs ω χ I N → M.MemberSubset E N →
      M.mem ω N → M.mem F N → M.mem T N → M.mem b N →
      ∀ w v, Hlift_d M ω δ F T b χ I N w v → Prepared Z ω b F T N P D →
      ∀ X, M.MemberSubset X ω → AdjacentSplit Z ω b F T N X γ

/-- Preservation of every old ω-splitting family along a countable
support iteration from the adjacent test. The external enumeration
is used to test forcing by generics, never to enumerate the stages. -/
theorem split_of_adjacent {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (fam : OmegaSplit_d M ω A)
    (rule : Row_rule_d pairs true ω φ ρ) (pr : Row_pr_rule_d pairs φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F T)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (next : LiftedSplitSuccessors Z ω b δ F T γ D) (gen : Generic_d M D V D U) :
    Miller.CheckedAt Z (fun L _ => OmegaSplit_d L) ω A b D V U := by
  have sys := it.1
  have fin := sys.stages γ D V hd hv
  apply split_of_hits Z hw fin enum onto fam.1 _ gen
  intro W H K p J prod bits hp sch rich
  obtain_dep ⟨L,cross⟩ := ZF.exists_cartesianProduct zf pairs W D
  obtain_dep ⟨P,power⟩ := ZF.exists_powerSet zf L
  obtain_dep ⟨E,size,step⟩ := next P
  obtain_dep ⟨Y,small,prepare⟩ := reading_seed Z hw sys prod cross power H
  obtain_dep ⟨R₀,real⟩ := ZF.exists_powerSet zf ω
  obtain_dep ⟨t,C,graph,pt⟩ := check_exists_l M Z.1 (check_ind_l M zf) (check_ops_l M zf) b R₀
  obtain_dep ⟨Q,both⟩ := KP.exists_unionOfTwo kp E Y
  obtain_dep ⟨_,count,seed⟩ := add_four Z hw (ZF.countable_union_two_l pairs zf hw size small both)
    R₀ C γ p
  obtain_dep ⟨_,χ,I,N,w,v,J',_,hull,inc,wn,fn,tn,_,bn,_,jn,lift,check,total,_⟩ :=
    row_iteration_pr_prepare_l Z hw rule pr it count
  obtain ⟨qn,rn,cn,gn,pn⟩ := seed N inc
  obtain ⟨read,answer⟩ :=
    prepare χ I N hull (fun x h => qn x ((both x).mpr (.inr h))) w v lift J' jn check total
  obtain_dep ⟨X,xa,splits⟩ := split_hull Z hw fam hull.2.2.2.2.1
  have adj := step χ I N hull (fun x h => qn x ((both x).mpr (.inl h))) wn fn tn bn w v lift
    read X (fam.1 X xa)
  have bd := sys.conditions.1.empty_mem_of_nonempty kp
    ⟨γ,(sys.conditions.2.2 γ).mpr ⟨D,hd⟩⟩ sys.empty
  obtain_dep ⟨B,hb⟩ := (sys.conditions.2.2 b).mp bd
  obtain_dep ⟨R,hr⟩ := (sys.relations.2.2 b).mp bd
  have row := sys.stages b B R hb hr
  have base := empty_master Z sys.empty row bn
  have keep := split_zero Z sys.empty row hull (hull_lookup Z hull sys.conditions.2.1 fn bn hb)
    (hull_lookup Z hull sys.relations.2.1 tn bn hr) real ⟨rn,C,t,cn,graph,pt⟩ splits base
  have interval := guarded_induction Z enum onto hull fn tn wn rule it gn hd hv read adj bn
    (fun x h => (sys.empty x h).elim) hb hr
  obtain_dep ⟨m,master,mp,cut⟩ := first_split_master Z sys.empty row fin base keep interval hp pn
  obtain_dep ⟨G,g,gm⟩ := internal_generic_l fin.order enum onto master.1 master.2.1
  have gp := g.upward m p gm hp mp
  exact ⟨X,G,xa,g,gp,fun k _ => answer γ D V gn hd hv W K p J bits hp pn rich sch X m master
    cut G g gm gp k⟩

end RowQuotient
end InfinitaryCombinatorics.CountableSupport
