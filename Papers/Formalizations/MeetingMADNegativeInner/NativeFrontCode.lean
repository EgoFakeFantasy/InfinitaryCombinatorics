import Formalizations.MeetingMADNegativeInner.NativeGraftRank
import Formalizations.MeetingMADNegativeInner.RichColor
import Formalizations.MeetingMADNegativeInner.FiniteRamsey

/-!
# Native actual leaf-front certificates
The stop set B is a model element. In particular it can incorporate an
arbitrary internal dense set and later a quantitative budget bound.
-/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketFront_d / packetFront_m (w A U K D S T B s Q) in M using I :=
  ⟪budgetTree_sat_l(w,A,U,K,D,S,Q,s) ∧ Q ⊆ T ∧
    ∀ g, packetBranch_sat_l(w,D,Q,g) →
      ∃ n ∈ w, ∃ u ∈ Q, Formula.satisfies_isRestriction_iff(u,g,n) ∧ s ⊆ u ∧
        ∃ Y ∈ B, Y ⊆ T ∧ budgetTree_sat_l(w,A,U,K,D,S,Y,u) ∧
          (∀ x ∈ Q, s ⊆ x → x ⊆ u → ¬ u ⊆ x →
            ∀ r, packetRank_sat_l(w,A,U,K,D,T,x,r) →
              packetRank_sat_l(w,A,U,K,D,Q,x,r)) ∧
          (∀ x, u ⊆ x → (x ∈ Q ↔ x ∈ Y))⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketGood_d / packetGood_m (w A U K D S T B s) in M using I :=
  ⟪∃ Q, packetFront_sat_l(w,A,U,K,D,S,T,B,s,Q)⟫

variable {w A U K D S T B s Q : M.Domain}

theoremₛ native_branch_restriction (hw : M.IsOmega w)
    {g : M.Domain} (branch : PacketBranch_d pairs w D Q g) :
    ∀ i, M.mem i w → ∀ x, M.IsRestrictionOf pairs x g i → M.mem x Q := by
  intro i hi x rest
  obtain_dep ⟨y,yq,ys⟩ := branch.2 i hi
  have eq := Z.1.eq_of_same_members x y (fun p => by
    constructor
    · intro hp
      have fx := rest.isSetFunctionFromTo branch.1
        ((hw.isOrdinal kp).transitive.memberSubset hi)
      obtain_dep ⟨j,a,pair⟩ := fx.1.1 p hp
      obtain_dep ⟨q,code,qy⟩ := (ys.2 j a).mpr ((rest.2 j a).mp ⟨p,pair,hp⟩)
      exact (pairs.unique code pair) ▸ qy
    · intro hp
      have fy := ys.isSetFunctionFromTo branch.1
        ((hw.isOrdinal kp).transitive.memberSubset hi)
      obtain_dep ⟨j,a,pair⟩ := fy.1.1 p hp
      obtain_dep ⟨q,code,qx⟩ := (rest.2 j a).mpr ((ys.2 j a).mp ⟨p,pair,hp⟩)
      exact (pairs.unique code pair) ▸ qx)
  exact eq.symm ▸ yq

theoremₛ native_trunk_on_branch (hw : M.IsOmega w)
    (space : Fseq_space_d pairs w D S)
    (tree : BudgetTree_d pairs w A U K D S Q s)
    {g : M.Domain} (branch : PacketBranch_d pairs w D Q g) :
    ∃ n, M.mem n w ∧ M.IsRestrictionOf pairs s g n := by
  obtain_dep ⟨n,hn,fs⟩ := (space s).mp (tree.1.1 s tree.2.1)
  obtain_dep ⟨x,hx,rest⟩ := branch.2 n hn
  have fx := rest.isSetFunctionFromTo branch.1
    ((hw.isOrdinal kp).transitive.memberSubset hn)
  have eq : x=s := ((tree.2.2.1 x hx).2).elim
    (native_same_domain_subset Z fx fs) (fun sub =>
      (native_same_domain_subset Z fs fx sub).symm)
  subst x
  exact ⟨n,hn,rest⟩

theoremₛ native_front_stop (hw : M.IsOmega w)
    (space : Fseq_space_d pairs w D S)
    (tree : BudgetTree_d pairs w A U K D S Q s)
    (sub : M.MemberSubset Q T) (qb : M.mem Q B) :
    PacketFront_d pairs w A U K D S T B s Q := by
  refine ⟨tree,sub,?_⟩
  intro g bg
  obtain_dep ⟨n,hn,rest⟩ := native_trunk_on_branch Z hw space tree bg
  exact ⟨n,hn,s,tree.2.1,rest,fun _ h => h,Q,qb,sub,tree,
    fun _ _ sx _ bad => (bad sx).elim,fun _ _ => Iff.rfl⟩

#print axioms native_branch_restriction
#print axioms native_trunk_on_branch
#print axioms native_front_stop
end Formalizations.MeetingMADNegativeInner

