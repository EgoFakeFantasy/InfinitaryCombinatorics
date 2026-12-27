import Formalizations.MeetingMADNegativeInner.RichMaskRank
import Formalizations.MeetingMADNegativeInner.SelectiveSupplyNative

/-! Literal overlap clipping for every old actor, preserving the
genuine minimum richness of the row. -/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (I : kpair_convention_l.Interpretation M) in
set_predicate ActorOverlapBound_d / actorOverlapBound_m (Q a r) in M using I :=
  ⟪∃ X, (∀ x, x ∈ X ↔ x ∈ Q ∧ x ∈ a) ∧ Formula.satisfies_cardinalLessOrEqual_iff(X,r)⟫

/-- If the raw part of a lifted packet avoids the old actor, the entire
overlap is at most the exact rank r (using internal finite cancellation). -/
theoremₛ actor_overlap_from_raw {w k r T Q p a : M.Domain}
    (hw : M.IsOmega w) (hk : M.mem k w) (hr : M.mem r k)
    (tail : ∀ x, M.mem x T ↔ M.mem x k ∧ ¬M.mem x r)
    (raw : M.Equinumerous pairs T p) (eq : M.Equinumerous pairs k Q)
    (sub : M.MemberSubset p Q) (dis : ∀ x, M.mem x p → ¬M.mem x a) :
    ActorOverlapBound_d pairs Q a r := by
  have ko := (hw.isOrdinal kp).mem hk
  have rk : M.MemberSubset r k := ko.transitive.memberSubset hr
  have tr : ∀ x, M.mem x r ↔ M.mem x k ∧ ¬M.mem x T := by
    intro x
    constructor
    · intro hx
      exact ⟨rk x hx,fun h => ((tail x).mp h).2 hx⟩
    · rintro ⟨hx,nt⟩
      exact Classical.byContradiction (fun nh => nt ((tail x).mpr ⟨hx,nh⟩))
  obtainₛ B,bLaw := ⟪x ∈ Q | x ∉ p⟫
  have fk : Finite_d pairs w k := ⟨k,hk,CantorMass.inc Z (fun _ h => h)⟩
  have ts : M.MemberSubset T k := fun x hx => ((tail x).mp hx).1
  have tf := ZF.finite_subset_l pairs zf fk ts
  have rem := parallel_erase_finite Z hw T tf k Q p r B fk eq ts sub raw tr bLaw
  obtainₛ X,xLaw := ⟪x ∈ Q | x ∈ a⟫
  have xb : M.MemberSubset X B := fun x hx =>
    (bLaw x).mpr ⟨((xLaw x).mp hx).1,fun hp => dis x hp ((xLaw x).mp hx).2⟩
  obtain_dep ⟨g,gb⟩ := rem.symm zf pairs
  exact ⟨X,xLaw,CantorMass.trans Z (CantorMass.inc Z xb) ⟨g,gb.1⟩⟩

/-- The literal row clipped by this old actor remains rich at the old
minimum, because the selective carrier can exclude it completely
before any raw packet is chosen. -/
theoremₛ actor_overlap_subrow {w A U k r S a : M.Domain}
    (hw : M.IsOmega w) (sel : NativeSelective pairs w A U)
    (ha : M.mem a A) (old : MinRich_d pairs w A U k r S) :
    ∃ V, (∀ Q, M.mem Q V ↔ M.mem Q S ∧ ActorOverlapBound_d pairs Q a r) ∧
      MinRich_d pairs w A U k r V := by
  obtainₛ V,vLaw := ⟪Q ∈ S | actorOverlapBound_sat_l(Q,a,r)⟫ using pairs
  have sub : M.MemberSubset V S := fun Q hQ => ((vLaw Q).mp hQ).1
  have rich : RichAt_d pairs w A U k r V := by
    obtain_dep ⟨hk,hr,T,tail,Y,yU,yw,F,fA,ff,dis,lift⟩ := old.1
    obtain_dep ⟨B,bU,bLaw⟩ := sel.avoids a ha
    obtain_dep ⟨J,jU,jY,jB⟩ := sel.free.ultra.1.2.2.2 Y B yU bU
    refine ⟨hk,hr,T,tail,J,jU,fun x hx => yw x (jY x hx),F,fA,ff,
      fun x hx b hb => dis x (jY x hx) b hb,?_⟩
    intro p ps size
    obtain_dep ⟨Q,qS,qw,eq,pq,supp⟩ := lift p (fun x hx => jY x (ps x hx)) size
    have bound := actor_overlap_from_raw Z hw hk hr tail size eq pq
      (fun x hx => ((bLaw x).mp (jB x (ps x hx))).2)
    exact ⟨Q,(vLaw Q).mpr ⟨qS,bound⟩,qw,eq,pq,supp⟩
  exact ⟨V,vLaw,minRich_subrow Z old sub rich⟩

#print axioms actor_overlap_from_raw
#print axioms actor_overlap_subrow
end Formalizations.MeetingMADNegativeInner
