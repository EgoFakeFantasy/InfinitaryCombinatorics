import Formalizations.MeetingMADNegativeInner.NativeNoTraceNullSentence
import CantorAlgebra

/-! Random forcing in the positive measurable set presentation ordered
by inclusion. Its separative quotient is the usual measure algebra:
two conditions are compatible exactly when their intersection is
positive. We use literal measurable representatives. -/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive

universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (I : kpair_convention_l.Interpretation M) in
set_predicate NativeRandomPoset_d / nativeRandomPoset_m (w P C R) in M using I :=
  ⟪(∀ p, p ∈ C ↔ CantorMass.meas_sat_l(w,P,p) ∧ ¬CantorMass.null_sat_l(w,P,p)) ∧
    (∀ p q, entry_sat_l(p,q,R) ↔ p ∈ C ∧ q ∈ C ∧ p ⊆ q)⟫

variable {w P C R q p n t : M.Domain}

theoremₛ native_random_poset_exists (w P : M.Domain) :
    ∃ C R, NativeRandomPoset_d pairs w P C R := by
  obtainₛ C,hC := ⟪p ∈ 𝒫(P) | CantorMass.meas_sat_l(w,P,p) ∧ ¬CantorMass.null_sat_l(w,P,p)⟫ using pairs
  obtain_dep ⟨V,prod⟩ := ZF.exists_cartesianProduct zf pairs C C
  obtainₛ R,rLaw := ⟪v ∈ V | ∃ p q, kpair_sat_l(v,p,q) ∧ p ⊆ q⟫
  have law p q : Entry_d M p q R ↔ M.mem p C ∧ M.mem q C ∧ M.MemberSubset p q := by
    constructor
    · rintro ⟨v,pair,hv⟩
      obtain_dep ⟨vp,p',q',pair',sub⟩ := (rLaw v).mp hv
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair' pair
      obtain_dep ⟨u,uc,z,zc,key⟩ := (prod v).mp vp
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M key pair
      exact ⟨uc,zc,sub⟩
    · rintro ⟨pc,qc,sub⟩
      obtain_dep ⟨v,pair⟩ := pairs.total p q
      exact ⟨v,pair,(rLaw v).mpr ⟨(prod v).mpr ⟨p,pc,q,qc,pair⟩,p,q,pair,sub⟩⟩
  refine ⟨C,R,?_,law⟩
  intro p
  exact (hC p).trans ⟨And.right,fun h => ⟨h.1.1,h⟩⟩

theorem native_random_order (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (pos : NativeRandomPoset_d pairs w P C R) : Cond_order_d M C R C ∧
    M.mem P C ∧ ∀ p, M.mem p C → Entry_d M p P R := by
  have top : M.mem P C := (pos.1 P).mpr
    ⟨CantorMass.meas_open Z hw power (CantorMass.open_of_clopen (CantorMass.full hw P)),
      CantorMass.proper Z hw power⟩
  refine ⟨⟨fun p hp => (pos.2 p p).mpr ⟨hp,hp,fun _ h => h⟩,?_,?_⟩,
    top,fun p hp => (pos.2 p P).mpr ⟨hp,top,((pos.1 p).mp hp).1.1⟩⟩
  · intro p q r hp hq hr pq qr
    exact (pos.2 p r).mpr ⟨hp,hr,fun x hx => ((pos.2 q r).mp qr).2.2 x (((pos.2 p q).mp pq).2.2 x hx)⟩
  · intro p hp pc
    exact (KP.mem_irrefl_d kp C ((pos.2 p C).mp pc).2.1).elim

theorem native_random_nonempty (h : NativeRandomPoset_d pairs w P C R)
    (hw : M.IsOmega w) {q} (hq : M.mem q C) : ∃ x, M.mem x q := by
  apply Classical.byContradiction
  intro no
  apply ((h.1 q).mp hq).2
  refine ⟨((h.1 q).mp hq).1.1,?_⟩
  intro k hk
  obtain_dep ⟨U,err,empty⟩ := CantorMass.empty_error Z hw P k
  exact ⟨U,err.1,err.2,fun x hx => (no ⟨x,hx⟩).elim⟩

/-- The intersection of any two measurable representatives is
measurable, by two literal differences. -/
theorem native_random_meas_inter (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    {p q V : M.Domain} (hp : CantorMass.Meas_d pairs w P p)
    (hq : CantorMass.Meas_d pairs w P q)
    (inter : ∀ x, M.mem x V ↔ M.mem x p ∧ M.mem x q) :
    CantorMass.Meas_d pairs w P V := by
  obtainₛ Q,law := ⟪x ∈ p | x ∉ q⟫
  have mq := CantorMass.meas_diff Z hw power hp hq law
  apply CantorMass.meas_diff Z hw power hp mq
  intro x
  refine (inter x).trans (and_congr_right (fun xp => ?_))
  exact ⟨fun xq qQ => ((law x).mp qQ).2 xq,
    fun no => Classical.byContradiction (fun nx => no ((law x).mpr ⟨xp,nx⟩))⟩

variable (M : Structure.{u}) in
set_predicate RandomPiece_d / randomPiece_m (p n t Q) in M :=
  ⟪∀ x, x ∈ Q ↔ x ∈ p ∧ CantorMass.agree_sat_l(n,t,x)⟫

/-- The finite partition of a positive condition by any actual binary
level has a positive piece. The number of pieces is internally finite. -/
theorem native_random_positive_prefix (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (pos : NativeRandomPoset_d pairs w P C R) (hp : M.mem p C)
    (hn : M.mem n w) : ∃ q t, M.mem q C ∧ M.MemberSubset q p ∧
      M.MemberSubset t n ∧ ∀ x, M.mem x q → CantorMass.Agree_d M n t x := by
  classical
  have mp := ((pos.1 p).mp hp).1
  obtainₛ V,pV := ⟪𝒫(n)⟫
  obtainₛ Q,pQ := ⟪𝒫(p)⟫
  obtainₛ f,fn,read := ⟪t ∈ V ↦ q ∈ Q | randomPiece_sat_l(p,n,t,q)⟫ using pairs
  case total =>
    intro t ht
    obtainₛ q,law := ⟪x ∈ p | CantorMass.agree_sat_l(n,t,x)⟫
    exact ⟨q,law⟩
  case unique =>
    intro t ht q q' h h'
    exact Z.1.eq_of_same_members q q' (fun x => (h x).trans (h' x).symm)
  case bound =>
    intro t q ht h
    exact (pQ q).mpr (fun x hx => ((h x).mp hx).1)
  obtainₛ L,ran := ⟪ranₛ(f)⟫
  have size : M.CardinalLessOrEqual pairs L w := by
    obtain_dep ⟨k,kw,bound⟩ := CantorMass.small_words Z hw hn pV
    exact CantorMass.trans Z (small_range Z ((hw.isOrdinal kp).mem kw) bound fn.1 fn.2.1 ran)
      (CantorMass.inc Z ((hw.isOrdinal kp).transitive.memberSubset kw))
  apply Classical.byContradiction
  intro no
  apply ((pos.1 p).mp hp).2
  apply CantorMass.countable_union Z hw power size
  · intro q qL
    obtain_dep ⟨t,tq⟩ := (ran q).mp qL
    have tv := fn.input_mem_of_pairMember tq
    have piece := ((read t q).mp tq).2
    have sub : M.MemberSubset q p := fun x hx => ((piece x).mp hx).1
    obtain_dep ⟨U,tube⟩ := CantorMass.tube Z P n t
    have measU := CantorMass.meas_open Z hw power (CantorMass.open_of_clopen (CantorMass.clopen_tube hn tube))
    have qm := native_random_meas_inter Z hw power mp measU (fun x =>
      (piece x).trans (and_congr_right (fun xp =>
        ⟨fun h => (tube x).mpr ⟨mp.1 x xp,h⟩,fun h => ((tube x).mp h).2⟩)))
    exact Classical.byContradiction (fun non => no ⟨q,t,(pos.1 q).mpr ⟨qm,non⟩,sub,(pV t).mp tv,
      fun x hx => ((piece x).mp hx).2⟩)
  intro x xp
  obtain_dep ⟨t,_,tn,_,_,patch⟩ := CantorMass.decompose Z n x
  obtain_dep ⟨q,_,tq⟩ := fn.2.2 t ((pV t).mpr tn)
  exact ⟨q,(ran q).mpr ⟨t,tq⟩,(((read t q).mp tq).2 x).mpr ⟨xp,CantorMass.patch_on patch⟩⟩

variable (M : Structure.{u}) in
set_predicate RandomPrefixDecision_d / randomPrefixDecision_m (n q) in M :=
  ⟪∃ t, t ⊆ n ∧ ∀ x ∈ q, CantorMass.agree_sat_l(n,t,x)⟫

theorem native_random_prefix_dense (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (pos : NativeRandomPoset_d pairs w P C R)
    {G : M.Domain → Prop} (gen : Generic_d M C R C G) (hn : M.mem n w) :
    ∃ q t, G q ∧ M.MemberSubset t n ∧ ∀ x, M.mem x q → CantorMass.Agree_d M n t x := by
  let ρ := (Definable.nilEnv n).push n
  let φ : UnarySchema 1 := {code := closedₛ randomPrefixDecision_m (.bound 1) .newest}
  have read q : φ.denote ρ q ↔ RandomPrefixDecision_d M n q :=
    readₛ randomPrefixDecision_sat_l M (ρ.push q) (.bound 1) .newest
  suffices H : ∃ q, G q ∧ φ.denote ρ q from by
    obtain_dep ⟨q,gq,law⟩ := H
    obtain_dep ⟨t,tn,dec⟩ := (read q).mp law
    exact ⟨q,t,gq,tn,dec⟩
  apply Mathias.meet Z gen φ ρ
  intro p hp
  obtain_dep ⟨q,t,qc,sub,tn,dec⟩ := native_random_positive_prefix Z hw power pos hp hn
  exact ⟨q,qc,(pos.2 q p).mpr ⟨qc,hp,sub⟩,(read q).mpr ⟨t,tn,dec⟩⟩

#print axioms native_random_poset_exists
#print axioms native_random_order
#print axioms native_random_prefix_dense
end Formalizations.MeetingMADNegativeInner