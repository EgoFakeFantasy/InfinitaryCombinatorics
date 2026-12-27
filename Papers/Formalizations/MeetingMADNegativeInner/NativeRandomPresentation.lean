import Formalizations.MeetingMADNegativeInner.NativeRandomPoset
import CantorClosed

/-! Identify the positive measurable representative order used by the
negative endpoint with the usual random forcing presentation: closed
positive representatives are dense, and its separative order is
literal inclusion modulo the actual fair-coin null ideal. -/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable {w P C R p q : M.Domain}

theorem native_random_compatible_iff (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (pos : NativeRandomPoset_d pairs w P C R)
    (hp : M.mem p C) (hq : M.mem q C) {V : M.Domain}
    (inter : ∀ x, M.mem x V ↔ M.mem x p ∧ M.mem x q) :
    (∃ r, M.mem r C ∧ Entry_d M r p R ∧ Entry_d M r q R) ↔
      ¬CantorMass.Null_d pairs w P V := by
  constructor
  · rintro ⟨r,rc,rp,rq⟩ nul
    exact ((pos.1 r).mp rc).2 (CantorMass.null_sub Z nul (fun x hx =>
      (inter x).mpr ⟨((pos.2 r p).mp rp).2.2 x hx,((pos.2 r q).mp rq).2.2 x hx⟩))
  intro nonnull
  have Vc := (pos.1 V).mpr ⟨native_random_meas_inter Z hw power
    ((pos.1 p).mp hp).1 ((pos.1 q).mp hq).1 inter,nonnull⟩
  exact ⟨V,Vc,(pos.2 V p).mpr ⟨Vc,hp,fun x hx => ((inter x).mp hx).1⟩,
    (pos.2 V q).mpr ⟨Vc,hq,fun x hx => ((inter x).mp hx).2⟩⟩

theorem native_random_separative_order (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (pos : NativeRandomPoset_d pairs w P C R) (hp : M.mem p C) (hq : M.mem q C) :
    (∀ r, M.mem r C → Entry_d M r p R →
      ∃ s, M.mem s C ∧ Entry_d M s r R ∧ Entry_d M s q R) ↔
      CantorMass.Almost_d pairs w P p q := by
  obtainₛ D,law := ⟪x ∈ p | x ∉ q⟫
  have null := CantorMass.almost_null Z (w:=w) ((pos.1 p).mp hp).1.1 law
  constructor
  · intro H
    apply null.mpr
    apply Classical.byContradiction
    intro non
    have dc := (pos.1 D).mpr ⟨CantorMass.meas_diff Z hw power
      ((pos.1 p).mp hp).1 ((pos.1 q).mp hq).1 law,non⟩
    obtain_dep ⟨s,sc,sd,sq⟩ := H D dc ((pos.2 D p).mpr ⟨dc,hp,fun x hx => ((law x).mp hx).1⟩)
    obtain_dep ⟨x,xs⟩ := native_random_nonempty Z pos hw sc
    exact ((law x).mp (((pos.2 s D).mp sd).2.2 x xs)).2 (((pos.2 s q).mp sq).2.2 x xs)
  intro le r rc rp
  have dn := null.mp le
  obtainₛ V,inter := ⟪x ∈ r | x ∈ q⟫
  apply (native_random_compatible_iff Z hw power pos rc hq inter).mpr
  intro vn
  obtain_dep ⟨o,empty,_⟩ := hw.1.1
  obtainₛ I,iLaw := ⟪{V,D}⟫
  obtainₛ I₀,i₀Law := ⟪{V,V}⟫
  have fin₀ := ZF.finite_insert_l pairs zf hw (ZF.finite_empty_l pairs zf hw empty)
    (a:=V) (Y:=I₀) (fun x => (i₀Law x).trans ⟨fun h => .inr (h.elim id id),fun h =>
      .inl (h.resolve_left (empty x))⟩)
  have fin := ZF.finite_insert_l pairs zf hw fin₀
    (a:=D) (Y:=I) (fun x => (iLaw x).trans (or_congr
      ((i₀Law x).trans ⟨fun h => h.elim id id,Or.inl⟩).symm Iff.rfl))
  obtain_dep ⟨k,kw,cap⟩ := fin
  have size := CantorMass.trans Z cap (CantorMass.inc Z ((hw.isOrdinal kp).transitive.memberSubset kw))
  apply ((pos.1 r).mp rc).2
  apply CantorMass.countable_union Z hw power size
  · intro x hx
    rcases (iLaw x).mp hx with eq | eq
    · exact eq.symm ▸ vn
    · exact eq.symm ▸ dn
  intro x xr
  by_cases xq : M.mem x q
  · exact ⟨V,(iLaw V).mpr (.inl rfl),(inter x).mpr ⟨xr,xq⟩⟩
  · exact ⟨D,(iLaw D).mpr (.inr rfl),(law x).mpr ⟨((pos.2 r p).mp rp).2.2 x xr,xq⟩⟩

/-- Positive closed (hence Borel) conditions are dense in the
positive measurable representative order. -/
theorem native_random_closed_dense (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (pos : NativeRandomPoset_d pairs w P C R) (hp : M.mem p C) :
    ∃ q, M.mem q C ∧ Entry_d M q p R ∧ CantorMass.Closed_d M w P q := by
  classical
  obtain ⟨pm,pn⟩ := (pos.1 p).mp hp
  have bad : ∃ k, M.mem k w ∧ ¬CantorMass.Bound_d pairs w P k p := by
    apply Classical.byContradiction
    intro no
    apply pn
    apply (CantorMass.null_iff_bound Z hw power pm.1).mpr
    intro k hk
    exact Classical.byContradiction (fun h => no ⟨k,hk,h⟩)
  obtain_dep ⟨k,hk,no⟩ := bad
  obtain_dep ⟨U,V,err,cl,out⟩ := pm.2 k hk
  obtainₛ q,law := ⟪x ∈ V | x ∉ U⟫
  have qm := CantorMass.meas_diff Z hw power
    (CantorMass.meas_open Z hw power (CantorMass.open_of_clopen cl))
    (CantorMass.meas_open Z hw power err.1) law
  have qp : M.MemberSubset q p := fun x hx =>
    (out x ((law x).mp hx).2).mpr ((law x).mp hx).1
  have qn : ¬CantorMass.Null_d pairs w P q := by
    intro nul
    apply no
    intro i iw
    obtain_dep ⟨L,lop,llight,cover⟩ := nul.2 i iw
    refine ⟨L,U,⟨lop,llight⟩,err,?_⟩
    intro x xp nx
    exact Classical.byContradiction (fun xu => nx (cover x ((law x).mpr ⟨(out x xu).mp xp,xu⟩)))
  have qc := (pos.1 q).mpr ⟨qm,qn⟩
  refine ⟨q,qc,(pos.2 q p).mpr ⟨qc,hp,qp⟩,qm.1,?_⟩
  intro x xp nx
  by_cases xu : M.mem x U
  · obtain_dep ⟨m,mw,inside⟩ := err.1.2 x xu
    exact ⟨m,mw,fun y yp h yq => ((law y).mp yq).2 (inside y yp h)⟩
  have xv : ¬M.mem x V := fun h => nx ((law x).mpr ⟨h,xu⟩)
  obtain_dep ⟨m,mw,dec⟩ := cl.2
  exact ⟨m,mw,fun y yp h yq => xv (dec y ((law y).mp yq).1 x xp (CantorMass.flip h))⟩

#print axioms native_random_compatible_iff
#print axioms native_random_separative_order
#print axioms native_random_closed_dense
end Formalizations.MeetingMADNegativeInner