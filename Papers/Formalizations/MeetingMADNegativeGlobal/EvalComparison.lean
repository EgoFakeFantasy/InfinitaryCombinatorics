import Formalizations.MeetingMADNegativeGlobal.AcceptedEq

/-! Compare an actual terminal valuation graph to the original generic
quotient on a bounded support, by internal entry-minimality in the
terminal model. This works for arbitrary (including nonstandard) ZF
models, not only externally well-founded models. -/
namespace Formalizations.MeetingMADNegativeGlobal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel YesMetaZFC.Model.Forcing.Internal

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (ZM : M.Models ZF) (ZN : N.Models ZF)
local_alias "kp" => ZF.modelsKP ZM
variable {B R z S : M.Domain} (O : Cond_order_d M B R z)
variable {G : M.Domain → Prop} (gen : Generic_d M B R z G)
variable (e : M.Domain → N.Domain) (ei : Function.Injective e)
variable (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
variable {H : N.Domain} (hits : ∀ p, G p ↔ N.mem (e p) H)
variable (hH : N.MemberSubset H (e B))
variable (supp : Supp_d M B S)
variable {A V F : N.Domain}
variable (edges : Nv_edges_d H (e S) A) (ev : Wc_map_d (e S) A V F)

include ZM ZN ei ef hits hH supp edges ev in
theorem eval_mem_pull {t : M.Domain} (ht : M.mem t S)
    {x : N.Domain} (tx : Rd_entry_d (e t) x F) (y : N.Domain) :
    N.mem y x ↔ ∃ s p, Entry_d M s p t ∧ G p ∧ Rd_entry_d (e s) y F := by
  have edge := image_entry_iff_l e ei ef (KP.exists_pair kp) ZN.1
  refine (actual_eval_member edges ev tx y).trans ⟨?_,?_⟩
  · rintro ⟨s,sS,p,pH,sp,sy⟩
    obtain ⟨s₀,sS₀,rfl⟩ := (ef S s).mp sS
    obtain ⟨p₀,pB,rfl⟩ := (ef B p).mp (hH p pH)
    exact ⟨s₀,p₀,(edge s₀ p₀ t).mpr sp,(hits p₀).mpr pH,sy⟩
  · rintro ⟨s,p,sp,pG,sy⟩
    exact ⟨e s,(image_member_l e ei ef).mpr (supp_entry_l M supp ht sp).1,
      e p,(hits p).mp pG,(edge s p t).mp sp,sy⟩

variable (hE : Extensional N) in
set_predicate BadAcceptedPair_d / badAcceptedPair_m (S F E H s) in N using hE :=
  ⟪∃ t ∈ S, ∃ x y, rd_entry0_sat_l(s,x,F) ∧ rd_entry0_sat_l(t,y,F) ∧
    ¬ (AcceptedEq_d(E,H,s,t) ↔ Formula.satisfies_extensionalEq_iff_eq(x,y))⟫

include ZN ei ef gen O hits hH supp edges ev

/-- The native valuation graph and the actual original generic quotient
have exactly the same equality kernel on a literal name support. -/
theoremₛ eval_quotient_eq {s t : M.Domain} (hs : M.mem s S) (ht : M.mem t S)
    {a b : (extension_l M ZM B R z G).Domain}
    (sa : Qval_d M B R z G s a) (tb : Qval_d M B R z G t b)
    {x y : N.Domain} (sx : Rd_entry_d (e s) x F) (ty : Rd_entry_d (e t) y F) :
    a=b ↔ x=y := by
  obtain_dep ⟨E,book⟩ := equality_book_exists ZM B R z S
  have readEq (u v : M.Domain) (uS : M.mem u S) (vS : M.mem v S)
      {a b : (extension_l M ZM B R z G).Domain}
      (ua : Qval_d M B R z G u a) (vb : Qval_d M B R z G v b) :
      AcceptedEq_d N (e E) H (e u) (e v) ↔ a=b :=
    accepted_eq_read ZM ZN O gen e ei ef hits hH book uS vS ua vb
  apply Classical.byContradiction
  intro bad
  let iS := e S
  let iE := e E
  obtainₛ D,law := ⟪s ∈ iS | BadAcceptedPair_d(iS,F,iE,H,s)⟫
  have hBad : ∃ s', N.mem s' D := ⟨e s,(law (e s)).mpr
    ⟨(image_member_l e ei ef).mpr hs,e t,(image_member_l e ei ef).mpr ht,x,y,sx,ty,
      fun h => bad ((readEq s t hs ht sa tb).symm.trans h)⟩⟩
  obtain_dep ⟨s',sd,min⟩ := entry_min_l ZN hBad
  obtain_dep ⟨sImage,t',tImage,x,y,sx,ty,fail⟩ := (law s').mp sd
  obtain ⟨s,hs0,rfl⟩ := (ef S s').mp sImage
  obtain ⟨t,ht0,rfl⟩ := (ef S t').mp tImage
  obtain_dep ⟨a,sa⟩ := name_value_l (R := R) (z := z) (U := G) (show Name_d M B s from ⟨S,hs0,supp⟩)
  obtain_dep ⟨b,tb⟩ := name_value_l (R := R) (z := z) (U := G) (show Name_d M B t from ⟨S,ht0,supp⟩)
  have entry := image_entry_iff_l e ei ef (KP.exists_pair kp) ZN.1
  have child (u p v : M.Domain) (up : Entry_d M u p s)
      (uS : M.mem u S) (vS : M.mem v S)
      {a b : (extension_l M ZM B R z G).Domain}
      (ua : Qval_d M B R z G u a) (vb : Qval_d M B R z G v b)
      {x y : N.Domain} (ux : Rd_entry_d (e u) x F) (vy : Rd_entry_d (e v) y F) :
      a=b ↔ x=y := by
    have good : AcceptedEq_d N (e E) H (e u) (e v) ↔ x=y := by
      apply Classical.byContradiction
      intro failed
      exact min (e u) (e p) ((entry u p s).mp up) ((law (e u)).mpr
        ⟨(image_member_l e ei ef).mpr uS,e v,(image_member_l e ei ef).mpr vS,x,y,ux,vy,failed⟩)
    exact (readEq u v uS vS ua vb).symm.trans good
  have qs (u : M.Domain) (uS : M.mem u S) :
      ∃ a, Qval_d M B R z G u a :=
    name_value_l (R := R) (z := z) (U := G) (show Name_d M B u from ⟨S,uS,supp⟩)
  have vs (u : M.Domain) (uS : M.mem u S) :
      ∃ x, Rd_entry_d (e u) x F := by
    obtain_dep ⟨x,_,ux⟩ := ev.function.2.1 (e u) ((image_member_l e ei ef).mpr uS)
    exact ⟨x,ux⟩
  apply fail
  refine (readEq s t hs0 ht0 sa tb).trans ⟨?_,?_⟩
  · intro eq
    apply ZN.1.eq_of_same_members
    intro w
    rw [eval_mem_pull ZM ZN e ei ef hits hH supp edges ev hs0 sx w,
      eval_mem_pull ZM ZN e ei ef hits hH supp edges ev ht0 ty w]
    constructor
    · rintro ⟨u,p,up,pG,uw⟩
      have uS := (supp_entry_l M supp hs0 up).1
      obtain_dep ⟨c,uc⟩ := qs u uS
      have ct := eq ▸ (qval_mem_l O ZM gen sa).mpr ⟨u,p,up,pG,uc⟩
      obtain_dep ⟨v,q,vq,qG,vc⟩ := (qval_mem_l O ZM gen tb).mp ct
      have vS := (supp_entry_l M supp ht0 vq).1
      obtain_dep ⟨w',vw'⟩ := vs v vS
      have same := (child u p v up uS vS uc vc uw vw').mp rfl
      exact ⟨v,q,vq,qG,same.symm ▸ vw'⟩
    · rintro ⟨v,q,vq,qG,vw⟩
      have vS := (supp_entry_l M supp ht0 vq).1
      obtain_dep ⟨c,vc⟩ := qs v vS
      have cs := eq.symm ▸ (qval_mem_l O ZM gen tb).mpr ⟨v,q,vq,qG,vc⟩
      obtain_dep ⟨u,p,up,pG,uc⟩ := (qval_mem_l O ZM gen sa).mp cs
      have uS := (supp_entry_l M supp hs0 up).1
      obtain_dep ⟨w',uw'⟩ := vs u uS
      have same := (child u p v up uS vS uc vc uw' vw).mp rfl
      exact ⟨u,p,up,pG,same ▸ uw'⟩
  · intro eq
    apply (extension_ext_l O ZM gen).eq_of_same_members
    intro c
    constructor
    · intro ca
      obtain_dep ⟨u,p,up,pG,uc⟩ := (qval_mem_l O ZM gen sa).mp ca
      have uS := (supp_entry_l M supp hs0 up).1
      obtain_dep ⟨w,uw⟩ := vs u uS
      have wx := (eval_mem_pull ZM ZN e ei ef hits hH supp edges ev hs0 sx w).mpr ⟨u,p,up,pG,uw⟩
      obtain_dep ⟨v,q,vq,qG,vw⟩ := (eval_mem_pull ZM ZN e ei ef hits hH supp edges ev ht0 ty w).mp
        (eq ▸ wx)
      have vS := (supp_entry_l M supp ht0 vq).1
      obtain_dep ⟨c',vc⟩ := qs v vS
      have same := (child u p v up uS vS uc vc uw vw).mpr rfl
      exact (qval_mem_l O ZM gen tb).mpr ⟨v,q,vq,qG,same.symm ▸ vc⟩
    · intro cb
      obtain_dep ⟨v,q,vq,qG,vc⟩ := (qval_mem_l O ZM gen tb).mp cb
      have vS := (supp_entry_l M supp ht0 vq).1
      obtain_dep ⟨w,vw⟩ := vs v vS
      have wy := (eval_mem_pull ZM ZN e ei ef hits hH supp edges ev ht0 ty w).mpr ⟨v,q,vq,qG,vw⟩
      obtain_dep ⟨u,p,up,pG,uw⟩ := (eval_mem_pull ZM ZN e ei ef hits hH supp edges ev hs0 sx w).mp
        (eq.symm ▸ wy)
      have uS := (supp_entry_l M supp hs0 up).1
      obtain_dep ⟨c',uc⟩ := qs u uS
      have same := (child u p v up uS vS uc vc uw vw).mpr rfl
      exact (qval_mem_l O ZM gen sa).mpr ⟨u,p,up,pG,same ▸ uc⟩

#print axioms eval_quotient_eq
end Formalizations.MeetingMADNegativeGlobal
