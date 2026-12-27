import YesMetaZFC.Model.Forcing.Names.ActualValuation
import YesMetaZFC.Model.Forcing.Ground.CheckPool
import YesMetaZFC.Model.Forcing.Extension.Isomorphism

/-! Genuine internal name valuation on a closed support in a model
containing the accepted set. Uniqueness and the check law use internal
entry-minimality, never external well-foundedness. -/
namespace Formalizations.MeetingMADNegativeGlobal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel YesMetaZFC.Model.Forcing.Internal

universe u
variable {N : Structure.{u}} (Z : N.Models ZF)
local_alias "kp" => ZF.modelsKP Z

variable {H S R V F : N.Domain}

theorem actual_eval_member (edges : Nv_edges_d H S R)
    (ev : Wc_map_d S R V F) {t x : N.Domain} (tx : Rd_entry_d t x F) (y : N.Domain) :
    N.mem y x ↔ ∃ s, N.mem s S ∧ ∃ p, N.mem p H ∧
      Entry_d N s p t ∧ Rd_entry_d s y F := by
  refine ((ev.graph_l.2 t x tx).2.2 y).trans ⟨?_,?_⟩
  · rintro ⟨s,hs,st,sy⟩
    obtain ⟨_,_,p,hp,entry⟩ := (edges.read s t).mp st
    exact ⟨s,hs,p,hp,entry,sy⟩
  · rintro ⟨s,hs,p,hp,entry,sy⟩
    exact ⟨s,hs,(edges.read s t).mpr ⟨hs,(ev.function.bound_l tx).1,p,hp,entry⟩,sy⟩

variable (hE : Extensional N) in
set_predicate DiffEval_d / diffEval_m (T F G t) in N using hE :=
  ⟪t ∈ T ∧ ∃ x y, rd_entry0_sat_l(t,x,F) ∧ rd_entry0_sat_l(t,y,G) ∧
    ¬ Formula.satisfies_extensionalEq_iff_eq(x,y)⟫

include Z

/-- Closed supports agree wherever both contain the same name. This is
actual support-local uniqueness in an arbitrary ZF model. -/
theoremₛ actual_eval_support_agree {T R' V' G : N.Domain}
    (edges : Nv_edges_d H S R) (ev : Wc_map_d S R V F)
    (edges' : Nv_edges_d H T R') (ev' : Wc_map_d T R' V' G)
    (closed : ∀ t, N.mem t S → ∀ s p, Entry_d N s p t → N.mem s S)
    (closed' : ∀ t, N.mem t T → ∀ s p, Entry_d N s p t → N.mem s T)
    {t x y} (tx : Rd_entry_d t x F) (ty : Rd_entry_d t y G) : x=y := by
  apply Classical.byContradiction
  intro different
  obtainₛ D,law := ⟪t ∈ S | DiffEval_d(T,F,G,t)⟫
  have nonempty : ∃ t, N.mem t D :=
    ⟨t,(law t).mpr ⟨(ev.function.bound_l tx).1,(ev'.function.bound_l ty).1,x,y,tx,ty,different⟩⟩
  obtain_dep ⟨t,td,min⟩ := entry_min_l Z nonempty
  obtain_dep ⟨tS,tT,x,y,tx,ty,ne⟩ := (law t).mp td
  have agree s p (sp : Entry_d N s p t) {a b}
      (sa : Rd_entry_d s a F) (sb : Rd_entry_d s b G) : a=b := by
    apply Classical.byContradiction
    intro h
    exact min s p sp ((law s).mpr ⟨closed t tS s p sp,closed' t tT s p sp,a,b,sa,sb,h⟩)
  apply ne
  apply Z.1.eq_of_same_members
  intro a
  rw [actual_eval_member edges ev tx a,actual_eval_member edges' ev' ty a]
  constructor
  · rintro ⟨s,sS,p,pH,sp,sa⟩
    have sT := closed' t tT s p sp
    obtain_dep ⟨b,_,sb⟩ := ev'.function.2.1 s sT
    exact ⟨s,sT,p,pH,sp,(agree s p sp sa sb).symm ▸ sb⟩
  · rintro ⟨s,sT,p,pH,sp,sb⟩
    have sS := closed t tS s p sp
    obtain_dep ⟨b,_,sa⟩ := ev.function.2.1 s sS
    exact ⟨s,sS,p,pH,sp,(agree s p sp sa sb) ▸ sa⟩

variable (hE : Extensional N) in
set_predicate BadCheckEval_d / badCheckEval_m (F b t) in N using hE :=
  ⟪∃ a x, check_sat_l(b,a,t) ∧ rd_entry0_sat_l(t,x,F) ∧
    ¬ Formula.satisfies_extensionalEq_iff_eq(x,a)⟫

/-- Actual valuation of a check name for an accepted condition gives the
literal object. The support may be nonstandard internally. -/
theoremₛ actual_eval_check (edges : Nv_edges_d H S R)
    (ev : Wc_map_d S R V F)
    (closed : ∀ t, N.mem t S → ∀ s p, Entry_d N s p t → N.mem s S)
    {b a t x} (bh : N.mem b H) (check : Check_d N b a t)
    (tx : Rd_entry_d t x F) : x=a := by
  apply Classical.byContradiction
  intro different
  obtainₛ D,law := ⟪t ∈ S | BadCheckEval_d(F,b,t)⟫
  have nonempty : ∃ t, N.mem t D :=
    ⟨t,(law t).mpr ⟨(ev.function.bound_l tx).1,a,x,check,tx,different⟩⟩
  obtain_dep ⟨t,td,min⟩ := entry_min_l Z nonempty
  obtain_dep ⟨tS,a,x,ct,tx,ne⟩ := (law t).mp td
  apply ne
  apply Z.1.eq_of_same_members
  intro y
  rw [actual_eval_member edges ev tx y]
  constructor
  · rintro ⟨s,sS,p,pH,sp,sy⟩
    obtain_dep ⟨eq,c,ca,cs⟩ := (check_entry_l N Z.1 (check_ind_l N Z)
      (KP.exists_pair kp) ct s p).mp sp
    have same : y=c := by
      apply Classical.byContradiction
      intro h
      exact min s p sp ((law s).mpr ⟨sS,c,y,cs,sy,h⟩)
    exact same.symm ▸ ca
  · intro ya
    obtain_dep ⟨s,cs⟩ := check_child_l N ct ya
    have sp := (check_entry_l N Z.1 (check_ind_l N Z)
      (KP.exists_pair kp) ct s b).mpr ⟨rfl,y,ya,cs⟩
    have sS := closed t tS s b sp
    obtain_dep ⟨v,_,sv⟩ := ev.function.2.1 s sS
    have same : v=y := by
      apply Classical.byContradiction
      intro h
      exact min s b sp ((law s).mpr ⟨sS,y,v,cs,sv,h⟩)
    exact ⟨s,sS,b,bh,sp,same ▸ sv⟩

#print axioms actual_eval_support_agree
#print axioms actual_eval_check
end Formalizations.MeetingMADNegativeGlobal
