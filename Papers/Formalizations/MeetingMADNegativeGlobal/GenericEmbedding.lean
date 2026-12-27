import Formalizations.MeetingMADNegativeGlobal.EvalComparison
import YesMetaZFC.Model.Forcing.Ground.NameComparison
import YesMetaZFC.Model.Forcing.Extension.GenericSet

/-! Full embedding of an actual generic extension into a ZF background
containing the same accepted set. The proof works even if the ground
and background models have nonstandard omegas and are externally
ill-founded. All support recursions/minimal counterexamples are internal. -/
namespace Formalizations.MeetingMADNegativeGlobal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel YesMetaZFC.Model.Forcing.Internal

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (ZM : M.Models ZF) (ZN : N.Models ZF)
local_alias "kp" => ZF.modelsKP ZM
variable {B R z : M.Domain} (O : Cond_order_d M B R z)
variable {G : M.Domain → Prop} (gen : Generic_d M B R z G)
variable (e : M.Domain → N.Domain) (ei : Function.Injective e)
variable (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
variable {H : N.Domain} (hits : ∀ p, G p ↔ N.mem (e p) H)
variable (hH : N.MemberSubset H (e B))

/-- Evaluation on any actual name support in the image of the ground. -/
def NativeNameValue (B : M.Domain) (e : M.Domain → N.Domain) (H : N.Domain)
    (t : M.Domain) (x : N.Domain) : Prop :=
  ∃ S, Supp_d M B S ∧ M.mem t S ∧ Nv_value_d H (e S) (e t) x

include ZM ZN ei ef in
theorem image_support_closed {S : M.Domain} (supp : Supp_d M B S) :
    ∀ t, N.mem t (e S) → ∀ s p, Entry_d N s p t → N.mem s (e S) :=
  fun t ht s p sp => (supp_entry_l N ((image_supp_l kp ZN.1 e ei ef).mp supp) ht sp).1

include ZN ei ef in
theorem native_name_value_exists {t : M.Domain} (nt : Name_d M B t) :
    ∃ x, NativeNameValue B e H t x := by
  obtain ⟨S,ht,supp⟩ := nt
  obtain ⟨A,V,F,edges,ev⟩ := nv_eval_exists_l ZN H (e S)
  have tS := (image_member_l e ei ef).mpr ht
  obtain ⟨x,_,tx⟩ := ev.function.2.1 (e t) tS
  exact ⟨x,S,supp,ht,tS,A,V,F,edges,ev,tx⟩

include ZM ZN ei ef in
theorem native_name_value_unique {t : M.Domain} {x y : N.Domain}
    (tx : NativeNameValue B e H t x) (ty : NativeNameValue B e H t y) : x=y := by
  obtain ⟨S,supp,ht,_,A,V,F,edges,ev,tx⟩ := tx
  obtain ⟨T,supp',ht',_,A',V',F',edges',ev',ty⟩ := ty
  exact actual_eval_support_agree ZN edges ev edges' ev'
    (image_support_closed ZM ZN e ei ef supp)
    (image_support_closed ZM ZN e ei ef supp') tx ty

include ZN O gen ei ef hits hH in
theorem native_values_eq {t s : M.Domain} {x y : N.Domain}
    {a b : (extension_l M ZM B R z G).Domain}
    (ta : Qval_d M B R z G t a) (sb : Qval_d M B R z G s b)
    (tx : NativeNameValue B e H t x) (sy : NativeNameValue B e H s y) :
    a=b ↔ x=y := by
  obtain ⟨S,ht,hs,supp⟩ := name_support_l M (KP.exists_pair kp) (KP.exists_union kp)
    (qval_name_l ta) (qval_name_l sb)
  obtain ⟨A,V,F,edges,ev⟩ := nv_eval_exists_l ZN H (e S)
  have tS := (image_member_l e ei ef).mpr ht
  have sS := (image_member_l e ei ef).mpr hs
  obtain ⟨x',_,tx'⟩ := ev.function.2.1 (e t) tS
  obtain ⟨y',_,sy'⟩ := ev.function.2.1 (e s) sS
  have xx := native_name_value_unique ZM ZN e ei ef tx
    (show NativeNameValue B e H t x' from ⟨S,supp,ht,tS,A,V,F,edges,ev,tx'⟩)
  have yy := native_name_value_unique ZM ZN e ei ef sy
    (show NativeNameValue B e H s y' from ⟨S,supp,hs,sS,A,V,F,edges,ev,sy'⟩)
  exact (eval_quotient_eq ZM ZN O gen e ei ef hits hH supp edges ev ht hs ta sb tx' sy').trans
    ⟨fun h => xx.trans (h.trans yy.symm),fun h => xx.symm.trans (h.trans yy)⟩

include ZM ZN ei ef hits in
theorem native_value_check {p a t : M.Domain} {x : N.Domain}
    (pG : G p) (check : Check_d M p a t)
    (tx : NativeNameValue B e H t x) : x=e a := by
  obtain ⟨S,supp,_,_,A,V,F,edges,ev,tx⟩ := tx
  exact actual_eval_check ZN edges ev (image_support_closed ZM ZN e ei ef supp)
    ((hits p).mp pG) (image_check_l e ei ef kp ZN.1 check) tx

include ZN O gen ei ef hits hH in
theorem generic_full_embedding :
    ∃ f : (extension_l M ZM B R z G).Domain → N.Domain,
      Function.Injective f ∧
      (∀ a y, N.mem y (f a) ↔ ∃ c, (extension_l M ZM B R z G).mem c a ∧ f c=y) ∧
      (∀ a x, Gval_d M B R z G a x → f x=e a) := by
  let L := extension_l M ZM B R z G
  have total (a : L.Domain) : ∃ x, ∃ t, Qval_d M B R z G t a ∧ NativeNameValue B e H t x := by
    obtain ⟨t,nt,ta⟩ := value_name_l a
    obtain ⟨x,tx⟩ := native_name_value_exists ZN e ei ef nt
    exact ⟨x,t,ta,tx⟩
  obtain ⟨f,vals⟩ := Classical.axiomOfChoice total
  have keep (t : M.Domain) (a : L.Domain) (x : N.Domain)
      (ta : Qval_d M B R z G t a) (tx : NativeNameValue B e H t x) : f a=x := by
    obtain ⟨s,sa,sf⟩ := vals a
    exact (native_values_eq ZM ZN O gen e ei ef hits hH sa ta sf tx).mp rfl
  have inj : Function.Injective f := by
    intro a b eq
    obtain ⟨t,ta,tf⟩ := vals a
    obtain ⟨s,sb,sf⟩ := vals b
    exact (native_values_eq ZM ZN O gen e ei ef hits hH ta sb tf sf).mpr eq
  refine ⟨f,inj,?_ ,?_⟩
  · intro a y
    obtain ⟨t,ta,S,supp,ht,_,A,V,F,edges,ev,tf⟩ := vals a
    rw [eval_mem_pull ZM ZN e ei ef hits hH supp edges ev ht tf y]
    constructor
    · rintro ⟨u,p,up,pG,uy⟩
      have uS := (supp_entry_l M supp ht up).1
      obtain ⟨c,uc⟩ := name_value_l (R := R) (z := z) (U := G) (show Name_d M B u from ⟨S,uS,supp⟩)
      have stored : NativeNameValue B e H u y :=
        ⟨S,supp,uS,(image_member_l e ei ef).mpr uS,A,V,F,edges,ev,uy⟩
      exact ⟨c,(qval_mem_l O ZM gen ta).mpr ⟨u,p,up,pG,uc⟩,keep u c y uc stored⟩
    · rintro ⟨c,ca,rfl⟩
      obtain ⟨u,p,up,pG,uc⟩ := (qval_mem_l O ZM gen ta).mp ca
      have uS := (supp_entry_l M supp ht up).1
      obtain ⟨w,_,uw⟩ := ev.function.2.1 (e u) ((image_member_l e ei ef).mpr uS)
      have stored : NativeNameValue B e H u w :=
        ⟨S,supp,uS,(image_member_l e ei ef).mpr uS,A,V,F,edges,ev,uw⟩
      exact ⟨u,p,up,pG,(keep u c w uc stored).symm ▸ uw⟩
  · intro a x gv
    obtain ⟨p,t,pG,check,tx⟩ := gv
    obtain ⟨y,ty⟩ := native_name_value_exists ZN e ei ef (qval_name_l tx)
    exact (keep t x y tx ty).trans (native_value_check ZM ZN e ei ef hits pG check ty)

/-- The actual accepted subset is also preserved. This follows from
the full membership and check-commuting diagram, not standardness
or any external identification of the two models. -/
theorem accepted_set_image (ZN : N.Models ZF)
    {f : (extension_l M ZM B R z G).Domain → N.Domain}
    (full : ∀ a y, N.mem y (f a) ↔ ∃ c, (extension_l M ZM B R z G).mem c a ∧ f c=y)
    (comm : ∀ a x, Gval_d M B R z G a x → f x=e a)
    (j : M.Domain → (extension_l M ZM B R z G).Domain)
    (ground : ∀ p, Gval_d M B R z G p (j p))
    {h : (extension_l M ZM B R z G).Domain}
    (actual : ∀ q, (extension_l M ZM B R z G).mem q h ↔ ∃ p, G p ∧ j p=q)
    (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (hits : ∀ p, G p ↔ N.mem (e p) H)
    (hH : N.MemberSubset H (e B)) :
    f h = H := by
  apply ZN.1.eq_of_same_members
  intro y
  rw [full h y]
  constructor
  · rintro ⟨c,ch,rfl⟩
    obtain ⟨p,pG,rfl⟩ := (actual c).mp ch
    exact (comm p (j p) (ground p)).symm ▸ (hits p).mp pG
  · intro hy
    obtain ⟨p,_,rfl⟩ := (ef B y).mp (hH y hy)
    exact ⟨j p,(actual (j p)).mpr ⟨p,(hits p).mpr hy,rfl⟩,comm p (j p) (ground p)⟩

#print axioms generic_full_embedding
#print axioms accepted_set_image
end Formalizations.MeetingMADNegativeGlobal
