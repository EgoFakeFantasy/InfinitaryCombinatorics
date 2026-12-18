import SlalomCodes
import YesMetaZFC.Model.Forcing.Ground.TreeShift
import YesMetaZFC.Model.Forcing.Ground.CheckPool

/-! Transport of the budgets and individual finite rows along a membership embedding with full images. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Narrow
variable {w θ U Q O I z d l h g c κ A L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f t P W γ δ α : M.Domain}

section
variable {N : Structure.{u}} (C : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (all : ∀ a y, N.mem y (e a) ↔ ∃ t, M.mem t a ∧ e t = y)
include Z C inj all

theorem image_positive (pos : Positive_d pairs w h) :
    Positive_d (pairing C) (e w) (e h) := by
  refine ⟨image_function_l e inj all pos.1,?_⟩
  intro p q pq
  obtain_dep ⟨i,k,ik,_,rfl⟩ := image_entry_pull_l kp C.1 e inj all pq
  obtain_dep ⟨z,hz⟩ := pos.2 i k ik
  exact ⟨e z,(image_member_l e inj all).mpr hz⟩

theorem image_budget (bud : Budget_d pairs w h) :
    Budget_d (pairing C) (e w) (e h) := by
  have mem {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj all
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) C.1
  refine ⟨image_positive Z C e inj all bud.1,?_⟩
  intro v hv
  obtain ⟨m,hm,rfl⟩ := (all w v).mp hv
  obtain_dep ⟨t,ht,late⟩ := bud.2 m hm
  refine ⟨e t,mem.mpr ht,?_⟩
  intro u hu tu
  obtain ⟨i,hi,rfl⟩ := (all w u).mp hu
  obtain_dep ⟨b,hb,ib,mb⟩ := late i hi (fun it => tu (mem.mpr it))
  exact ⟨e b,mem.mpr hb,(edge _ _ _).mp ib,mem.mpr mb⟩

theorem image_room (room : Room pairs u h) :
    Room (pairing C) (e u) (e h) := by
  intro p q d pq pd
  obtain_dep ⟨i,k,ik,rfl,rfl⟩ := image_entry_pull_l kp C.1 e inj all pq
  obtain_dep ⟨j,r,jr,ji,rfl⟩ := image_entry_pull_l kp C.1 e inj all pd
  obtain_dep ⟨P,prod,f,hf⟩ := room i k r ik (inj ji ▸ jr)
  exact ⟨e P,image_product_l e inj all prod,e f,image_injection_l e inj all hf⟩

theorem image_fits (fit : Fits_d pairs w a u s) :
    Fits_d (pairing C) (e w) (e a) (e u) (e s) := by
  have mem {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj all
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) C.1
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := (all s p).mp hp
    obtain_dep ⟨i,x,ix⟩ := fit.1.1 q hq
    exact ⟨e i,e x,image_kpair_l e all ix⟩
  · intro p q pq
    obtain_dep ⟨i,x,ix,rfl,rfl⟩ := image_entry_pull_l kp C.1 e inj all pq
    obtain ⟨hi,hx⟩ := fit.1.2 i x ix
    exact ⟨mem.mpr hi,mem.mpr hx⟩
  intro p q d pq pd
  obtain_dep ⟨i,k,ik,rfl,rfl⟩ := image_entry_pull_l kp C.1 e inj all pq
  obtain_dep ⟨j,m,jm,ji,rfl⟩ := image_entry_pull_l kp C.1 e inj all pd
  obtain_dep ⟨t,fn,hit⟩ := fit.2 i k m ik (inj ji ▸ jm)
  refine ⟨e t,image_function_l e inj all fn,?_⟩
  intro v iv
  obtain_dep ⟨y,x,yx,yi,rfl⟩ := image_entry_pull_l kp C.1 e inj all iv
  obtain_dep ⟨l,lx⟩ := hit x (inj yi ▸ yx)
  exact ⟨e l,(edge _ _ _).mp lx⟩

/-- Every word over an old finite alphabet of old natural length
pulls back. Only the individual words are pulled back, never a
countable sequence of them. -/
theorem image_bound (hw : M.IsOmega w) (nat : N.IsOmega (e w))
    (fu : Positive_d pairs w u) (h : Bound_d pairs a u E i d) :
    Bound_d (pairing C) (e a) (e u) (e E) (e i) (e d) := by
  have mem {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj all
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) C.1
  obtain_dep ⟨z,hz⟩ := h.1
  refine ⟨⟨e z,mem.mpr hz⟩,?_⟩
  intro q r iq ir T fT
  obtain_dep ⟨j,k,jk,ji,rfl⟩ := image_entry_pull_l kp C.1 e inj all iq
  obtain_dep ⟨l,m,lm,li,rfl⟩ := image_entry_pull_l kp C.1 e inj all ir
  have hk := fu.1.output_mem_of_pairMember jk
  obtain_dep ⟨p,t,_,ft,pk,rfl⟩ :=
    image_finite_function_pull_l zf (ZFC.models_zf_l C) e inj all hw nat (mem.mpr hk) fT
  obtain_dep ⟨y,hy,ty⟩ := h.2 k m (inj ji ▸ jk) (inj li ▸ lm) t (inj pk ▸ ft)
  exact ⟨e y,mem.mpr hy,(edge _ _ _).mp ty⟩
end

end Narrow

end InfinitaryCombinatorics.CountableSupport
