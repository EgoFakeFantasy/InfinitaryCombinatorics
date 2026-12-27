import Formalizations.MeetingMADNegativeInner.DiamondGround
import YesMetaZFC.Model.Forcing.Ground.Regularity
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTrace

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel YesMetaZFC.Model.Forcing.Internal

namespace Formalizations.MeetingMADNegativeInner

noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

/-- The actual Jensen recursion certificate is Σ₁ and hence moves along a
full transitive embedding. This proof works for non-well-founded models. -/
theorem jh_value_image (ZM : M.Models ZF) (ZN : N.Models ZF)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    {a X : M.Domain} (h : Jh_value_d a X) :
    Jh_value_d (e a) (e X) := by
  let KM := ZF.models_kpi_l ZM
  let KN := ZF.models_kpi_l ZN
  obtain ⟨A,empty⟩ := KP.exists_empty (ZF.modelsKP ZM)
  obtain ⟨Y,hY⟩ := ja_value_exists_l KM A a
  have eq : X = Y := jh_value_unique_l KM h (ja_empty_l KM empty hY)
  have empty' : ∀ y, ¬ N.mem y (e A) := by
    intro y hy
    obtain ⟨x,hx,_⟩ := (full A y).mp hy
    exact empty x hx
  have hj := Ja_value_d.image_l e inj full hY
  exact eq.symm ▸ ja_empty_l KN empty' hj
/-- Every constructible object in the outer model is an image of a
constructible object if ordinal objects are all in the image. -/
theorem constructible_image_iff (ZM : M.Models ZF) (ZN : N.Models ZF)
    (e : M.Domain → N.Domain) (im : Im_d (N := M) (M := N) e)
    (y : N.Domain) :
    L_d y ↔ ∃ x, L_d x ∧ e x = y := by
  let KM := ZF.models_kpi_l ZM
  let KN := ZF.models_kpi_l ZN
  have ord {a : M.Domain} : M.IsOrdinal a ↔ N.IsOrdinal (e a) :=
    KP.kp_ord_image_l (ZF.modelsKP ZM) (ZF.modelsKP ZN) e im.inj im.full
  constructor
  · rintro ⟨a,Y,⟨oa,hY⟩,hy⟩
    obtain ⟨b, rfl⟩ := im.ord a oa
    obtain ⟨X,hX⟩ := jh_value_exists_l KM b
    have eq := jh_value_unique_l KN hY (jh_value_image ZM ZN e im.inj im.full hX)
    subst Y
    obtain ⟨x,hx,he⟩ := (im.full X y).mp hy
    exact ⟨x,⟨b,X,⟨ord.mpr oa,hX⟩,hx⟩,he⟩
  · rintro ⟨x,⟨a,X,⟨oa,hX⟩,hx⟩,rfl⟩
    exact ⟨e a,e X,⟨ord.mp oa,jh_value_image ZM ZN e im.inj im.full hX⟩,im.mem_l.mpr hx⟩

/-- The actual constructible structures are genuinely membership-isomorphic
under any full transitive embedding which covers all ordinal objects. -/
theorem constructible_iso (ZM : M.Models ZF) (ZN : N.Models ZF)
    (e : M.Domain → N.Domain) (im : Im_d (N := M) (M := N) e) :
    ∃ f : (l_model_l (ZF.models_kpi_l ZM)).Domain →
      (l_model_l (ZF.models_kpi_l ZN)).Domain,
      Function.Bijective f ∧
      ∀ x y, (l_model_l (ZF.models_kpi_l ZM)).mem x y ↔
        (l_model_l (ZF.models_kpi_l ZN)).mem (f x) (f y) := by
  let f : (l_model_l (ZF.models_kpi_l ZM)).Domain →
      (l_model_l (ZF.models_kpi_l ZN)).Domain :=
    fun x => ⟨e x.val, (constructible_image_iff ZM ZN e im _).mpr ⟨x.val,x.property,rfl⟩⟩
  exact ⟨f,⟨fun x y he => Subtype.ext (im.inj (congrArg Subtype.val he)), fun y => by
    obtain ⟨x,hx,eq⟩ := (constructible_image_iff ZM ZN e im y.val).mp y.property
    exact ⟨⟨x,hx⟩,Subtype.ext eq⟩⟩,fun _ _ => im.mem_l.symm⟩

#print axioms jh_value_image
#print axioms constructible_image_iff
#print axioms constructible_iso

end

end Formalizations.MeetingMADNegativeInner



