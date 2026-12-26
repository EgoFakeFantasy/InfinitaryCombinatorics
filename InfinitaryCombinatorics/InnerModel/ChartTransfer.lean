import InfinitaryCombinatorics.InnerModel.RegionCharts
import YesMetaZFC.Model.SetTheory.TransitiveImage

/-! # Reading the same chart tables in a larger universe

Fullness below each member of the image is essential. In particular it
ensures that a prefix in the source is still the actual restriction in
the target, with no new arguments or values.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

universe v
variable {N : Structure.{v}} (p : M.Models KP) (q : N.Models KP)
  (e : M.Domain → N.Domain) (inj : Function.Injective e)
  (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
  {t H F G a : M.Domain}
local_alias "I" => kp_pair_l p
local_alias "J" => kp_pair_l q
include inj full

theoremₛ chartTable_image (ot : M.IsOrdinal t) (tab : ChartTable p t H F) :
    ChartTable q (e t) (e H) (e F) := by
  refine ⟨KP.kp_function_from_to_image_l p q e inj full tab.1, fun b bt => ?_⟩
  obtain_dep ⟨i, it, rfl⟩ := (full t b).mp bt
  obtain_dep ⟨P, ph, cut⟩ := tab.2 i it
  have fn := cut.isSetFunctionFromTo tab.1 (ot.transitive i it)
  refine ⟨e P, (KP.kp_mem_image_l e inj full).mpr ph,
    (KP.kp_function_image_l p q e inj full fn.1).1, fun x y => ⟨?_, ?_⟩⟩
  · intro xy
    obtain_dep ⟨u, v, rfl, rfl, uv⟩ := KP.kp_edge_reflect_l p q e inj full cut.1 xy
    obtain_dep ⟨ui, edge⟩ := (cut.2 u v).mp uv
    exact ⟨(KP.kp_mem_image_l e inj full).mpr ui, KP.kp_edge_image_l p q e inj full edge⟩
  · rintro ⟨xi, xy⟩
    obtain_dep ⟨u, v, rfl, rfl, uv⟩ := KP.kp_edge_reflect_l p q e inj full tab.1.1.1 xy
    exact KP.kp_edge_image_l p q e inj full
      ((cut.2 u v).mpr ⟨(KP.kp_mem_image_l e inj full).mp xi, uv⟩)

theoremₛ regionCharts_image (ot : M.IsOrdinal t) (tab : RegionCharts p a t H F G) :
    RegionCharts q (e a) (e t) (e H) (e F) (e G) := by
  refine ⟨chartTable_image p q e inj full ot tab.1,
    chartTable_image p q e inj full ot tab.2.1, ?_, ?_⟩
  · intro b f bf
    obtain_dep ⟨i, r, rfl, rfl, ir⟩ := KP.kp_edge_reflect_l p q e inj full tab.1.1.1.1 bf
    exact KP.kp_injection_image_l p q e inj full (tab.2.2.1 i r ir)
  · intro b g bg z zb
    obtain_dep ⟨i, s, rfl, rfl, is'⟩ := KP.kp_edge_reflect_l p q e inj full tab.2.1.1.1.1 bg
    obtain_dep ⟨n, ni, _⟩ := (full i z).mp zb
    obtain_dep ⟨fn, ret⟩ := tab.2.2.2 i s is' n ni
    refine ⟨KP.kp_function_from_to_image_l p q e inj full fn, ?_⟩
    intro f bf x y xy
    obtain_dep ⟨j, r, eq, rfl, jr⟩ := KP.kp_edge_reflect_l p q e inj full tab.1.1.1.1 bf
    have ij := inj eq
    subst j
    have row := tab.2.2.1 i r jr
    obtain_dep ⟨u, v, rfl, rfl, uv⟩ := KP.kp_edge_reflect_l p q e inj full row.1.1.1 xy
    exact KP.kp_edge_image_l p q e inj full (ret r jr u v uv)

end InfinitaryCombinatorics.DoddJensen
