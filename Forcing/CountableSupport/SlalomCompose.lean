import SlalomAbsorption
import SlalomDiagonal

/-! Closure under composition for arbitrary membership embeddings with full images. -/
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

/-- Two-step composition. In N take the entire new space for the
smaller width. The predictor chosen there need not come from M. -/
theorem compose (hw : M.IsOmega w) (nat : N.IsOmega (e w)) (family : Tests_d pairs w X)
    (prev : Captured_d (pairing C) (e w) (e X))
    {L : Structure.{u}} (Y : L.Models ZFC) (j : N.Domain → L.Domain)
    (mono : Function.Injective j)
    (full : ∀ a y, L.mem y (j a) ↔ ∃ t, N.mem t a ∧ j t = y)
    (step : ∀ V, Tests_d (pairing C) (e w) V → Captured_d (pairing Y) (j (e w)) (j V)) :
    Captured_d (pairing Y) (j (e w)) (j (e X)) := by
  intro A W entry f fn lt
  have kn := ZF.modelsKP (ZFC.models_zf_l C)
  obtain_dep ⟨a',W',first,rfl,rfl⟩ := image_entry_pull_l kn Y.1 j mono full entry
  obtain_dep ⟨a,V,old,rfl,rfl⟩ := image_entry_pull_l kp C.1 e inj all first
  obtain_dep ⟨pos,h,budget,sp⟩ := (family a V).mp old
  obtain_dep ⟨u,width,room⟩ := split_budget Z hw budget
  obtain_dep ⟨T,allT⟩ := tests C (e w)
  obtain_dep ⟨D,spaceD⟩ := space C (e w) (e a) (e u)
  have test := (allT (e a) D).mpr ⟨image_positive Z C e inj all pos,
    e u,image_budget Z C e inj all width,spaceD⟩
  have check := (image_entry_iff_l j mono full (KP.exists_pair kn) Y.1 _ _ _).mp test
  obtain_dep ⟨s,hs,sub⟩ := step T allT _ _ check f fn lt
  obtain ⟨t,ht,rfl⟩ := (full D s).mp hs
  obtain_dep ⟨z,fit,le⟩ := absorb Z C e inj all hw nat family prev pos width room ((spaceD t).mp ht)
  refine ⟨j (e z),(image_member_l j mono full).mpr
    ((image_member_l e inj all).mpr ((sp z).mpr fit)),?_⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ := (full t p).mp (sub p hp)
  exact (image_member_l j mono full).mpr (le q hq)

end

end Narrow

end InfinitaryCombinatorics.CountableSupport
