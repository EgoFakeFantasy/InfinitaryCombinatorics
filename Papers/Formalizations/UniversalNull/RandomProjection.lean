import Formalizations.UniversalNull.RandomNames

/-! First-coordinate projection for an actual two-step preorder. A
strengthening of the first coordinate keeps the same second name. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal

theoremₛ project_step (ord : Cond_order_d M B R B)
    (top : ∀ p, M.mem p B → ent p b R)
    (step : Two_step_d M B R B b A T W C S) (second : Name_d M B T)
    (big : Cond_order_d M C S C) (bt : KPair_d M x b t) (hx : M.mem x C) :
    ∃ f, Projection_d pairs C S B R f ∧
      ∀ u p, ent u p f ↔ M.mem u C ∧ ∃ s, KPair_d M u p s := by
  obtainₛ f,fn,read := ⟪u ∈ C ↦ p ∈ B | ∃ s, kpair_sat_l(u,p,s)⟫ using pairs
  case total =>
    intro u hu
    obtain_dep ⟨p,s,us,_⟩ := (step.conditions u).mp hu
    exact ⟨p,s,us⟩
  case unique => exact fun _ _ _ _ ⟨_,us⟩ ⟨_,uv⟩ => (kpair_injective_l M us uv).1
  case bound => exact fun x _ hx ⟨_,xp⟩ => ((two_step_mem_l step xp).mp hx).2.1.1
  have down p (hp : M.mem p B) (q : M.Domain) (pq : ent p q R) : Below_d M B R B p q :=
    ⟨hp,fun eq => KP.mem_irrefl_d kp B (eq ▸ hp),pq⟩
  refine ⟨f,⟨fn,?_,?_,?_⟩,read⟩
  · intro p hp
    obtain_dep ⟨v,vt,vx⟩ := two_step_lift_l ord zf step big second hx bt (down p hp b (top p hp))
    exact ⟨v,vx.1,(read v p).mpr ⟨vx.1,t,vt⟩⟩
  · intro u v p q up vq uv
    obtain_dep ⟨hu,s,us⟩ := (read u p).mp up
    obtain_dep ⟨hv,r,vr⟩ := (read v q).mp vq
    exact ((two_step_le_l step hu hv us vr).mp uv).1.2.2
  intro u p up q hq qp
  obtain_dep ⟨hu,s,us⟩ := (read u p).mp up
  obtain_dep ⟨v,vs,vu⟩ := two_step_lift_l ord zf step big second hu us (down q hq p qp)
  exact ⟨v,vu.1,vu.2.2,(read v q).mpr ⟨vu.1,s,vs⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
