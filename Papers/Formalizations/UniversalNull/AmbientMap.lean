import Formalizations.UniversalNull.PreparationFibres
import Formalizations.UniversalNull.PrescribedGeneric

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
variable (sys : Fibres M B R B D S) (hu : M.mem u D)
variable {Ψ Ω : M.Domain → Prop} (dst : Cond_order_d M C K C)
    (reg : Reg_map_d M C K C u R B G) (starGen : Generic_d M C K C Ψ)
local_alias "Star" => extension_l M zf C K C Ψ
local_alias "Ult" => extension_l M zf B R B Ω

namespace Fibres
include sys hu reg

theoremₛ ambient_map : Reg_map_d M C K C B R B G := by
  refine ⟨reg.total,fun p x px =>
    ⟨(reg.domain _ _ px).1,(reg.domain _ _ px).2.1,sys.inside _ hu _ (reg.domain _ _ px).2.2.1⟩,
    reg.mono,?_,?_⟩
  · intro p q x y px qy cmp
    obtain_dep ⟨r,hr,rx,ry⟩ := sys.reflect u u hu hu (sys.self _ hu) x y
      (reg.domain _ _ px).2.2.1 (reg.domain _ _ qy).2.2.1 cmp
    exact reg.compat _ _ _ _ px qy ⟨r,⟨hr,(sys.inside _ hu _ hr).2,rx⟩,ry⟩
  intro x hx ne p y py xy
  have hy := (reg.domain _ _ py).2.2
  obtain_dep ⟨e,he,xe⟩ := sys.located x hx ne
  obtain_dep ⟨r,hr,red⟩ := sys.project e u he hu (sys.drop e u he hu _ _ xe hy.1 xy) x xe
  have cmp := red _ hr ((sys.localOrder hu).refl _ hr)
  obtain_dep ⟨t,ht,tr,ty⟩ := sys.reflect u u hu hu (sys.self _ hu) r y hr hy.1
    (by
      obtain_dep ⟨v,hv,vr⟩ := cmp
      exact ⟨v,⟨hv.1,hv.2.1,vr⟩,sys.order.trans _ _ _ hv.1 hx (sys.inside _ hu _ hy.1).1 hv.2.2 xy⟩)
  obtain_dep ⟨q,hq,nq,small⟩ := reg.reduction t ht (sys.inside _ hu _ ht).2 p y py ty
  refine ⟨q,hq,nq,?_⟩
  intro a b ab aq
  obtain_dep ⟨s,hs,sb⟩ := small _ _ ab aq
  obtain_dep ⟨v,hv,vs⟩ := red s hs.1 ((sys.localOrder hu).trans _ _ _ hs.1 ht hr hs.2.2 tr)
  exact ⟨v,hv,sys.order.trans _ _ _ hv.1 (sys.inside _ hu _ hs.1).1
    (sys.inside _ hu _ (reg.domain _ _ ab).2.2.1).1 vs sb⟩

include Z dst starGen in
theoremₛ extend_at (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    ∃ Ω, Generic_d M B R B Ω ∧ (∃ y, M.mem y u ∧ Ω y) ∧
      ∀ x y, ent x y G → (Ψ x ↔ Ω y) := by
  obtain_dep ⟨x,gx⟩ := starGen.inhabited
  obtain_dep ⟨y,xy⟩ := reg.total x (starGen.proper _ gx).1 (starGen.proper _ gx).2
  have big := sys.ambient_map hu reg
  obtain_dep ⟨Ω,gen,gy,same⟩ := prescribed_generic Z dst sys.order big starGen enum onto
    (active_image big starGen gx xy)
  exact ⟨Ω,gen,⟨y,(reg.domain _ _ xy).2.2.1,gy⟩,same⟩
end Fibres

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
