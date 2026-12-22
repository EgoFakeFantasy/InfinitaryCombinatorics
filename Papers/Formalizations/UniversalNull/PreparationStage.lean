import Formalizations.UniversalNull.PreparationGeneric
import YesMetaZFC.Model.Forcing.Stage.Extension
import YesMetaZFC.Model.Forcing.Stage.NameMap.Check
import YesMetaZFC.Model.Forcing.Extension.GenericSet

/-! Relate the generic extension by one positive top to the combined
extension and identify the two ground embeddings pointwise. -/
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
variable {Ω : M.Domain → Prop}
variable (sys : Fibres M B R z D S) (gen : Generic_d M B R z Ω)
local_alias "target" => extension_l M (ZFC.models_zf_l Z) B R z Ω
local_alias "loc" => extension_l M (ZFC.models_zf_l Z) e V e (fun p => M.mem p e ∧ Ω p)
variable (he : M.mem e D)
variable (rel : ∀ x y, ent x y V ↔ M.mem x e ∧ M.mem y e ∧ ent x y R)

namespace Fibres
include Z sys he rel

theoremₛ restricted_order : Cond_order_d M e V e := by
  have ord := sys.localOrder he
  refine ⟨fun x hx => (rel x x).mpr ⟨hx,hx,ord.refl x hx⟩,?_,?_⟩
  · intro x y t hx hy ht xy yt
    exact (rel x t).mpr ⟨hx,ht,ord.trans x y t hx hy ht
      ((rel x y).mp xy).2.2 ((rel y t).mp yt).2.2⟩
  exact fun x _ xe => (KP.mem_irrefl_d kp e ((rel x e).mp xe).2.1).elim

theoremₛ restricted_map (id : ∀ x y, ent x y F ↔ M.mem x e ∧ y = x) :
    Reg_map_d M e V e B R z F := by
  have r := sys.inclusion he id
  have nz x (hx : M.mem x e) : x ≠ e := fun h => KP.mem_irrefl_d kp e (h ▸ hx)
  refine ⟨fun x hx _ => r.total x hx (sys.inside e he x hx).2,
    fun x y h => ⟨(r.domain x y h).1,nz x ((id x y).mp h).1,(r.domain x y h).2.2⟩,
    fun p q x y px qy pq => r.mono p q x y px qy ((rel p q).mp pq).2.2,?_,?_⟩
  · intro p q x y px qy c
    obtain_dep ⟨t,ht,tq⟩ := r.compat p q x y px qy c
    exact ⟨t,⟨ht.1,nz t ht.1,(rel t p).mpr ⟨ht.1,((id p x).mp px).1,ht.2.2⟩⟩,
      (rel t q).mpr ⟨ht.1,((id q y).mp qy).1,tq⟩⟩
  intro x hx ne p y py xy
  obtain_dep ⟨t,ht,_,red⟩ := r.reduction x hx ne p y py xy
  exact ⟨t,ht,nz t ht,fun q u qu qt => red q u qu ((rel q t).mp qt).2.2⟩

theoremₛ restricted_ccc (ccc : Ccc_d M pairs w e R z) : Ccc_d M pairs w e V e := by
  intro A anti
  apply ccc
  refine ⟨fun p hp => ⟨(anti.1 p hp).1,(sys.inside e he p (anti.1 p hp).1).2⟩,?_⟩
  rintro p q hp hq ⟨r,hr,rq⟩
  exact anti.2 p q hp hq ⟨r,⟨hr.1,fun eq => KP.mem_irrefl_d kp e (eq ▸ hr.1),
    (rel r p).mpr ⟨hr.1,(anti.1 p hp).1,hr.2.2⟩⟩,
    (rel r q).mpr ⟨hr.1,(anti.1 q hq).1,rq⟩⟩

include gen in
theoremₛ restriction (hp : M.mem p e) (gp : Ω p) (gb : Ω b)
    (ι : M.Domain → (target).Domain)
    (chk : ∀ x t, Check_d M b x t → Qval_d M B R z Ω t (ι x)) :
    Generic_d M e V e (fun q => M.mem q e ∧ Ω q) ∧
    ∃ (j : M.Domain → (loc).Domain) (m : (loc).Domain → (target).Domain),
      (∀ x t, Check_d M p x t → Qval_d M e V e (fun q => M.mem q e ∧ Ω q) t (j x)) ∧
      (∀ x y, (loc).mem y (j x) ↔ ∃ a, M.mem a x ∧ j a = y) ∧ Function.Injective j ∧
      (∀ x y, (target).mem y (m x) ↔ ∃ a, (loc).mem a x ∧ m a = y) ∧ Function.Injective m ∧
      ∀ x, m (j x) = ι x := by
  obtainₛ F,ff,id := ⟪q ∈ e ↦ r ∈ e | r = q⟫ using pairs
  have same : Pull_generic_d M F Ω = (fun q => M.mem q e ∧ Ω q) := by
    funext q
    apply propext
    exact ⟨fun ⟨r,qr,gr⟩ => ⟨((id q r).mp qr).1,((id q r).mp qr).2 ▸ gr⟩,
      fun h => ⟨q,(id q q).mpr ⟨h.1,rfl⟩,h.2⟩⟩
  have hit : ∃ q, Pull_generic_d M F Ω q := ⟨p,p,(id p p).mpr ⟨hp,rfl⟩,gp⟩
  have ord := sys.restricted_order Z he rel
  have reg := sys.restricted_map Z he rel id
  have small := reg_generic_l ord sys.order zf reg gen hit
  have ext := stage_extension_l ord sys.order zf reg gen hit
  rw [same] at small ext
  obtain_dep ⟨j,checks,full,inj⟩ := check_map_l ord zf small (show M.mem p e ∧ Ω p from ⟨hp,gp⟩)
  obtain_dep ⟨m,vals,all,one⟩ := ext
  refine ⟨small,j,m,checks,full,inj,all,one,?_⟩
  intro x
  obtain_dep ⟨u,cu,_⟩ := zf_check_l M zf hp x
  have mpu : Nmap_d M F u u := nmap_check_l zf
    (fun r => (id p r).trans ⟨And.right,fun h => ⟨hp,h⟩⟩) cu cu
  exact qval_unique_l (vals (j x) u u (checks x u cu) mpu)
    (check_map_change_l sys.order zf gen gb gp ι chk x u cu)

end Fibres
end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
