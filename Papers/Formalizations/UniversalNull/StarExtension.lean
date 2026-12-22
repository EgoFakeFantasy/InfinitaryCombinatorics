import Formalizations.UniversalNull.AmbientMap
import Formalizations.UniversalNull.FactorBridge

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
variable (gen : Generic_d M B R B Ω) (same : ∀ x y, ent x y G → (Ψ x ↔ Ω y))
    (gb : Ω b) (ι : M.Domain → (Ult).Domain) (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))

namespace Fibres
include Z sys hu dst reg starGen gen same gb chk in
theoremₛ star_extension (functional : ∀ x y z, ent x y G → ent x z G → y = z) :
    ∃ (j : M.Domain → (Star).Domain) (m : (Star).Domain → (Ult).Domain),
      Function.Injective j ∧ (∀ x y, (Star).mem y (j x) ↔ ∃ a, M.mem a x ∧ j a = y) ∧
      Miso_over_d (Star) (Star) (Gval_d M C K C Ψ) (fun x a => j x = a) ∧
      Function.Injective m ∧ (∀ x y, (Ult).mem y (m x) ↔ ∃ a, (Star).mem a x ∧ m a = y) ∧
      ∀ x, m (j x) = ι x := by
  have pull : Pull_generic_d M G Ω = Ψ := by
    funext x
    apply propext
    constructor
    · rintro ⟨y,xy,gy⟩
      exact (same _ _ xy).mpr gy
    intro gx
    obtain_dep ⟨y,xy⟩ := reg.total x (starGen.proper _ gx).1 (starGen.proper _ gx).2
    exact ⟨y,xy,(same _ _ xy).mp gx⟩
  have data := stage_extension_l dst sys.order zf (sys.ambient_map hu reg) gen
    (show ∃ x, Pull_generic_d M G Ω x by rw [pull]; exact starGen.inhabited)
  rw [pull] at data
  obtain_dep ⟨m,vals,all,one⟩ := data
  obtain_dep ⟨x,gx⟩ := starGen.inhabited
  have hx := starGen.proper _ gx
  obtain_dep ⟨y,xy⟩ := reg.total x hx.1 hx.2
  have gy := (same x y xy).mp gx
  obtain_dep ⟨j,check,full,inj⟩ := check_map_l dst zf starGen gx
  refine ⟨j,m,inj,full,⟨id,fun _ _ => Iff.rfl,fun _ _ h => h,fun a => ⟨a,rfl⟩,
    fun a v => gval_check_map_l dst zf starGen gx j check a v⟩,one,all,?_⟩
  intro a
  obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf hx.1 a
  obtain_dep ⟨t,ct,_⟩ := zf_check_l M zf (gen.proper _ gy).1 a
  have map : ∀ r, ent x r G ↔ r = y := fun r =>
    ⟨fun xr => functional x r y xr xy, fun eq => eq.symm ▸ xy⟩
  exact qval_unique_l (vals _ _ _ (check _ _ cs) (nmap_check_l zf map cs ct))
    (check_map_change_l sys.order zf gen gb gy ι chk _ _ ct)
end Fibres

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
