import Formalizations.UniversalNull.PrescribedGeneric
import Formalizations.UniversalNull.StageRefinement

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
variable {Γ Ω : M.Domain → Prop}
variable (sys : Fibres M B R B D S)
    (he : M.mem e D) (rel : ∀ p q, ent p q V ↔ M.mem p e ∧ M.mem q e ∧ ent p q R)
    (localGen : Generic_d M e V e Γ)
    (gen : Generic_d M B R B Ω) (matchG : ∀ p, M.mem p e → (Ω p ↔ Γ p))
local_alias "Lcl" => extension_l M zf e V e Γ
local_alias "Dst" => extension_l M zf B R B Ω

namespace Fibres
include Z sys he rel localGen

theoremₛ extend_fibre (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    ∃ Ω, Generic_d M B R B Ω ∧ ∀ p, M.mem p e → (Ω p ↔ Γ p) := by
  obtainₛ F,ff,id := ⟪p ∈ e ↦ q ∈ e | q = p⟫ using pairs
  have reg := sys.restricted_map Z he rel id
  obtain_dep ⟨p,gp⟩ := localGen.inhabited
  have act := active_image reg localGen gp ((id p p).mpr ⟨(localGen.proper _ gp).1,rfl⟩)
  obtain_dep ⟨Ω,gen,_,same⟩ := prescribed_generic Z (sys.restricted_order Z he rel) sys.order
    reg localGen enum onto act
  exact ⟨Ω,gen,fun p hp => (same p p ((id _ _).mpr ⟨hp,rfl⟩)).symm⟩

include gen matchG in
theoremₛ compare_fibre (gp : Γ p) (gb : Ω b)
    (j : M.Domain → (Lcl).Domain) (checks : ∀ x t, Check_d M p x t → Qval_d M e V e Γ t (j x))
    (ι : M.Domain → (Dst).Domain) (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x)) :
    ∃ m : (Lcl).Domain → (Dst).Domain, Function.Injective m ∧
      (∀ x y, (Dst).mem y (m x) ↔ ∃ a, (Lcl).mem a x ∧ m a = y) ∧
      (∀ x, m (j x) = ι x) ∧
      ∀ x t, Name_d M e t → Qval_d M e V e Γ t x → Qval_d M B R B Ω t (m x) := by
  obtainₛ F,ff,id := ⟪q ∈ e ↦ r ∈ e | r = q⟫ using pairs
  have reg := sys.restricted_map Z he rel id
  have eq : Pull_generic_d M F Ω = Γ := by
    funext x
    apply propext
    constructor
    · rintro ⟨r,xr,gr⟩
      obtain ⟨hx,rfl⟩ := (id _ _).mp xr
      exact (matchG _ hx).mp gr
    intro gx
    have hx := (localGen.proper _ gx).1
    exact ⟨x,(id x x).mpr ⟨hx,rfl⟩,(matchG _ hx).mpr gx⟩
  have ext := stage_extension_l (sys.restricted_order Z he rel) sys.order zf reg gen
    (show ∃ x, Pull_generic_d M F Ω x by rw [eq]; exact ⟨p,gp⟩)
  rw [eq] at ext
  obtain_dep ⟨m,vals,full,inj⟩ := ext
  refine ⟨m,inj,full,?_,fun x t nt tx => vals x t t tx (nmap_identity_l zf id nt)⟩
  intro x
  have hp := (localGen.proper _ gp).1
  obtain_dep ⟨t,ct,nt,_⟩ := zf_check_l M zf hp x
  exact qval_unique_l (vals (j x) t t (checks x t ct) (nmap_identity_l zf id nt))
    (check_map_change_l sys.order zf gen gb ((matchG _ hp).mpr gp) ι chk x t ct)

end Fibres

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
