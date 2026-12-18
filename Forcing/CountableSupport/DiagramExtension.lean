import DiagramReadout

/-! Realize the chart in every generic extension of the constructed suborder. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace DiagramCodes
open Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B D E F G H I J L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "prod" => M.IsCartesianProduct pairs
variable {θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇ : M.Domain}
local_alias "order" => Cond_order_d M
variable {Ω : M.Domain → Prop}
local_alias "large" => extension_l M zf D V D Ω
variable (O : order D V D) (gen : Generic_d M D V D Ω)
    (e : M.Domain → (large).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D Ω s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ z, M.mem z a ∧ e z = y)
    (inj : Function.Injective e)
include O gen chk full inj
variable (C₀ : (large).Models ZFC)
include C₀
local_alias "op" => kpair_interpretation_l (large) (And.left C₀)
  (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C₀)))


omit inj full in
theoremₛ read_continuum (gb : Ω b)
    (all : ForcesContinuum_d (M := M) D V b w γ) : Continuum_d (op) (e w) (e γ) := by
  have hb := (gen.proper b gb).1
  obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf hb w
  obtain_dep ⟨r,cr,_⟩ := zf_check_l M zf hb γ
  let ρ := (⟨Surface.sp_cons r (Surface.sp_cons s Fin.elim0),fun _ => D⟩ : Env M 2)
  let ξ := (⟨Surface.sp_cons (e γ) (Surface.sp_cons (e w) Fin.elim0),fun _ => e D⟩ : Env (large) 2)
  have sat := (forcing_closed_truth_l zf O gen (continuum_m (.bound 1) .newest)
    (continuum_m_freeClosed _ _ rfl rfl) ρ ξ
    (Fin.cases (chk γ r cr) (Fin.cases (chk w s cs) (fun i => Fin.elim0 i)))).mp
    ⟨b,gb,all s r cs cr b hb (Matrix.nz Z hb)⟩
  exact (continuum_sat_l (op) C₀.1 ξ (.bound 1) .newest).mp sat

theoremₛ extension_chart (gb : Ω b) (params : Layout_d pairs w N c h)
    (bv : M.MemberSubset ℓ₃ ℓ₀) (nd : M.MemberSubset ℓ₁ ℓ₂)
    (res : Result_d (M := M) difference domination avoidance localization D V b
      w γ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇ w N N w N c N w h N N) :
    Chart_d (op) (e w) (e γ) (e ℓ₀) (e ℓ₁) (e ℓ₂) (e ℓ₃) (e ℓ₄) (e ℓ₅) (e ℓ₆) (e ℓ₇) := by
  obtain ⟨cont,g₀,g₂,g₄,g₆⟩ := res
  exact chart C₀ (image_layout Z C₀ e inj full params)
    ((subset_iff e inj full).mpr bv) ((subset_iff e inj full).mpr nd)
    (read_continuum Z O gen e chk C₀ gb cont)
    (read_values Z O gen e chk C₀ gb g₀) (read_values Z O gen e chk C₀ gb g₂)
    (read_values Z O gen e chk C₀ gb g₄) (read_values Z O gen e chk C₀ gb g₆)

end DiagramCodes
end InfinitaryCombinatorics.CountableSupport
