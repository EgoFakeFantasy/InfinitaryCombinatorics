import MaximumModel
import HartogsPreservation

/-! Choose the successive targets for Cichoń’s maximum, including the strict gap above ℵ₁. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace DiagramCodes
open Matrix Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
variable {θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇ : M.Domain}
section
variable (I : kpair_convention_l.Interpretation M)

/-- The intermediate entries are successive alephs, beginning at ℵ₂.
There is no assumption on countable powers at ℵ₉. -/
set_predicate Ladder_d / ladder_m (w k ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇) in M using I :=
  ⟪hartogs_sat_l(k,w) ∧ hartogs_sat_l(ℓ₇,k) ∧ hartogs_sat_l(ℓ₅,ℓ₇) ∧
    hartogs_sat_l(ℓ₃,ℓ₅) ∧ hartogs_sat_l(ℓ₁,ℓ₃) ∧ hartogs_sat_l(ℓ₀,ℓ₁) ∧
    hartogs_sat_l(ℓ₂,ℓ₀) ∧ hartogs_sat_l(ℓ₄,ℓ₂) ∧ hartogs_sat_l(ℓ₆,ℓ₄)⟫

set_predicate MaximumAleph_d / maximumAleph_m () in M using I :=
  ⟪∃ w k γ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇, Ladder_d(w,k,ℓ₀,ℓ₁,ℓ₂,ℓ₃,ℓ₄,ℓ₅,ℓ₆,ℓ₇) ∧ k ∈ ℓ₇ ∧
    Strict_d(w,γ,ℓ₀,ℓ₁,ℓ₂,ℓ₃,ℓ₄,ℓ₅,ℓ₆,ℓ₇) ∧ Chart_d(w,γ,ℓ₀,ℓ₁,ℓ₂,ℓ₃,ℓ₄,ℓ₅,ℓ₆,ℓ₇)⟫
end

noncomputable def maximumAleph : Sentence := ⟨maximumAleph_m,maximumAleph_m_freeClosed⟩

theoremₛ forget_ladder (val : MaximumAleph_d pairs) : Maximum_d pairs := by
  obtain_dep ⟨w,_,γ,ℓ₀,ℓ₁,ℓ₂,ℓ₃,ℓ₄,ℓ₅,ℓ₆,ℓ₇,_,_,s,c⟩ := val
  exact ⟨w,γ,ℓ₀,ℓ₁,ℓ₂,ℓ₃,ℓ₄,ℓ₅,ℓ₆,ℓ₇,s,c⟩

theoremₛ aleph_targets (hw : M.IsOmega w) :
    ∃ k γ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇, Targets_d pairs w γ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇ ∧
      Ladder_d pairs w k ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇ ∧ M.mem k ℓ₇ ∧ Strict_d M w γ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇ := by
  obtain_dep ⟨k,one,hk,_,_,_⟩ := advance Z hw (omega_size Z hw)
  obtain_dep ⟨ℓ₇,n₇,h₇,r₇,l₇,_⟩ := advance Z hw hk
  obtain_dep ⟨ℓ₅,n₅,h₅,r₅,l₅,s₅⟩ := advance Z hw h₇
  obtain_dep ⟨ℓ₃,n₃,h₃,r₃,l₃,s₃⟩ := advance Z hw h₅
  obtain_dep ⟨ℓ₁,n₁,h₁,r₁,l₁,s₁⟩ := advance Z hw h₃
  obtain_dep ⟨ℓ₀,n₀,h₀,r₀,l₀,s₀⟩ := advance Z hw h₁
  obtain_dep ⟨ℓ₂,n₂,h₂,r₂,l₂,s₂⟩ := advance Z hw h₀
  obtain_dep ⟨ℓ₄,n₄,h₄,r₄,l₄,s₄⟩ := advance Z hw h₂
  obtain_dep ⟨ℓ₆,n₆,h₆,r₆,l₆,s₆⟩ := advance Z hw h₄
  obtain_dep ⟨γ,h,p,lt,sub⟩ := continuum_target Z hw h₆
  exact ⟨k,γ,ℓ₀,ℓ₁,ℓ₂,ℓ₃,ℓ₄,ℓ₅,ℓ₆,ℓ₇,⟨hw,h,p,r₀,r₁,r₂,r₃,r₄,r₅,r₆,r₇,s₅,s₃,s₁,s₀,s₂,s₄,s₆,sub⟩,
    ⟨one,n₇,n₅,n₃,n₁,n₀,n₂,n₄,n₆⟩,l₇,r₇.2,l₅,l₃,l₁,l₀,l₂,l₄,l₆,lt⟩

end DiagramCodes
end InfinitaryCombinatorics.CountableSupport
