import ConeAssertion

/-! The hypotheses on the preliminary forcing and the final forced numbers. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Submatrix
open Matrix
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
variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M)
    (ψ : BinarySchema 1) in
set_predicate Preset_d / preset_m (w D V b c N L α τ β) in M using I, hE, ψ :=
  ⟪∃ S E Q R, Supply_d(w,D,V,b,c,N,L,α,τ,β,S,E,Q,R)⟫

section
variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M)
    (ψ₀ ψ₂ ψ₄ ψ₆ : BinarySchema 1)

/-- The four parameters and stocks need not agree. Only the
second relation, used to count reals, is on a square. -/
set_predicate Initial_d / initial_m (w D V b α θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇
    c₀ N₀ L₀ c₂ N₂ c₄ N₄ L₄ c₆ N₆ L₆) in M using I, hE :=
  ⟪cond_order_sat_l(D,V,D) ∧ ccc_sat_l(w,D,V,D) ∧ b ∈ D ∧
    (∀ p ∈ D, entry_sat_l(p,b,V)) ∧
    Preset_d[ψ₀] (w,D,V,b,c₀,N₀,L₀,α,θ₀,θ₁) ∧
    Preset_d[ψ₂] (w,D,V,b,c₂,N₂,N₂,θ₁,θ₂,θ₃) ∧
    Preset_d[ψ₄] (w,D,V,b,c₄,N₄,L₄,θ₃,θ₄,θ₅) ∧
    Preset_d[ψ₆] (w,D,V,b,c₆,N₆,L₆,θ₅,θ₆,θ₇)⟫

set_predicate Result_d / result_m (B R b w γ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇
    c₀ N₀ L₀ c₂ N₂ c₄ N₄ L₄ c₆ N₆ L₆) in M using hE :=
  ⟪ForcesContinuum_d(B,R,b,w,γ) ∧
    ForcesValues_d[ψ₀] (B,R,b,c₀,N₀,L₀,ℓ₁,ℓ₀) ∧
    ForcesValues_d[ψ₂] (B,R,b,c₂,N₂,N₂,ℓ₃,ℓ₂) ∧
    ForcesValues_d[ψ₄] (B,R,b,c₄,N₄,L₄,ℓ₅,ℓ₄) ∧
    ForcesValues_d[ψ₆] (B,R,b,c₆,N₆,L₆,ℓ₇,ℓ₆)⟫
end

theoremₛ target_of (h : Parameters_d pairs w w μ θ δ) :
    Target_d pairs w δ := ⟨h.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1⟩

theoremₛ wider (h : Parameters_d pairs w w μ θ δ) (size : card γ μ) : card γ θ :=
  compose_size Z size (ZF.exists_inclusionInjection zf pairs
    (h.2.2.1.1.1.transitive.memberSubset h.2.2.2.1))

end Submatrix
end InfinitaryCombinatorics.CountableSupport
