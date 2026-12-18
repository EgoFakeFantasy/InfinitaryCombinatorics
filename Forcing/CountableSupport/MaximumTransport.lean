import MaximumAleph

/-! Preserve the entire Hartogs ladder with the same check map as the diagram. -/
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
include Z

theoremₛ read_aleph (hw : M.IsOmega w) (cc : Ccc_d M pairs w D V D) (gb : Ω b)
    (steps : Ladder_d pairs w k ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇) (bottom : M.mem k ℓ₇)
    (strict : Strict_d M w γ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇)
    (all : ForcesChart_d (M := M) D V b w γ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇) :
    MaximumAleph_d (op) := by
  have step {x y} (inf : M.IsInfiniteCardinal pairs w x) (n : M.IsHartogsNumber pairs y x) :
      (large).IsHartogsNumber (op) (e y) (e x) ∧ M.IsInfiniteCardinal pairs w y := by
    have big : Ccc_d M pairs x D V D := fun A ant => compose_size Z (cc A ant) inf.2
    have wy := (n.2 w (hw.isOrdinal kp)).mpr inf.2
    exact ⟨preserve_successor Z hw inf n O big gen gb C₀ e chk full inj,n.isCardinal zf pairs,
      ZF.exists_inclusionInjection zf pairs (n.1.transitive.memberSubset wy)⟩
  obtain ⟨one,n₇,n₅,n₃,n₁,n₀,n₂,n₄,n₆⟩ := steps
  obtain ⟨e₁,hk⟩ := step (omega_size Z hw) one
  obtain ⟨s₇,h₇⟩ := step hk n₇
  obtain ⟨s₅,h₅⟩ := step h₇ n₅
  obtain ⟨s₃,h₃⟩ := step h₅ n₃
  obtain ⟨s₁,h₁⟩ := step h₃ n₁
  obtain ⟨s₀,h₀⟩ := step h₁ n₀
  obtain ⟨s₂,h₂⟩ := step h₀ n₂
  obtain ⟨s₄,h₄⟩ := step h₂ n₄
  obtain ⟨s₆,_⟩ := step h₄ n₆
  obtain ⟨a,b₀,c,d,f,g,h,i,j⟩ := strict
  have mem {x y} : M.mem x y → e x ∈ e y := (image_member_l e inj full).mpr
  exact ⟨e w,e k,e γ,e ℓ₀,e ℓ₁,e ℓ₂,e ℓ₃,e ℓ₄,e ℓ₅,e ℓ₆,e ℓ₇,
    ⟨e₁,s₇,s₅,s₃,s₁,s₀,s₂,s₄,s₆⟩,mem bottom,
    ⟨mem a,mem b₀,mem c,mem d,mem f,mem g,mem h,mem i,mem j⟩,read_chart Z O gen e chk C₀ gb all⟩

end DiagramCodes
end InfinitaryCombinatorics.CountableSupport
