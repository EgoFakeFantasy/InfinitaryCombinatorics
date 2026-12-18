import HullGeometry

/-! Eight interleaved targets and the final continuum size bound. -/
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
variable (I : kpair_convention_l.Interpretation M) in
/-- The eight regular targets may coincide. The last round
only controls size, allowing γ itself to be singular. -/
set_predicate Schedule_d / schedule_m
    (w γ θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇) in M using I :=
  ⟪Parameters_d(w,w,θ₁,θ₀,ℓ₀) ∧
    Parameters_d(w,w,θ₂,θ₁,ℓ₁) ∧
    Parameters_d(w,w,θ₃,θ₂,ℓ₂) ∧
    Parameters_d(w,w,θ₄,θ₃,ℓ₃) ∧
    Parameters_d(w,w,θ₅,θ₄,ℓ₄) ∧
    Parameters_d(w,w,θ₆,θ₅,ℓ₅) ∧
    Parameters_d(w,w,θ₇,θ₆,ℓ₆) ∧
    Parameters_d(w,w,γ,θ₇,ℓ₇) ∧
    Parameters_d(w,w,w,γ,ℓ₇) ∧
    ℓ₇ ⊆ ℓ₅ ∧ ℓ₅ ⊆ ℓ₃ ∧ ℓ₃ ⊆ ℓ₁ ∧ ℓ₁ ⊆ ℓ₀ ∧ ℓ₀ ⊆ ℓ₂ ∧ ℓ₂ ⊆ ℓ₄ ∧ ℓ₄ ⊆ ℓ₆ ∧ ℓ₆ ⊆ γ⟫

variable {θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇ : M.Domain}

/-- The four pairs (ℓ₁,ℓ₀), (ℓ₃,ℓ₂), (ℓ₅,ℓ₄), (ℓ₇,ℓ₆) use
the very same schedule. The first high linear order α can be
larger than all eight intermediate sizes. -/
theoremₛ positions (h : Schedule_d pairs w γ θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇) (α : M.Domain) :
    ∃ (ts : List (Level Z w w)) (z : Level Z w w), z.size = γ ∧
      (∀ s, s ∈ ts ++ [z] → card γ s.size) ∧
      Position Z (ts ++ [z]) α θ₀ θ₁ ℓ₁ ℓ₀ ∧
      Position Z (ts ++ [z]) θ₁ θ₂ θ₃ ℓ₃ ℓ₂ ∧
      Position Z (ts ++ [z]) θ₃ θ₄ θ₅ ℓ₅ ℓ₄ ∧
      Position Z (ts ++ [z]) θ₅ θ₆ θ₇ ℓ₇ ℓ₆ := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,l₇,l₅,l₃,mid₀,u₀,u₂,u₄,u₆⟩ := h
  let s₀ : Level Z w w := ⟨θ₁,θ₀,ℓ₀,h₀⟩
  let s₁ : Level Z w w := ⟨θ₂,θ₁,ℓ₁,h₁⟩
  let s₂ : Level Z w w := ⟨θ₃,θ₂,ℓ₂,h₂⟩
  let s₃ : Level Z w w := ⟨θ₄,θ₃,ℓ₃,h₃⟩
  let s₄ : Level Z w w := ⟨θ₅,θ₄,ℓ₄,h₄⟩
  let s₅ : Level Z w w := ⟨θ₆,θ₅,ℓ₅,h₅⟩
  let s₆ : Level Z w w := ⟨θ₇,θ₆,ℓ₆,h₆⟩
  let s₇ : Level Z w w := ⟨γ,θ₇,ℓ₇,h₇⟩
  let s₈ : Level Z w w := ⟨w,γ,ℓ₇,h₈⟩
  have a₈ := reflexive_size Z γ
  have a₇ : card γ θ₇ := compose_size Z a₈ (Level.width_le Z s₇)
  have a₆ : card γ θ₆ := compose_size Z a₇ (Level.width_le Z s₆)
  have a₅ : card γ θ₅ := compose_size Z a₆ (Level.width_le Z s₅)
  have a₄ : card γ θ₄ := compose_size Z a₅ (Level.width_le Z s₄)
  have a₃ : card γ θ₃ := compose_size Z a₄ (Level.width_le Z s₃)
  have a₂ : card γ θ₂ := compose_size Z a₃ (Level.width_le Z s₂)
  have a₁ : card γ θ₁ := compose_size Z a₂ (Level.width_le Z s₁)
  have a₀ : card γ θ₀ := compose_size Z a₁ (Level.width_le Z s₀)
  have fit₈ := fit_cons Z s₈ a₈ (ts := []) (fun _ h => (List.not_mem_nil h).elim)
  have fit₇ := fit_cons Z s₇ a₇ fit₈
  have fit₆ := fit_cons Z s₆ a₆ fit₇
  have fit₅ := fit_cons Z s₅ a₅ fit₆
  have fit₄ := fit_cons Z s₄ a₄ fit₅
  have fit₃ := fit_cons Z s₃ a₃ fit₄
  have fit₂ := fit_cons Z s₂ a₂ fit₃
  have fit₁ := fit_cons Z s₁ a₁ fit₂
  have fit₀ := fit_cons Z s₀ a₀ fit₁
  have g₆ := ZF.exists_inclusionInjection zf pairs u₆
  have g₄ := compose_size Z (ZF.exists_inclusionInjection zf pairs u₄) g₆
  have g₂ := compose_size Z (ZF.exists_inclusionInjection zf pairs u₂) g₄
  have g₀ := compose_size Z (ZF.exists_inclusionInjection zf pairs u₀) g₂
  have mid₂ : M.MemberSubset ℓ₃ ℓ₂ := fun x hx => u₀ x (mid₀ x (l₃ x hx))
  have mid₄ : M.MemberSubset ℓ₅ ℓ₄ := fun x hx => u₂ x (mid₂ x (l₅ x hx))
  have mid₆ : M.MemberSubset ℓ₇ ℓ₆ := fun x hx => u₄ x (mid₄ x (l₇ x hx))
  have p₀ : Earlier Z (w := w) [] α θ₀ ℓ₁ ℓ₀ := fun _ h => (List.not_mem_nil h).elim
  have p₂ := precede Z s₀ s₁ (reflexive_size Z _) mid₀ l₃ u₀ p₀
  have p₄ := precede Z s₂ s₃ (reflexive_size Z _) mid₂ l₅ u₂ p₂
  have p₆ := precede Z s₄ s₅ (reflexive_size Z _) mid₄ l₇ u₄ p₄
  exact ⟨[s₀,s₁,s₂,s₃,s₄,s₅,s₆,s₇],s₈,rfl,fit₀,
    slot Z s₀ s₁ (reflexive_size Z _) mid₀ p₀ g₀ a₂ fit₂,
    slot Z s₂ s₃ (reflexive_size Z _) mid₂ p₂ g₂ a₄ fit₄,
    slot Z s₄ s₅ (reflexive_size Z _) mid₄ p₄ g₄ a₆ fit₆,
    slot Z s₆ s₇ (reflexive_size Z _) mid₆ p₆ g₆ a₈ fit₈⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport
