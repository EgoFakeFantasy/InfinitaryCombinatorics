import ConeReduction

/-! The object-ZFC theorem scheme for simultaneous reduction. -/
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
variable (ψ₀ ψ₂ ψ₄ ψ₆ : BinarySchema 1)

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate Reduction_d / reduction_m () bound in M using I, hE :=
  ⟪∀ w γ θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇,
    Schedule_d(w,γ,θ₀,θ₁,θ₂,θ₃,θ₄,θ₅,θ₆,θ₇,ℓ₀,ℓ₁,ℓ₂,ℓ₃,ℓ₄,ℓ₅,ℓ₆,ℓ₇) →
    ∀ D V b α c₀ N₀ L₀ c₂ N₂ c₄ N₄ L₄ c₆ N₆ L₆,
    Initial_d[ψ₀,ψ₂,ψ₄,ψ₆] (w,D,V,b,α,θ₀,θ₁,θ₂,θ₃,θ₄,θ₅,θ₆,θ₇,
      c₀,N₀,L₀,c₂,N₂,c₄,N₄,L₄,c₆,N₆,L₆) →
    ∃ B R, RegularPart_d(w,D,V,B,R) ∧ Formula.satisfies_cardinalLessOrEqual_iff(B,γ) ∧
      b ∈ B ∧ (∀ p ∈ B, entry_sat_l(p,b,R)) ∧
      Result_d[ψ₀,ψ₂,ψ₄,ψ₆] (B,R,b,w,γ,ℓ₀,ℓ₁,ℓ₂,ℓ₃,ℓ₄,ℓ₅,ℓ₆,ℓ₇,
        c₀,N₀,L₀,c₂,N₂,c₄,N₄,L₄,c₆,N₆,L₆)⟫

noncomputable def reduction : Sentence :=
  ⟨reduction_m ψ₀ ψ₂ ψ₄ ψ₆,reduction_m_freeClosed _ _ _ _⟩

/-- The four-pair forcing reduction in the original proof kernel.
The initial forcing is a quantified input of the sentence.
No assumption on the size of its continuum is needed. -/
theoremₛ derives_reduction (a₀ : Absolute.{0} ψ₀.code.erase) (a₂ : Absolute.{0} ψ₂.code.erase)
    (a₄ : Absolute.{0} ψ₄.code.erase) (a₆ : Absolute.{0} ψ₆.code.erase)
    (ref : ReflexiveCode.{0} ψ₂) : Derives ZFC (reduction ψ₀ ψ₂ ψ₄ ψ₆) := by
  apply Values.derive_on_countable_grounds
  intro M C enum surj η
  apply (reduction_sat_l ψ₀ ψ₂ ψ₄ ψ₆ (pairing C) C.1 η).mpr
  intro w γ θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇ cfg
    D V b α c₀ N₀ L₀ c₂ N₂ c₄ N₄ L₄ c₆ N₆ L₆
  exact reduce C enum surj a₀ a₂ a₄ a₆ ref cfg

end Submatrix
end InfinitaryCombinatorics.CountableSupport
