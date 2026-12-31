import MaximumTargets
import PreliminaryLevels

/-! Reduce prescribed Cichoń values to the preliminary matrix in object ZFC. -/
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
section
variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M)

set_predicate Inputs_d / inputs_m () bound in M using I, hE :=
  ⟪∀ w α θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇, Levels_d(w,α,θ₀,θ₁,θ₂,θ₃,θ₄,θ₅,θ₆,θ₇) →
    ∃ D V b, Input_d(w,α,θ₀,θ₁,θ₂,θ₃,θ₄,θ₅,θ₆,θ₇,D,V,b)⟫

set_predicate Construction_d / construction_m () bound in M using I, hE :=
  ⟪∀ w γ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇, Targets_d(w,γ,ℓ₀,ℓ₁,ℓ₂,ℓ₃,ℓ₄,ℓ₅,ℓ₆,ℓ₇) →
    ∃ B R b, Built_d(w,γ,ℓ₀,ℓ₁,ℓ₂,ℓ₃,ℓ₄,ℓ₅,ℓ₆,ℓ₇,B,R,b)⟫

set_predicate ReductionLaw_d / reductionLaw_m () bound in M using I, hE :=
  ⟪Inputs_d() → Construction_d()⟫
end

noncomputable def inputs : Sentence := ⟨inputs_m,inputs_m_freeClosed⟩
noncomputable def construction : Sentence := ⟨construction_m,construction_m_freeClosed⟩
noncomputable def reductionLaw : Sentence := ⟨reductionLaw_m,reductionLaw_m_freeClosed⟩

/-- The order of the quantifiers is important. First the intermediate
cardinals are calculated from the targets, then the preliminary order
is built, and only then a single complete suborder is chosen. -/
theoremₛ construct (enum : Nat → M.Domain) (surj : Function.Surjective enum)
    (init : Inputs_d pairs) : Construction_d pairs := by
  intro w γ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇ goal
  obtain_dep ⟨_,θ₀,θ₁,θ₂,θ₃,θ₄,θ₅,θ₆,θ₇,data⟩ := prepare Z goal
  obtain_dep ⟨α,lvl⟩ := levels Z data
  obtain_dep ⟨D,V,b,run⟩ := init w α θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ lvl
  obtain_dep ⟨B,R,_,done'⟩ := suborder Z enum surj data.1 (preliminary Z enum surj lvl run)
  exact ⟨B,R,b,done'⟩

theoremₛ derives_maximumReduction : Derives ZFC reductionLaw := by
  apply Values.derive_on_countable_grounds
  intro M C enum surj η
  exact (reductionLaw_sat_l (pairing C) C.1 η).mpr (construct C enum surj)

theoremₛ construction_of_inputs (proof : Derives ZFC inputs) : Derives ZFC construction := by
  apply Values.derive_on_countable_grounds
  intro M C enum surj η
  have sat := FirstOrderSemantics.sound_l C proof
  rw [Structure.satisfiesSentence_iff] at sat
  apply (construction_sat_l (pairing C) C.1 η).mpr
  apply construct C enum surj
  exact (inputs_sat_l (pairing C) C.1 (Definable.nilEnv (η.free 0))).mp (sat (fun _ => η.free 0))

end DiagramCodes
end InfinitaryCombinatorics.CountableSupport
