import HullSchedule

/-! Simultaneous control of four pairs of cardinal characteristics. -/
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
variable {θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇ : M.Domain}
variable {D₀ E₀ Q₀ R₀ D₂ E₂ Q₂ R₂ D₄ E₄ Q₄ R₄ D₆ E₆ Q₆ R₆ : M.Domain}

/-- One set H works for all twelve orders and all operations
encoded by F. The seed can include γ many names for reals. -/
theoremₛ simultaneous (schedule : Schedule_d pairs w γ θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇)
    (r : Rule_d pairs w F) (seed : card A γ)
    (s₀ : Triple_d pairs α θ₀ θ₁ D₀ E₀ Q₀ R₀)
    (s₂ : Triple_d pairs θ₁ θ₂ θ₃ D₂ E₂ Q₂ R₂)
    (s₄ : Triple_d pairs θ₃ θ₄ θ₅ D₄ E₄ Q₄ R₄)
    (s₆ : Triple_d pairs θ₅ θ₆ θ₇ D₆ E₆ Q₆ R₆) :
    ∃ H, card H γ ∧ M.MemberSubset A H ∧ Stable_d pairs w F H ∧
      Marks_d pairs α θ₀ ℓ₁ ℓ₀ D₀ E₀ Q₀ R₀ H ∧
      Marks_d pairs θ₁ θ₂ ℓ₃ ℓ₂ D₂ E₂ Q₂ R₂ H ∧
      Marks_d pairs θ₃ θ₄ ℓ₅ ℓ₄ D₄ E₄ Q₄ R₄ H ∧
      Marks_d pairs θ₅ θ₆ ℓ₇ ℓ₆ D₆ E₆ Q₆ R₆ H := by
  obtain_dep ⟨ts,z,eq,fit,p₀,p₂,p₄,p₆⟩ := positions Z schedule α
  have all := Across.and Z (Across.seed Z (A := A) (ts := ts ++ [z])
    (fun s hs => compose_size Z seed (fit s hs)))
    (Across.and Z (reached Z p₀ s₀) (Across.and Z (reached Z p₂ s₂)
      (Across.and Z (reached Z p₄ s₄) (reached Z p₆ s₆))))
  obtain_dep ⟨hs,H,⟨base,b₀,b₂,b₄,b₆⟩,meet,st,sh⟩ := realize_rounds Z ts z all r
  exact ⟨H,eq ▸ sh,fun x hx => (meet x).mpr (fun U hu => base U hu x hx),st,
    read_marks Z b₀ meet,read_marks Z b₂ meet,read_marks Z b₄ meet,read_marks Z b₆ meet⟩

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate Simultaneous_d / simultaneous_m () bound in M using I, hE :=
  ⟪∀ w γ θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇ F A α,
    Schedule_d(w,γ,θ₀,θ₁,θ₂,θ₃,θ₄,θ₅,θ₆,θ₇,ℓ₀,ℓ₁,ℓ₂,ℓ₃,ℓ₄,ℓ₅,ℓ₆,ℓ₇) →
    Rule_d(w,F) → Formula.satisfies_cardinalLessOrEqual_iff(A,γ) →
    ∀ D₀ E₀ Q₀ R₀ D₂ E₂ Q₂ R₂ D₄ E₄ Q₄ R₄ D₆ E₆ Q₆ R₆,
      Triple_d(α,θ₀,θ₁,D₀,E₀,Q₀,R₀) →
      Triple_d(θ₁,θ₂,θ₃,D₂,E₂,Q₂,R₂) →
      Triple_d(θ₃,θ₄,θ₅,D₄,E₄,Q₄,R₄) →
      Triple_d(θ₅,θ₆,θ₇,D₆,E₆,Q₆,R₆) →
    ∃ H, Formula.satisfies_cardinalLessOrEqual_iff(H,γ) ∧ A ⊆ H ∧ Stable_d(w,F,H) ∧
      Marks_d(α,θ₀,ℓ₁,ℓ₀,D₀,E₀,Q₀,R₀,H) ∧
      Marks_d(θ₁,θ₂,ℓ₃,ℓ₂,D₂,E₂,Q₂,R₂,H) ∧
      Marks_d(θ₃,θ₄,ℓ₅,ℓ₄,D₄,E₄,Q₄,R₄,H) ∧
      Marks_d(θ₅,θ₆,ℓ₇,ℓ₆,D₆,E₆,Q₆,R₆,H)⟫

noncomputable def simultaneousLaw : Sentence := ⟨simultaneous_m,simultaneous_m_freeClosed⟩

/-- The simultaneous intersection argument for four pairs of
invariants, independent of the forcing producing the input orders. -/
theoremₛ derives_simultaneous : Derives ZFC simultaneousLaw := by
  apply Values.derive_on_countable_grounds
  intro M C _ _ η
  apply (simultaneous_sat_l (pairing C) C.1 η).mpr
  intro w γ θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇ F A α cfg r seed
    D₀ E₀ Q₀ R₀ D₂ E₂ Q₂ R₂ D₄ E₄ Q₄ R₄ D₆ E₆ Q₆ R₆
  exact simultaneous C cfg r seed

end Submatrix
end InfinitaryCombinatorics.CountableSupport
