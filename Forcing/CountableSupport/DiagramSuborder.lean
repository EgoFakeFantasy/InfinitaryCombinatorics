import DiagramAssertion

/-! A complete ccc suborder forcing the entire prescribed diagram. -/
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

section
variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M)

/-- The initial forcing only has to provide cones. No forcing
statement on the sizes of any of the invariants is an input. -/
set_predicate Preliminary_d / preliminary_m
    (w α θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ D V b) in M using I, hE :=
  ⟪∃ N c h, Layout_d(w,N,c,h) ∧
    Initial_d[difference,domination,avoidance,localization]
      (w,D,V,b,α,θ₀,θ₁,θ₂,θ₃,θ₄,θ₅,θ₆,θ₇,w,N,N,w,N,c,N,w,h,N,N)⟫

set_predicate Built_d / built_m
    (w γ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇ B R b) in M using I, hE :=
  ⟪cond_order_sat_l(B,R,B) ∧ ccc_sat_l(w,B,R,B) ∧ b ∈ B ∧
    (∀ p ∈ B, entry_sat_l(p,b,R)) ∧ Formula.satisfies_cardinalLessOrEqual_iff(B,γ) ∧
    ForcesChart_d(B,R,b,w,γ,ℓ₀,ℓ₁,ℓ₂,ℓ₃,ℓ₄,ℓ₅,ℓ₆,ℓ₇)⟫
end

theoremₛ suborder (enum : Nat → M.Domain) (surj : Function.Surjective enum)
    (cfg : Schedule_d pairs w γ θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇)
    (start : Preliminary_d pairs w α θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ D V b) :
    ∃ B R, RegularPart_d pairs w D V B R ∧ Built_d pairs w γ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇ B R b := by
  obtain_dep ⟨N,c,h,params,data⟩ := start
  obtain_dep ⟨B,R,reg,sz,bb,bt,res⟩ :=
    Submatrix.reduce Z enum surj abs_difference abs_domination abs_avoidance abs_localization
      reflexive cfg data
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,l₃,mid,u₂,_⟩ := cfg
  exact ⟨B,R,reg,reg.2.1,reg.2.2.1,bb,bt,sz,
    forces_chart Z enum surj reg.2.1 bb bt params (fun i hi => mid i (l₃ i hi))
      (fun i hi => u₂ i (mid i hi)) res⟩

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate SuborderLaw_d / suborderLaw_m () bound in M using I, hE :=
  ⟪∀ w γ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇, Targets_d(w,γ,ℓ₀,ℓ₁,ℓ₂,ℓ₃,ℓ₄,ℓ₅,ℓ₆,ℓ₇) →
    (∃ N c h, Layout_d(w,N,c,h)) ∧
    (∃ α θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇,
      Preparation_d(α,w,γ,θ₀,θ₁,θ₂,θ₃,θ₄,θ₅,θ₆,θ₇,ℓ₀,ℓ₁,ℓ₂,ℓ₃,ℓ₄,ℓ₅,ℓ₆,ℓ₇)) ∧
    ∀ α θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ D V b,
    Schedule_d(w,γ,θ₀,θ₁,θ₂,θ₃,θ₄,θ₅,θ₆,θ₇,ℓ₀,ℓ₁,ℓ₂,ℓ₃,ℓ₄,ℓ₅,ℓ₆,ℓ₇) →
    Preliminary_d(w,α,θ₀,θ₁,θ₂,θ₃,θ₄,θ₅,θ₆,θ₇,D,V,b) →
    ∃ B R, RegularPart_d(w,D,V,B,R) ∧ Built_d(w,γ,ℓ₀,ℓ₁,ℓ₂,ℓ₃,ℓ₄,ℓ₅,ℓ₆,ℓ₇,B,R,b)⟫

noncomputable def suborderLaw : Sentence := ⟨suborderLaw_m,suborderLaw_m_freeClosed⟩

/-- The suborder step of the maximum construction with the
classical diagram, including the two category identities. -/
theoremₛ derives_suborder : Derives ZFC suborderLaw := by
  apply Values.derive_on_countable_grounds
  intro M C enum surj η
  apply (suborderLaw_sat_l (pairing C) C.1 η).mpr
  intro w γ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇ targets
  refine ⟨layout C targets.1,prepare C targets,?_⟩
  intro α θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ D V b cfg start
  exact suborder C enum surj cfg start

end DiagramCodes
end InfinitaryCombinatorics.CountableSupport
