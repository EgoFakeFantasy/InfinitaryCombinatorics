import PreliminaryForcing
import DiagramSuborder

/-! The four lower bounds and eight LCU families needed from a preliminary iteration. -/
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
/-- The top LCU order can be taken to be the immediate successor
of θ₀. No closure under θ₀-powers is needed for this last order. -/
set_predicate Levels_d / levels_m (w α θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇) in M using I :=
  ⟪Formula.satisfies_isOmega_iff(w) ∧
    hartogs_sat_l(α,θ₀) ∧
    Larger_d(w,θ₁,θ₀) ∧
    Larger_d(w,θ₂,θ₁) ∧
    Larger_d(w,θ₃,θ₂) ∧
    Larger_d(w,θ₄,θ₃) ∧
    Larger_d(w,θ₅,θ₄) ∧
    Larger_d(w,θ₆,θ₅) ∧
    Larger_d(w,θ₇,θ₆) ∧
    Formula.satisfies_isInfiniteCardinal_iff(w,θ₇) ∧
    Formula.satisfies_isRegularCardinal_iff(θ₇) ∧ w ∈ θ₇⟫

variable (hE : Extensional M) in
set_predicate Input_d / input_m (w α θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ D V b) in M using I, hE :=
  ⟪cond_order_sat_l(D,V,D) ∧ ccc_sat_l(w,D,V,D) ∧ b ∈ D ∧
    (∀ p ∈ D, entry_sat_l(p,b,V)) ∧ ∃ N c h, Layout_d(w,N,c,h) ∧
    ForcesBand_d[difference] (D,V,b,w,N,N,α,θ₀,θ₁) ∧
    ForcesBand_d[domination] (D,V,b,w,N,N,θ₁,θ₂,θ₃) ∧
    ForcesBand_d[avoidance] (D,V,b,c,N,w,θ₃,θ₄,θ₅) ∧
    ForcesBand_d[localization] (D,V,b,h,N,N,θ₅,θ₆,θ₇)⟫
end

theoremₛ levels (p : Preparation_d pairs α w γ θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇) :
    ∃ κ, Levels_d pairs w κ θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ := by
  obtain ⟨⟨s₀,s₁,s₂,s₃,s₄,s₅,s₆,s₇,s₈,_⟩,_,r₀,r₁,r₂,r₃,r₄,r₅,r₆,r₇⟩ := p
  obtain_dep ⟨κ,nxt⟩ := ZF.exists_hartogsNumber zf pairs θ₀
  refine ⟨κ,s₀.1,nxt,
    ⟨r₀,s₀.2.2.1,s₀.2.2.2.1,s₀.2.2.2.2.1⟩,
    ⟨r₁,s₁.2.2.1,s₁.2.2.2.1,s₁.2.2.2.2.1⟩,
    ⟨r₂,s₂.2.2.1,s₂.2.2.2.1,s₂.2.2.2.2.1⟩,
    ⟨r₃,s₃.2.2.1,s₃.2.2.2.1,s₃.2.2.2.2.1⟩,
    ⟨r₄,s₄.2.2.1,s₄.2.2.2.1,s₄.2.2.2.2.1⟩,
    ⟨r₅,s₅.2.2.1,s₅.2.2.2.1,s₅.2.2.2.2.1⟩,
    ⟨r₆,s₆.2.2.1,s₆.2.2.2.1,s₆.2.2.2.2.1⟩,
    s₇.2.2.1,r₇,?_⟩
  exact r₇.1.1.transitive γ s₇.2.2.2.1 w s₈.2.2.2.1

theoremₛ preliminary (enum : Nat → M.Domain) (surj : Function.Surjective enum)
    (lvl : Levels_d pairs w α θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇)
    (run : Input_d pairs w α θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ D V b) :
    Preliminary_d pairs w α θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ D V b := by
  obtain ⟨hw,a,r₀,r₁,r₂,r₃,r₄,r₅,r₆,r₇,_⟩ := lvl
  obtain_dep ⟨O,cc,hb,top,N,c,h,layout,f₀,f₂,f₄,f₆⟩ := run
  have ha : M.IsHartogsNumber pairs α θ₀ := a
  have reg := ZFC.hartogs_regular_l pairs Z hw r₀.2.1 ha
  have lt := (ha.2 θ₀ r₀.1.1.1).mpr (reflexive_size Z θ₀)
  have sw := reflexive_size Z w
  have sn := ZF.countable_product_l pairs zf hw sw sw layout.2.1
  exact ⟨N,c,h,layout,O,cc,hb,top,
    supply Z enum surj O hb top hw cc sn sn reg r₀.1 r₁.2.1 lt r₀.2.2.1
      (read_band Z O hb top f₀),
    supply Z enum surj O hb top hw cc sn sn r₁.1 r₂.1 r₃.2.1 r₁.2.2.1 r₂.2.2.1
      (read_band Z O hb top f₂),
    supply Z enum surj O hb top hw cc sn sw r₃.1 r₄.1 r₅.2.1 r₃.2.2.1 r₄.2.2.1
      (read_band Z O hb top f₄),
    supply Z enum surj O hb top hw cc sn sn r₅.1 r₆.1 r₇ r₅.2.2.1 r₆.2.2.1
      (read_band Z O hb top f₆)⟩

end DiagramCodes
end InfinitaryCombinatorics.CountableSupport
