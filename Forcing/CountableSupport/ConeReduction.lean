import ConeFour
import HullSimultaneous

/-! Simultaneous reduction of a preliminary forcing to size at most γ. -/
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
variable {c₀ N₀ L₀ c₂ N₂ c₄ N₄ L₄ c₆ N₆ L₆ : M.Domain}
variable {ψ₀ ψ₂ ψ₄ ψ₆ : BinarySchema 1}

/-- Choose a single complete ccc suborder, preserving the
continuum witnesses while reducing all four pairs at once. -/
theoremₛ reduce (enum : Nat → M.Domain) (surj : Function.Surjective enum)
    (a₀ : Absolute.{u} ψ₀.code.erase) (a₂ : Absolute.{u} ψ₂.code.erase)
    (a₄ : Absolute.{u} ψ₄.code.erase) (a₆ : Absolute.{u} ψ₆.code.erase)
    (ref : ReflexiveCode.{u} ψ₂)
    (cfg : Schedule_d pairs w γ θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇)
    (data : Initial_d pairs ψ₀ ψ₂ ψ₄ ψ₆ w D V b α θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇
      c₀ N₀ L₀ c₂ N₂ c₄ N₄ L₄ c₆ N₆ L₆) :
    ∃ B R, RegularPart_d pairs w D V B R ∧ card B γ ∧
      M.mem b B ∧ (∀ p, M.mem p B → ent p b R) ∧
      Result_d (M := M) ψ₀ ψ₂ ψ₄ ψ₆ B R b w γ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇
        c₀ N₀ L₀ c₂ N₂ c₄ N₄ L₄ c₆ N₆ L₆ := by
  obtain ⟨O,cc,hb,top,h₀,h₂,h₄,h₆⟩ := data
  obtain_dep ⟨D₀,E₀,Q₀,R₀,p₀⟩ := h₀
  obtain_dep ⟨D₂,E₂,Q₂,R₂,p₂⟩ := h₂
  obtain_dep ⟨D₄,E₄,Q₄,R₄,p₄⟩ := h₄
  obtain_dep ⟨D₆,E₆,Q₆,R₆,p₆⟩ := h₆
  have keep := cfg
  obtain ⟨t₀,t₁,t₂,t₃,t₄,t₅,t₆,t₇,t₈,_⟩ := keep
  have hw := t₀.1
  have inf := t₈.2.2.1
  have u₀ := triple_control Z enum surj hw O cc hb top a₀ t₀.2.2.1.2 t₁.2.2.1.2 p₀
  have u₂ := triple_control Z enum surj hw O cc hb top a₂ t₂.2.2.1.2 t₃.2.2.1.2 p₂
  have u₄ := triple_control Z enum surj hw O cc hb top a₄ t₄.2.2.1.2 t₅.2.2.1.2 p₄
  have u₆ := triple_control Z enum surj hw O cc hb top a₆ t₆.2.2.1.2 t₇.2.2.1.2 p₆
  have len : card γ θ₂ := wider Z t₂ (wider Z t₃ (wider Z t₄
    (wider Z t₅ (wider Z t₆ (wider Z t₇ (reflexive_size Z _))))))
  have row := p₂.2.2.1
  have long := climb Z hw O cc hb top p₂.1 inf.1.1 inf.2 row.2.2.1
    (fun A sub sm => row.2.2.2.1 A sub (compose_size Z sm len)) p₂.2.2.2.2.1
  obtain_dep ⟨A,sa,ba,list⟩ := seed Z enum surj hw O hb a₂ p₂.1 inf long
  obtain_dep ⟨G,rg,laws⟩ := Controls.and Z hw list
    (Controls.and Z hw (Controls.and Z hw u₀ u₂) (Controls.and Z hw u₄ u₆))
  obtain_dep ⟨J,rj,orderLaw⟩ := order_rule Z hw (omega_size Z hw) O cc
  obtain_dep ⟨F,r,split⟩ := combine Z hw (omega_size Z hw) rg rj
  obtain_dep ⟨H,sh,sub,st,m₀,m₂,m₄,m₆⟩ :=
    simultaneous Z cfg r sa p₀.2.2.1 p₂.2.2.1 p₄.2.2.1 p₆.2.2.1
  obtain ⟨sg,sj⟩ := (split H).mp st
  obtain ⟨retain,⟨v₀,v₂⟩,v₄,v₆⟩ := laws H sg
  obtain_dep ⟨B,tr⟩ := trace Z D H
  obtain_dep ⟨R,reg⟩ := orderLaw H sj B tr
  have bb := (tr b).mpr ⟨hb,sub b ba⟩
  have bt i (hi : M.mem i B) := (reg.1.2 i b).mpr ⟨hi,bb,top i (reg.1.1 i hi)⟩
  have size : card B γ := subset_size Z (fun x hx => ((tr x).mp hx).2) sh
  refine ⟨B,R,reg,size,bb,bt,?_,?_,?_,?_,?_⟩
  · exact forces_continuum Z enum surj hw reg.2.1 reg.2.2.1 bb bt ref inf
      t₈.2.2.2.2.1 size p₂.1 (retain sub B R tr reg)
  · exact forces_values Z enum surj hw reg.2.1 reg.2.2.1 bb bt
      (target_of Z t₁) (target_of Z t₀) (v₀ B R _ _ tr reg bb m₀)
  · exact forces_values Z enum surj hw reg.2.1 reg.2.2.1 bb bt
      (target_of Z t₃) (target_of Z t₂) (v₂ B R _ _ tr reg bb m₂)
  · exact forces_values Z enum surj hw reg.2.1 reg.2.2.1 bb bt
      (target_of Z t₅) (target_of Z t₄) (v₄ B R _ _ tr reg bb m₄)
  · exact forces_values Z enum surj hw reg.2.1 reg.2.2.1 bb bt
      (target_of Z t₇) (target_of Z t₆) (v₆ B R _ _ tr reg bb m₆)

end Submatrix
end InfinitaryCombinatorics.CountableSupport
