import MixedRegular
import PredictionRandom

/-! Apply the density, centered and measured estimates in their respective cardinal ranges. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Preliminary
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
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
variable {π ℓ ν₀ ν₁ ν₂ ν₃ θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ : M.Domain}
local_alias "key" => Matrix.Triple_d M
variable {P₀ R₀ T₀ B₀ A₀ Q₀ F₀ V₀ D₀ G₀ S₀ W₀ U₀ J₀ K₀ X₀ Y₀ L₀ H₀ N₀ E₀ : M.Domain}
open Prediction

/-- The numerical cutoff depends on which tests one wants to preserve.
For the two narrower ranges, compactness or the measure estimate will
be needed on some of the factors. -/
def Mode (I₀ : kpair_convention_l.Interpretation M) (w μ ρ ℓ κ X : M.Domain) : Prop :=
  M.mem μ κ ∨ (M.mem ρ κ ∧ Prefixes I₀ w X) ∨
    (M.mem ℓ κ ∧ ∃ h, M.IsSetFunctionFromTo I₀ h w w ∧ Widths_d I₀ w h X)

theoremₛ image_mode {K₁ : Structure.{u}} (C₁ : K₁.Models ZFC)
    (e₀ : M.Domain → K₁.Domain) (inj : Function.Injective e₀)
    (full : ∀ a y, K₁.mem y (e₀ a) ↔ ∃ t, M.mem t a ∧ e₀ t = y)
    (hw : M.IsOmega w) (mode : Mode pairs w μ ρ ℓ κ X) :
    Mode (pairing C₁) (e₀ w) (e₀ μ) (e₀ ρ) (e₀ ℓ) (e₀ κ) (e₀ X) := by
  have mem {a b} : M.mem a b → K₁.mem (e₀ a) (e₀ b) := (image_member_l e₀ inj full).mpr
  rcases mode with lt | ⟨lt,code⟩ | ⟨lt,h,fh,code⟩
  · exact .inl (mem lt)
  · exact .inr (.inl ⟨mem lt,image_prefixes Z C₁ e₀ inj full hw code⟩)
  exact .inr (.inr ⟨mem lt,e₀ h,image_function_l e₀ inj full fh,
    image_widths Z C₁ e₀ inj full hw fh code⟩)

def Density (I₀ : kpair_convention_l.Interpretation M) (P Q ν : M.Domain) : Prop :=
  ∃ U, Dense_set_d M P Q P U ∧ M.CardinalLessOrEqual I₀ U ν

theoremₛ fits (hw : M.IsOmega w) (lt : M.mem ℓ ρ) (rm : M.mem ρ μ)
    (tar : Target_d pairs w κ) (mode : Mode pairs w μ ρ ℓ κ X)
    (pre : Preord_d M P Q)
    (estimate : Density pairs P Q ℓ ∨
      (Density pairs P Q ρ ∧ Measured_d pairs w P Q) ∨
      (Density pairs P Q μ ∧ Centered.Sigma_d pairs w P Q)) :
    Prediction.Good_d M w κ X P Q := by
  have by_size {ξ} (n : M.mem ξ κ) (s : Density pairs P Q ξ) : Prediction.Good_d M w κ X P Q := by
    obtain_dep ⟨U,du,sz⟩ := s
    exact dense_good Z tar.1 n pre du sz
  have down {x y} (xy : M.mem x y) (yk : M.mem y κ) := tar.1.1.1.transitive y yk x xy
  rcases estimate with sz | ⟨sz,mass⟩ | ⟨sz,center⟩
  · apply by_size _ sz
    rcases mode with h | h | h
    · exact down lt (down rm h)
    · exact down lt h.1
    exact h.1
  · rcases mode with h | h | ⟨_,_,fh,code⟩
    · exact by_size (down rm h) sz
    · exact by_size h.1 sz
    exact measured_good Z hw tar pre mass fh code
  rcases mode with h | h | ⟨_,_,fh,code⟩
  · exact by_size h sz
  · exact centered_good Z hw tar pre center (prefix_tests Z h.2).2
  exact centered_good Z hw tar pre center (width_tests Z hw fh code).2

end Guardrail.Preliminary
end InfinitaryCombinatorics.CountableSupport
