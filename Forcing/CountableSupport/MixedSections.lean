import BookkeepingSections
import MixedFrame

/-! Identify the exact stock in the prefix by uniqueness of the scheduled name. Every member of the new family occurs in its image. -/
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
open Bookkeeping
local_alias "key" => Matrix.Triple_d M
variable {P₀ R₀ T₀ B₀ A₀ Q₀ F₀ V₀ D₀ G₀ S₀ W₀ U₀ J₀ K₀ X₀ Y₀ L₀ H₀ N₀ E₀ : M.Domain}
local_alias "prior" => extension_l M zf B' R' B' (fun a => M.mem a B' ∧ Ω a)
local_alias "partG" => fun a => M.mem a B' ∧ Ω a

def Includes (M : Structure.{u}) (S Y : M.Domain) : Prop :=
  ∀ y, M.mem y Y → ∃ j, Entry_d M j y S

theoremₛ include_values {K₁ : Structure.{u}} (C₁ : K₁.Models ZFC)
    (ι : M.Domain → K₁.Domain) (inj : Function.Injective ι)
    (full : ∀ a y, K₁.mem y (ι a) ↔ ∃ z, M.mem z a ∧ ι z = y)
    (data : Decode_d pairs w ξ X S) {Y₁ : K₁.Domain}
    (real : ∀ f, K₁.mem f Y₁ → K₁.IsSetFunctionFromTo (pairing C₁) f (ι w) (ι w))
    (sections : ∀ f, K₁.mem f Y₁ → ∃ i, K₁.mem i (ι ξ) ∧ Bookkeeping.Section_d K₁ (ι X) i f) :
    Includes K₁ (ι S) Y₁ := by
  intro f hf
  obtain_dep ⟨i,hi,sec⟩ := sections f hf
  obtain_dep ⟨j,g,jg,rfl,rfl⟩ := Bookkeeping.recover Z C₁ ι inj full data hi (real f hf) sec
  exact ⟨ι j,(image_entry_iff_l ι inj full (KP.exists_pair kp) C₁.1 _ _ _).mp jg⟩

variable (row : Frame pairs w α μ ν θ ρ ℓ c N b π δ L P o Y A H W E T Q B J g R t K Q₀ L₀ S F G)
include row

theoremₛ Frame.include_task {e : M.Domain → (large).Domain}
    (ez : (large).Models ZFC) {Y₁ x₁ : (large).Domain}
    (real : ∀ f, f ∈ Y₁ → (large).IsSetFunctionFromTo (pairing ez) f (e w) (e w))
    (task : Task_d M J i ξ r) (vr : Qval_d M D V D Ω r x₁)
    (sections : ∀ f, f ∈ Y₁ → ∃ l, l ∈ e ξ ∧ Bookkeeping.Section_d (large) x₁ l f)
    {ι} (h : PrefixMap Z B' R' D V Ω ι) {φ : M.Domain → (prior).Domain}
    (align : ∀ x, ι (φ x) = e x)
    {x₀ s₀ : (prior).Domain} (other : Task_d M J i ζ v)
    (vv : Qval_d M B' R' B' partG v x₀)
    (data : Decode_d (pairing h.zfc) (φ w) (φ ζ) x₀ s₀) :
    ξ = ζ ∧ Includes (large) (ι s₀) Y₁ := by
  obtain ⟨rfl,rfl⟩ := row.plan.1 i ξ r ζ v task other
  have eq := qval_unique_l (h.names _ _ vv) vr
  subst x₁
  rw [← align w] at real
  rw [← align ξ] at sections
  exact ⟨rfl,include_values h.zfc ez ι h.injective h.full data real sections⟩

end Guardrail.Preliminary
end InfinitaryCombinatorics.CountableSupport
