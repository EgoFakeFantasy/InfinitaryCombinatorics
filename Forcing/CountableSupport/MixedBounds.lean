import MixedSlots
import MixedAnswers

/-! Read all four bounding estimates on arbitrary small internal families of the final model. -/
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
open DiagramCodes

variable (row : Frame pairs w α μ ν θ ρ ℓ c N b π δ L P o Y A H W E T Q B J g R t K Q₀ L₀ S F G)
include row
variable (hd : ent π D F) (hv : ent π V G)
    (gen : Generic_d M D V D Ω) (ez : (large).Models ZFC)
    (e : M.Domain → (large).Domain) (chk : ∀ a s, Check_d M b a s → Qval_d M D V D Ω s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ z, M.mem z a ∧ e z = y)
    (inj : Function.Injective e)
include hd hv gen chk full inj ez
local_alias "op" => kpair_interpretation_l (large) (And.left ez)
  (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))

theoremₛ Frame.bounds {P₁ h₁ J₁ : (large).Domain}
    (hw : (large).IsOmega (e w)) (power : (large).IsPowerSetOf P₁ (e w))
    (fh : (large).IsSetFunctionFromTo (op) h₁ (e w) (e w))
    (grow : WidthCoding.Diverges (large) (e w) h₁) :
    (WidthCoding.functions (op) (e w) (fun x y => ¬ Stem.Matches_d (large) (e w) x y)).dual.Below
      (op) (e ν) ∧
    (WidthCoding.functions (op) (e w) (Values.Eventually_d (large) (e w))).dual.Below
      (op) (e θ) ∧
    (outside (op) (e w) P₁ (e c) J₁).dual.Below (op) (e ρ) ∧
    (localSystem (op) (e w) h₁).dual.Below (op) (e ℓ) := by
  have scale := row.scale
  have rv := scale.iv.1.1.transitive θ scale.tv ρ scale.rt
  have lv := scale.iv.1.1.transitive ρ rv ℓ scale.lr
  have lt := scale.it.1.1.transitive ρ scale.rt ℓ scale.lr
  refine ⟨?_,?_,?_,?_⟩
  · intro U size real
    obtain_dep ⟨s,inc,ans⟩ := Frame.answers Z row hd hv gen ez e chk full inj
      (ξ := ν) (.inl rfl) size real
    rcases ans with ⟨_,x,fx,avoid⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩
    · refine ⟨x,fx,?_⟩
      intro f hf bad
      obtain_dep ⟨j,jf⟩ := inc f hf
      apply bad
      intro m
      apply avoid j f jf
      intro n hn
      obtain_dep ⟨k,hk,nk,u,hu,ku,kv⟩ := m n hn
      exact ⟨k,hk,nk,u,hu,kv,ku⟩
    · exact (nz Z scale.tv bad.symm).elim
    · exact (nz Z rv bad.symm).elim
    exact (nz Z lv bad.symm).elim
  · intro U size real
    obtain_dep ⟨s,inc,ans⟩ := Frame.answers Z row hd hv gen ez e chk full inj
      (ξ := θ) (.inr (.inl rfl)) size real
    rcases ans with ⟨bad,_⟩ | ⟨_,x,fx,dom⟩ | ⟨bad,_⟩ | ⟨bad,_⟩
    · exact (nz Z scale.tv bad).elim
    · refine ⟨x,fx,?_⟩
      intro f hf bad
      obtain_dep ⟨j,jf⟩ := inc f hf
      exact bad (dom j f jf)
    · exact (nz Z scale.rt bad.symm).elim
    exact (nz Z lt bad.symm).elim
  · intro U size real
    obtain_dep ⟨s,inc,ans⟩ := Frame.answers Z row hd hv gen ez e chk full inj
      (ξ := ρ) (.inr (.inr (.inl rfl))) size real
    rcases ans with ⟨bad,_⟩ | ⟨bad,_⟩ | ⟨_,x,xw,skip⟩ | ⟨bad,_⟩
    · exact (nz Z rv bad).elim
    · exact (nz Z scale.rt bad).elim
    · refine ⟨x,(power x).mpr xw,?_⟩
      intro f hf bad
      obtain_dep ⟨j,jf⟩ := inc f hf
      exact bad (skip j f jf J₁)
    exact (nz Z scale.lr bad.symm).elim
  apply local_bound ez hw (image_product_l e inj full row.box) fh grow
    (image_ordinal_l e inj full Z.1 (internal_foundation_l (row.sys.stages _ _ _ hd hv).order
      zf gen) scale.il.1.1)
  intro U size real
  obtain_dep ⟨s,inc,ans⟩ := Frame.answers Z row hd hv gen ez e chk full inj
    (ξ := ℓ) (.inr (.inr (.inr rfl))) size real
  rcases ans with ⟨bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ | ⟨_,hit⟩
  · exact (nz Z lv bad).elim
  · exact (nz Z lt bad).elim
  · exact (nz Z scale.lr bad).elim
  exact ⟨s,inc,hit⟩

end Guardrail.Preliminary
end InfinitaryCombinatorics.CountableSupport
