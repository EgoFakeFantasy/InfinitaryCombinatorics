import MixedVictory

/-! Extract the remaining LCU witnesses on the same initial Cohen block, with different size thresholds. -/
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
open DiagramCodes Prediction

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

theoremₛ Frame.keep (tar : Target_d pairs w κ) : Target_d (op) (e w) (e κ) := by
  have st := row.sys.stages _ _ _ hd hv
  exact Preliminary.keep Z st.order gen (at_top st.order st.base st.top gen)
    e chk full inj ez row.scale.hw (row.cc _ _ _ hd hv) tar

theoremₛ Frame.dom_tail (sub : M.MemberSubset κ α) (tar : Target_d pairs w κ)
    (lt : M.mem θ κ) :
    Tail (op) (WidthCoding.functions (op) (e w) (Values.Eventually_d (large) (e w))) (e κ) := by
  obtain_dep ⟨_,esc⟩ := Frame.escapes Z row hd hv gen ez e chk full inj sub tar lt
  exact domination_tail ez esc

variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
include onto

theoremₛ Frame.long_tail :
    Tail (op) (WidthCoding.functions (op) (e w) (fun x y => ¬ Stem.Matches_d (large) (e w) x y))
      (e α) := by
  have hw := row.scale.hw
  obtain_dep ⟨X,code⟩ := all_matches Z hw
  have legal := match_alphabet Z (fun i hi => ⟨w,code i hi⟩)
  have nxt := row.scale.nxt
  have lt := (nxt.2 μ row.scale.im.1.1).mpr (reflexive_size Z μ)
  have tar : Target_d pairs w α := ⟨ZFC.hartogs_regular_l pairs Z hw row.scale.im nxt,
    nxt.1.transitive μ lt w row.scale.target.2⟩
  have win := Frame.victory Z row hd hv gen ez e chk full inj enum onto
    (fun _ h => h) tar legal (.inl lt)
  exact difference_tail ez (image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l ez)) hw)
    (Frame.keep Z row hd hv gen ez e chk full inj tar) (image_all Z ez e inj full code) win

theoremₛ Frame.null_tail (sub : M.MemberSubset κ α)
    (tar : Target_d pairs w κ) (lt : M.mem ρ κ)
    {P₁ : (large).Domain} (power : (large).IsPowerSetOf P₁ (e w)) :
    Tail (op) (CantorMass.membership (op) (e w) P₁).dual (e κ) := by
  have hw := row.scale.hw
  obtain_dep ⟨X,code⟩ := Prediction.prefixes Z hw
  have win := Frame.victory Z row hd hv gen ez e chk full inj enum onto
    sub tar (prefix_tests Z code).1 (.inr (.inl ⟨lt,code⟩))
  exact Prediction.null_tail ez
    (image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l ez)) hw)
    (Frame.keep Z row hd hv gen ez e chk full inj tar) power
    (image_prefixes Z ez e inj full hw code) win

theoremₛ Frame.loc_tail (sub : M.MemberSubset κ α)
    (tar : Target_d pairs w κ) (lt : M.mem ℓ κ) (fh : func h w w) :
    Tail (op) (localSystem (op) (e w) (e h)) (e κ) := by
  have hw := row.scale.hw
  obtain_dep ⟨X,code⟩ := widths Z fh
  have win := Frame.victory Z row hd hv gen ez e chk full inj enum onto
    sub tar (width_tests Z hw fh code).1 (.inr (.inr ⟨lt,h,fh,code⟩))
  exact local_tail ez (image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l ez)) hw)
    (Frame.keep Z row hd hv gen ez e chk full inj tar) (image_widths Z ez e inj full hw fh code) win

end Guardrail.Preliminary
end InfinitaryCombinatorics.CountableSupport
