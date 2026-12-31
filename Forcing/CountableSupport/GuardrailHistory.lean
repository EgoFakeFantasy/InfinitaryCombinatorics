import GuardrailSchedule
import GuardrailAssembly
import GuardrailGrading

/-! At a partial schedule, use the catalogs for the final length, restricting only their support bounds. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail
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
open FilterZF Stem.Limit
variable {test : M.Domain → M.Domain → Prop}
    (hw : M.IsOmega w) (fixed₀ : Fixed_d pairs w b δ P Y A H W E T Q B)
    (s₀ : Schedule pairs w b α S test) (pass : ∀ U x, test U x → Install_d pairs w b t P H B U x)
include hw fixed₀ s₀ pass

theoremₛ scheduled_along (succ : M.SuccessorOf δ α) (it : Run pairs w b δ S F G) :
    Along_d pairs w b t P E H T Q δ F G := by
  obtain ⟨family,sel,rows,⟨C,static,_,paint⟩,_,tables⟩ := fixed₀
  intro h hh
  obtain_dep ⟨X,K,J,pick,cat,ans,sheet⟩ := tables h hh
  exact ⟨X,J,K,cat,sheet,rooted Z rows paint static cat family hh sel hw ans,
    scheduled_steps Z hw s₀ pass succ it hh pick⟩

theoremₛ scheduled_prefix (succ : M.SuccessorOf β α) (incl : M.MemberSubset β δ)
    (it : Run pairs w b β S F G) (hd : ent α D F) (hv : ent α V G)
    (hh : M.mem h H) (pick : Pick_d M B h X K J) :
    Fair_d pairs w α b t P D V X K J ∧ Display_d pairs w b t P D V := by
  obtain ⟨family,sel,rows,⟨C,static,_,paint⟩,plan,tables⟩ := fixed₀
  obtain_dep ⟨X',K',J',other,cat,ans,sheet⟩ := tables h hh
  obtain ⟨rfl,rfl,rfl⟩ := pick_unique plan pick other
  have root := rooted Z rows paint static cat family hh sel hw ans
  have thin' : Thin_d pairs w β X J := by
    intro y hy k hk
    obtain_dep ⟨L,fl,l⟩ := trials_thin Z hw rows paint cat sheet y hy k hk
    exact ⟨L,fl,fun a key i hi => l a key i (incl i hi)⟩
  have small' : Rooted_d pairs w β X K P := by
    intro y hy
    obtain ⟨⟨L,fl,l⟩,uniq⟩ := root y hy
    exact ⟨⟨L,fl,fun i hi => l i (incl i hi)⟩,fun i hi => uniq i (incl i hi)⟩
  have sc := scheduled_steps Z hw s₀ pass succ it hh pick
  have ha := succ.predecessor_mem
  exact ⟨(maintain Z hw it.1 it.2.1 thin' sc ha D V hd hv).2.2,
    (prepared Z hw it.1 it.2.1 thin' sc small' ha D V hd hv).1⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
