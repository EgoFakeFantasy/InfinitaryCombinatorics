import GuardrailCharged
import GuardrailMarks

/-! Pass the ground finite-hit condition through a full generic embedding. -/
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
variable {K₀ : Structure.{u}} (zK : K₀.Models ZFC) (e₀ : M.Domain → K₀.Domain)
    (inj : Function.Injective e₀)
    (full : ∀ a y, K₀.mem y (e₀ a) ↔ ∃ x, M.mem x a ∧ e₀ x = y)
    (O : order D V D) (gen : Generic_d M D V D Ω)
    {G₀ : K₀.Domain} (read : ∀ x, K₀.mem x G₀ ↔ ∃ p, Ω p ∧ e₀ p = x)

include inj full O gen read

/-- In every generic extension all active hit sets at this prefix
are contained in one free ultrafilter. -/
theoremₛ charge_generic (hw : M.IsOmega w) (nat : K₀.IsOmega (e₀ w))
    (req : Requests_d pairs w D V X L T) :
    ∃ U₀, Charged_d (pairing zK) (e₀ w) (e₀ X) (e₀ L) (e₀ T) G₀ U₀ := by
  apply charge zK nat
  intro A ax fa active
  obtain_dep ⟨B,bx,fb,rfl⟩ := Mad.Blocks.finite_pull Z zK e₀ inj full hw nat ax fa
  have mem {x y} : K₀.mem (e₀ x) (e₀ y) ↔ M.mem x y := image_member_l e₀ inj full
  obtain_dep ⟨p,gp,all⟩ := in_limits Z zK e₀ inj full O gen read nat fb req.1 (by
    intro y hy
    obtain_dep ⟨s,hs,ys⟩ := active (e₀ y) (mem.mpr hy)
    obtain_dep ⟨p,gp,rfl⟩ := (read s).mp hs
    exact ⟨p,gp,(image_entry_iff_l e₀ inj full (KP.exists_pair kp) zK.1 y p L).mpr ys⟩)
  intro i hi
  obtain ⟨n,hn,rfl⟩ := (full w i).mp hi
  obtain_dep ⟨q,gq,k,hk,nk,hit⟩ := meet_round Z O gen req bx fb gp all hn
  refine ⟨e₀ k,mem.mpr hk,mem.mpr nk,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := (full B x).mp hx
  exact ⟨e₀ q,(read _).mpr ⟨q,gq,rfl⟩,(image_mark Z zK e₀ inj full).mpr (hit y hy)⟩

include Z zK in
theoremₛ hits_together (nat : K₀.IsOmega (e₀ w)) (fa : fin w A)
    (down : Persistent_d M D V T)
    (each : ∀ y, M.mem y A → ∃ p, K₀.mem p G₀ ∧ Bounding.Mark_d K₀ (e₀ T) (e₀ y) (e₀ k) p) :
    ∃ s, Ω s ∧ ∀ y, M.mem y A → Bounding.Mark_d M T y k s := by
  apply in_hits Z zK e₀ inj full O gen read nat fa down
  intro y hy
  obtain_dep ⟨q,gq,m⟩ := each y hy
  obtain_dep ⟨p,gp,rfl⟩ := (read q).mp gq
  exact ⟨p,gp,(image_mark Z zK e₀ inj full).mp m⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
