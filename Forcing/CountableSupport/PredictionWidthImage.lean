import PredictionRows
import RandomFinite

/-! Each finite slalom response pulls back, even when the slalom itself is new. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Prediction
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
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
open Escape
local_alias "says" => Escape.Says_d M
open DiagramCodes InternalRelation
theoremₛ image_widths {K₀ : Structure.{u}} (C₀ : K₀.Models ZFC)
    (e₀ : M.Domain → K₀.Domain) (inj : Function.Injective e₀)
    (full : ∀ a y, K₀.mem y (e₀ a) ↔ ∃ t, M.mem t a ∧ e₀ t = y)
    (hw : M.IsOmega w) (fh : func h w w) (law : Widths_d pairs w h A) :
    Widths_d (pairing C₀) (e₀ w) (e₀ h) (e₀ A) := by
  have nat := image_omega_kp_l e₀ inj full zf (ZF.modelsKP (ZFC.models_zf_l C₀)) hw
  have mem {x y} : K₀.mem (e₀ x) (e₀ y) ↔ M.mem x y := image_member_l e₀ inj full
  intro i hi j ij l hl y
  obtain_dep ⟨n,m,nm,rfl,rfl⟩ := image_entry_pull_l kp C₀.1 e₀ inj full ij
  obtain ⟨d,hd,rfl⟩ := (full w l).mp hl
  have rule := law n (mem.mp hi) m nm d hd
  constructor
  · intro my
    obtain_dep ⟨z,mz,rfl⟩ := mark_value Z C₀ e₀ inj full my
    obtain_dep ⟨sub,W,rect,f,ff⟩ := (rule z).mp mz
    exact ⟨(subset_iff e₀ inj full).mpr sub,e₀ W,image_product_l e₀ inj full rect,
      e₀ f,image_injection_l e₀ inj full ff⟩
  rintro ⟨sub,T,dt,yt⟩
  obtainₛ W,rect := ⟪d × m⟫ using pairs
  have rw' : K₀.IsCartesianProduct (pairing C₀) (e₀ W) (e₀ d) (e₀ m) :=
    image_product_l e₀ inj full rect
  have eq := C₀.1.eq_of_same_members T (e₀ W) fun x => (dt x).trans (rw' x).symm
  subst T
  obtain_dep ⟨k,hk,f,ff⟩ := ZF.finite_product_l pairs zf hw ⟨d,hd,reflexive_size Z d⟩
    ⟨m,fh.output_mem_of_pairMember nm,reflexive_size Z m⟩ rect
  have small : Finite_d (pairing C₀) (e₀ w) y :=
    ⟨e₀ k,mem.mpr hk,CantorMass.trans C₀ yt ⟨e₀ f,image_injection_l e₀ inj full ff⟩⟩
  obtain_dep ⟨z,sub',tiny,rfl⟩ := Mad.Blocks.finite_pull Z C₀ e₀ inj full hw nat sub small
  exact (image_mark Z C₀ e₀ inj full).mpr ((rule z).mpr
    ⟨sub',W,rect,(RandomCode.finite_le Z C₀ e₀ inj full hw nat tiny).mp yt⟩)

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
