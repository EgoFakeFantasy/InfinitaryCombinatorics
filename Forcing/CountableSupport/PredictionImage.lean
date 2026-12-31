import PredictionValue
import PredictionMatch

/-! Exact transport of the two matching alphabets under a full membership embedding. -/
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
open InternalRelation
variable {K₀ : Structure.{u}} (C₀ : K₀.Models ZFC)
    (e₀ : M.Domain → K₀.Domain) (inj : Function.Injective e₀)
    (full : ∀ a y, K₀.mem y (e₀ a) ↔ ∃ t, M.mem t a ∧ e₀ t = y)
include Z C₀ inj full

omit Z C₀ in
theoremₛ image_except (ex : Except_d M w x y) :
    Except_d K₀ (e₀ w) (e₀ x) (e₀ y) := by
  intro v
  constructor
  · intro hv
    obtain ⟨t,ht,rfl⟩ := (full y v).mp hv
    obtain ⟨tw,ne⟩ := (ex t).mp ht
    exact ⟨(full w _).mpr ⟨t,tw,rfl⟩,fun h => ne (inj h)⟩
  rintro ⟨hv,ne⟩
  obtain ⟨t,ht,rfl⟩ := (full w v).mp hv
  exact (full y _).mpr ⟨t,(ex t).mpr ⟨ht,fun h => ne (congrArg e₀ h)⟩,rfl⟩

theoremₛ image_choices (h : Choices_d M w A n b) :
    Choices_d K₀ (e₀ w) (e₀ A) (e₀ n) (e₀ b) := by
  have mem {x y} : K₀.mem (e₀ x) (e₀ y) ↔ M.mem x y := image_member_l e₀ inj full
  obtain_dep ⟨x,hx,xw⟩ := h.2.1
  refine ⟨(subset_iff e₀ inj full).mpr h.1,⟨e₀ x,mem.mpr hx,mem.mpr xw⟩,?_⟩
  intro d hd y
  obtain ⟨j,hj,rfl⟩ := (full w d).mp hd
  constructor
  · intro my
    obtain_dep ⟨z,mz,rfl⟩ := mark_value Z C₀ e₀ inj full my
    obtain_dep ⟨t,ht,ex⟩ := (h.2.2 j hj z).mp mz
    exact ⟨e₀ t,mem.mpr ht,image_except e₀ inj full ex⟩
  rintro ⟨t,ht,ex⟩
  obtain ⟨u,hu,rfl⟩ := (full b t).mp ht
  obtain_dep ⟨z,uz⟩ := except_one Z w u
  have eq := C₀.1.eq_of_same_members y (e₀ z) fun v =>
    (ex v).trans (image_except e₀ inj full uz v).symm
  subst y
  exact (image_mark Z C₀ e₀ inj full).mpr ((h.2.2 j hj z).mpr ⟨u,hu,uz⟩)

theoremₛ image_all (law : MatchAll_d M w A) : MatchAll_d K₀ (e₀ w) (e₀ A) := by
  intro n hn
  obtain ⟨i,hi,rfl⟩ := (full w n).mp hn
  exact image_choices Z C₀ e₀ inj full (law i hi)

theoremₛ image_below (law : MatchBelow_d M w A a) :
    MatchBelow_d K₀ (e₀ w) (e₀ A) (e₀ a) := by
  intro n hn b nb
  obtain_dep ⟨i,j,ij,rfl,rfl⟩ := image_entry_pull_l kp C₀.1 e₀ inj full nb
  exact image_choices Z C₀ e₀ inj full (law i ((image_member_l e₀ inj full).mp hn) j ij)

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
