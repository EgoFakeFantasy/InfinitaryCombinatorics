import PredictionCount
import CantorAlgebra

/-! Removing all null intersections leaves only simultaneously compatible incidences. -/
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
open CantorMass
variable (M : Structure.{u}) in
set_predicate Intersection_d / intersection_m (P J X) in M :=
  ⟪∀ x, x ∈ X ↔ x ∈ P ∧ ∀ Y ∈ J, x ∈ Y⟫

include Z in
theoremₛ intersection (P J : M.Domain) : ∃ X, Intersection_d M P J X := by
  obtainₛ X,cut := ⟪x ∈ P | ∀ Y ∈ J, x ∈ Y⟫
  exact ⟨X,cut⟩

/-- An internally finite family has only internally finitely many
intersections. Remove all its null intersections at once. -/
theoremₛ remove_null (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    (fi : fin w I) (hk : M.mem k w) :
    ∃ U, Error_d pairs w P k U ∧ ∀ x, M.mem x P → ¬ M.mem x U →
      ∀ J, M.MemberSubset J I → (∀ Y, M.mem Y J → M.mem x Y) →
      ∀ X, Intersection_d M P J X → ¬ Null_d pairs w P X := by
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ T,pt := ⟪𝒫(I)⟫
  obtainₛ f,fn,read := ⟪J ∈ T ↦ X ∈ Q | Intersection_d(P,J,X)⟫ using pairs
  case total => exact fun J _ => intersection Z P J
  case unique =>
    exact fun _ _ X Y a b => Z.1.eq_of_same_members X Y fun t => (a t).trans (b t).symm
  case bound => exact fun _ X _ e => (pq X).mpr fun x hx => ((e x).mp hx).1
  obtain_dep ⟨R,_,fr,ran⟩ := finite_range Z hw (ZF.finite_power_l zf pairs hw fi pt) fn
  obtainₛ S,cut := ⟪X ∈ R | CantorMass.null_sat_l(w,P,X)⟫ using pairs
  obtainₛ A,un := ⟪⋃S⟫
  have small := ZF.finite_subset_l pairs zf fr (show M.MemberSubset S R from
    fun X hx => ((cut X).mp hx).1)
  have null := countable_union Z hw py (ZF.finite_countable_l pairs zf hw small)
    (fun X hx => ((cut X).mp hx).2) (Y := A) (fun x hx => (un x).mp hx)
  obtain_dep ⟨U,op,light,sub⟩ := null.2 k hk
  refine ⟨U,⟨op,light⟩,fun x hx out J ji good X law bad => out (sub x ((un x).mpr
    ⟨X,(cut X).mpr ⟨ran J X ((read J X).mpr ⟨(pt J).mpr ji,law⟩),bad⟩,
      (law x).mpr ⟨hx,good⟩⟩))⟩

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
