import PredictionOverlap

/-! Outside one small open set, a finite measurable family is decided by one common prefix length. -/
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
set_predicate Flat_d / flat_m (P U X n) in M :=
  ⟪∀ x ∈ X, x ∉ U → ∀ y ∈ P, y ∉ U → CantorMass.agree_sat_l(n,x,y) → y ∈ X⟫

theoremₛ partition (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    (fi : fin w I) (hk : M.mem k w)
    (meas : ∀ X, M.mem X I → Meas_d pairs w P X) :
    ∃ U n, Error_d pairs w P k U ∧ M.mem n w ∧
      (∀ X, M.mem X I → Flat_d M P U X n) ∧
      ∀ x, M.mem x P → ¬ M.mem x U →
        ∀ J, M.MemberSubset J I → (∀ Y, M.mem Y J → M.mem x Y) →
        ∀ X, Intersection_d M P J X → ¬ Null_d pairs w P X := by
  obtain_dep ⟨l,s,hl⟩ := hw.1.2 k hk
  obtain_dep ⟨V,ev,good⟩ := remove_null Z hw py fi hl
  obtain_dep ⟨W,ew,close⟩ := common_error Z hw py hl
    (ZF.finite_countable_l pairs zf hw fi) meas
  obtain_dep ⟨U,eu,un⟩ := error_add Z hw py hl s.predecessor_mem ev ew
  have off x (out : ¬ M.mem x U) : ¬ M.mem x W := fun e => out ((un x).mpr (.inr e))
  let ρ := ((Definable.nilEnv w).push P).push U
  let φ : BinarySchema 2 := {
    code := closedₛ flat_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel X n : φ.denote ρ X n ↔ Flat_d M P U X n :=
    readₛ flat_sat_l M ((ρ.push X).push n)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨n,hn,high⟩ := CantorMass.finite_threshold Z hw fi φ ρ (by
    intro X hx
    obtain_dep ⟨C,⟨_,m,hm,dec⟩,eq⟩ := close X hx
    refine ⟨m,hm,(rel X m).mpr (fun x tx ox y hy oy same => ?_)⟩
    exact (eq y (off y oy)).mpr (dec x ((eq x (off x ox)).mp tx) y hy same))
  refine ⟨U,n,eu,hn,?_,fun x hx no => good x hx (fun e => no ((un x).mpr (.inl e)))⟩
  intro X hx x tx ox y hy oy same
  obtain_dep ⟨m,_,mn,flat⟩ := high X hx
  exact (rel X m).mp flat x tx ox y hy oy
    (trim (((hw.isOrdinal kp).mem hn).transitive.memberSubset mn) same)

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
