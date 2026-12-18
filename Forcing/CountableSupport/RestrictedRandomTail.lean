import PredictionFamily
import CantorIntersection
import SmallStage
import RandomTests

/-! Tail avoidance retains a positive part of every positive condition. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Random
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
open Prediction
open DiagramCodes InternalRelation
open CantorMass
variable (I₀ : kpair_convention_l.Interpretation M) in
/-- The complement of the open tail of one geometric null code. -/
set_predicate Safe_d / safe_m (w T E f k X) in M using I₀ :=
  ⟪∀ x, x ∈ X ↔ x ∈ T ∧
    ¬ ∃ i ∈ w, i ∉ k ∧ ∃ v, entry_sat_l(i,v,f) ∧ RandomCode.lit_sat_l(E,i,v,x)⟫

variable (hw : M.IsOmega w) (py : M.IsPowerSetOf T w) (alpha : RandomCode.Alphabet_d pairs w E)
include hw py alpha

theoremₛ safe (fn : func f w w) (hk : M.mem k w) :
    ∃ X U, Safe_d pairs w T E f k X ∧ Error_d pairs w T k U ∧
      (∀ x, M.mem x X ↔ M.mem x T ∧ ¬ M.mem x U) ∧ Meas_d pairs w T X := by
  obtain_dep ⟨F,series,read⟩ := RandomCode.code_series Z hw py alpha fn
  obtain_dep ⟨U,op,light,tail⟩ := small_tail Z hw py series hk
  obtainₛ X,cut := ⟪x ∈ T | x ∉ U⟫
  refine ⟨X,U,?_,⟨op,light⟩,cut,meas_diff Z hw py
    (meas_open Z hw py (open_of_clopen (CantorMass.full hw T))) (meas_open Z hw py op) cut⟩
  intro x
  refine (cut x).trans ⟨?_,?_⟩
  · rintro ⟨hx,no⟩
    refine ⟨hx,?_⟩
    rintro ⟨i,hi,ik,v,iv,hit⟩
    obtain_dep ⟨Y,let'⟩ := RandomCode.letter Z T E i v
    exact no ((tail x).mpr ⟨i,hi,ik,Y,(read i Y).mpr ⟨hi,v,iv,let'⟩,(let' x).mpr ⟨hx,hit⟩⟩)
  rintro ⟨hx,none⟩
  refine ⟨hx,fun hu => ?_⟩
  obtain_dep ⟨i,hi,ik,Y,iy,xy⟩ := (tail x).mp hu
  obtain_dep ⟨_,v,iv,let'⟩ := (read i Y).mp iy
  exact none ⟨i,hi,ik,v,iv,((let' x).mp xy).2⟩

theoremₛ safe_cut (fn : func f w w) (xt : M.MemberSubset X T)
    (pos : ¬ Null_d pairs w T X) :
    ∃ k Y A, M.mem k w ∧ Safe_d pairs w T E f k Y ∧
      (∀ x, M.mem x A ↔ M.mem x X ∧ M.mem x Y) ∧ ¬ Null_d pairs w T A := by
  apply Classical.byContradiction
  intro no
  apply pos
  apply (null_iff_bound Z hw py xt).mpr
  intro k hk i hi
  obtain_dep ⟨Y,U,s,eu,cut,_⟩ := safe Z hw py alpha fn hk
  obtainₛ A,meet := ⟪x ∈ X | x ∈ Y⟫
  have small : Null_d pairs w T A :=
    Classical.byContradiction fun bad => no ⟨k,Y,A,hk,s,meet,bad⟩
  obtain_dep ⟨V,op,light,sub⟩ := small.2 i hi
  refine ⟨V,U,⟨op,light⟩,eu,fun x hx out => ?_⟩
  exact Classical.byContradiction fun miss =>
    out (sub x ((meet x).mpr ⟨hx,(cut x).mpr ⟨xt x hx,miss⟩⟩))

end Guardrail.Random
end InfinitaryCombinatorics.CountableSupport
