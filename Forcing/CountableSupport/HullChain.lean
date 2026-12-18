import HullOrders

/-! Increasing chains of strongly closed hulls with prescribed bounds. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Submatrix
open Matrix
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
section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Enlarge_d / enlarge_m (μ θ F J A f K) in M using I :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(K,θ) ∧ Stable_d(μ,F,K) ∧
    ∃ H, Prior_d(A,f,H) ∧ H ⊆ K ∧ Jump_d(J,H,K)⟫

/-- A sequence of closed hulls and its union. Closure at a
single stage is stronger than closure at the final union. -/
set_predicate Hulls_d / hulls_m (A μ θ δ F J f H) in M using I :=
  ⟪Formula.satisfies_isSequenceOfLength_iff(f,δ) ∧
    (∀ i K, entry_sat_l(i,K,f) → Formula.satisfies_cardinalLessOrEqual_iff(K,θ) ∧
      A ⊆ K ∧ Stable_d(μ,F,K) ∧
      ∀ j ∈ i, ∀ U, entry_sat_l(j,U,f) → U ⊆ K ∧ Jump_d(J,U,K)) ∧
    Prior_d(A,f,H) ∧ Formula.satisfies_cardinalLessOrEqual_iff(H,θ) ∧ A ⊆ H⟫
end

theoremₛ rows_of (h : Hulls_d pairs A μ θ δ F J f H) :
    Tower Z A θ δ f (Stable_d pairs μ F) (Jump_d M J) :=
  ⟨h.1,fun i K ik => (h.2.1 i K ik).1,fun i K ik => (h.2.1 i K ik).2.1,
    fun i K ik => (h.2.1 i K ik).2.2.1,fun i K ik => (h.2.1 i K ik).2.2.2⟩

theoremₛ hulls (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w μ)
    (big : M.IsInfiniteCardinal pairs w θ) (lt : M.mem μ θ) (pow : Capacity_d pairs μ θ)
    (od : ord δ) (len : card δ θ) (rule : Rule_d pairs θ F)
    (orders : Orders_d pairs θ J) (size : card A θ) :
    ∃ f H, Hulls_d pairs A μ θ δ F J f H := by
  let ρ := (((((Definable.nilEnv μ).push μ).push θ).push F).push J).push A
  let φ : BinarySchema 5 := {
    code := closedₛ enlarge_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel f K : φ.denote ρ f K ↔ Enlarge_d pairs μ θ F J A f K :=
    readₛ enlarge_sat_l pairs Z.1 ((ρ.push f).push K)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,rows⟩ := tower Z hw big size od len φ ρ
    (good := Stable_d pairs μ F) (next := Jump_d M J) rel (by
      intro H sh
      obtain_dep ⟨U,su,more⟩ := jump Z big.1 orders sh
      obtainₛ W,un := ⟪H ∪ U⟫
      obtain_dep ⟨K,sk,wk,ok⟩ := hull Z hw inf big lt pow rule
        (ZF.infinite_union_two_l pairs zf hw big sh su un)
      refine ⟨K,sk,ok,fun x hx => wk x ((un x).mpr (.inl hx)),fun D E de => ?_⟩
      obtain_dep ⟨y,yu,h⟩ := more D E de
      exact ⟨y,wk y ((un y).mpr (.inr yu)),h⟩) (by
      intro H U K hu more D E de
      obtain_dep ⟨y,yk,yd,ok⟩ := more D E de
      exact ⟨y,yk,yd,fun i hi ih => ok i hi (hu i ih)⟩)
  obtain_dep ⟨H,past,sh,seed⟩ := union_tower Z rows hw big size len
  exact ⟨f,H,rows.sequence,fun i K h =>
    ⟨rows.size i K h,rows.seed i K h,rows.holds i K h,rows.grows i K h⟩,past,sh,seed⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport
