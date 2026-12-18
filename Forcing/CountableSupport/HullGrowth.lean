import HullCounting

/-! One step in the construction of a closed hull. -/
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
variable (I : kpair_convention_l.Interpretation M) in
set_predicate Outputs_d / outputs_m (θ F A Y) in M using I :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(Y,θ) ∧
    ∀ y, entry_sat_l(A,y,F) → y ∈ Y⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Grow_d / grow_m (μ F H K) in M using I :=
  ⟪∀ A, A ⊆ H → Formula.satisfies_cardinalLessOrEqual_iff(A,μ) →
    ∀ y, entry_sat_l(A,y,F) → y ∈ K⟫

/-- Extend one stage by all outputs on small subsets. The rule
may make θ choices per input, even when μ is much smaller. -/
theoremₛ grow (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w μ)
    (big : M.IsInfiniteCardinal pairs w θ) (le : card μ θ) (pow : Capacity_d pairs μ θ)
    (rule : Rule_d pairs θ F) (size : card H θ) :
    ∃ K, card K θ ∧ M.MemberSubset H K ∧ Grow_d pairs μ F H K := by
  obtain_dep ⟨P,pool⟩ := subsets Z μ H
  have count := subsets_size Z hw inf big pow size pool
  let ρ := ((Definable.nilEnv θ).push θ).push F
  let φ : BinarySchema 2 := {
    code := closedₛ outputs_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel A Y : φ.denote ρ A Y ↔ Outputs_d pairs θ F A Y :=
    readₛ outputs_sat_l pairs Z.1 ((ρ.push A).push Y)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨_,f,fn,pick⟩ := ZFC.collect_choice_l pairs Z φ ρ P (by
    intro A ha
    obtain_dep ⟨Y,h⟩ := rule A (compose_size Z ((pool A).mp ha).2 le)
    exact ⟨Y,(rel A Y).mpr h⟩)
  obtainₛ R,ran := ⟪ranₛ(f)⟫
  obtainₛ U,un := ⟪⋃R⟫
  have bound : card U θ := by
    apply ZFC.infinite_union_l pairs Z hw big (small_range Z big.1.1 count fn.1 fn.2.1 ran) un
    intro Y hy
    obtain_dep ⟨A,ay⟩ := (ran Y).mp hy
    exact ((rel A Y).mp (pick A Y ay)).1
  obtainₛ K,both := ⟪H ∪ U⟫
  refine ⟨K,ZF.infinite_union_two_l pairs zf hw big size bound both,
    fun x hx => (both x).mpr (.inl hx),fun A sub sm y ay => ?_⟩
  obtain_dep ⟨Y,_,hit⟩ := fn.2.2 A ((pool A).mpr ⟨sub,sm⟩)
  exact (both y).mpr (.inr ((un y).mpr ⟨Y,(ran Y).mpr ⟨A,hit⟩,
    ((rel A Y).mp (pick A Y hit)).2 y ay⟩))

end Submatrix
end InfinitaryCombinatorics.CountableSupport
