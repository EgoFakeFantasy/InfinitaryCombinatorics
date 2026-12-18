import HullCapture

/-! Closure under small arguments and the full cardinal-size estimate. -/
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
theoremₛ reflexive_size (X : M.Domain) : card X X :=
  ZF.exists_inclusionInjection zf pairs fun _ h => h

theoremₛ successor_size (lt : M.mem μ θ) (big : M.IsCardinal pairs θ)
    (nxt : M.IsHartogsNumber pairs κ μ) : card κ θ := by
  rcases KP.ordinal_trichotomy_l kp nxt.1 big.1 with e | h | h
  · exact e ▸ reflexive_size Z κ
  · exact ZF.exists_inclusionInjection zf pairs (big.1.transitive.memberSubset h)
  have le := (nxt.2 θ big.1).mp h
  exact (big.2 μ lt (ZF.equinumerous_of_cardinalLessOrEqual zf pairs
    (ZF.exists_inclusionInjection zf pairs (big.1.transitive.memberSubset lt)) le)).elim

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Expand_d / expand_m (μ θ F A f K) in M using I :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(K,θ) ∧
    ∃ H, Prior_d(A,f,H) ∧ H ⊆ K ∧ Grow_d(μ,F,H,K)⟫

/-- Close a seed under a rule without changing its size bound.
The chain has length μ⁺, which is regular in the ground model.
θ itself need not be regular. -/
theoremₛ hull (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w μ)
    (big : M.IsInfiniteCardinal pairs w θ) (lt : M.mem μ θ)
    (pow : Capacity_d pairs μ θ) (rule : Rule_d pairs θ F)
    (size : card A θ) :
    ∃ H, card H θ ∧ M.MemberSubset A H ∧ Stable_d pairs μ F H := by
  obtain_dep ⟨κ,nxt⟩ := ZF.exists_hartogsNumber zf pairs μ
  have len := successor_size Z lt big.1 nxt
  have reg := ZFC.hartogs_regular_l pairs Z hw inf nxt
  have mk := (nxt.2 μ inf.1.1).mpr (reflexive_size Z μ)
  have le := ZF.exists_inclusionInjection zf pairs (big.1.1.transitive.memberSubset lt)
  let ρ := ((((Definable.nilEnv μ).push μ).push θ).push F).push A
  let φ : BinarySchema 4 := {
    code := closedₛ expand_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel f K : φ.denote ρ f K ↔ Expand_d pairs μ θ F A f K :=
    readₛ expand_sat_l pairs Z.1 ((ρ.push f).push K)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,rows⟩ := tower Z hw big size nxt.1 len φ ρ
    (good := fun _ => True) (next := Grow_d pairs μ F)
    (fun f K => (rel f K).trans
      ⟨fun h => ⟨h.1,True.intro,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩) (by
      intro H sh
      obtain_dep ⟨K,sk,sub,more⟩ := grow Z hw inf big le pow rule sh
      exact ⟨K,sk,True.intro,sub,more⟩) (by
      intro H U K hu more B bh
      exact more B (fun x hx => hu x (bh x hx)))
  obtain_dep ⟨H,past,sz,seed⟩ := union_tower Z rows hw big size len
  refine ⟨H,sz,seed,fun B sub smallB y by' => ?_⟩
  obtain_dep ⟨i,U,hi,iu,bu⟩ := capture Z rows reg past sub mk smallB
  obtain_dep ⟨j,hj,ij⟩ := reg.isLimitOrdinal.2.2 i hi
  obtain_dep ⟨K,jk⟩ := (rows.sequence.2.2 j).mp hj
  have yk := (rows.grows j K jk i ij U iu).2 B bu smallB y by'
  exact (past y).mpr (.inr ⟨j,K,jk,yk⟩)

end Submatrix
end InfinitaryCombinatorics.CountableSupport
