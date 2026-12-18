import HullTargets

/-! Countable powers, guardrail indices and the successor coordinate budget. -/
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
theoremₛ member (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w μ) : ∃ i, M.mem i μ := by
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨_,j⟩ := inf.2
  obtain_dep ⟨i,hi,_⟩ := j.1.2.2 o ho
  exact ⟨i,hi⟩

theoremₛ smaller (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w μ)
    (cap : Capacity_d pairs ν μ) (le : card θ ν) : Capacity_d pairs θ μ := by
  obtain_dep ⟨S,sp,sz⟩ := cap
  obtainₛ A,tp := ⟪θ ⟶ μ⟫ using pairs
  obtain_dep ⟨o,ho⟩ := member Z hw inf
  obtain_dep ⟨_,inj⟩ := le
  obtain_dep ⟨_,id⟩ := reflexive_size Z μ
  exact ⟨A,tp,compose_size Z (ZF.exists_functionSpaceExtensionInjection zf pairs tp sp inj id ho) sz⟩

/-- For bookkeeping and for the guardrails, the successor
cardinal has the same exponent closure as its predecessor. -/
theoremₛ successor_capacity (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w μ)
    (lt : M.mem ν μ) (cap : Capacity_d pairs ν μ)
    (nxt : M.IsHartogsNumber pairs α μ) : Capacity_d pairs ν α := by
  have reg := ZFC.hartogs_regular_l pairs Z hw inf nxt
  have ma := (nxt.2 μ inf.1.1).mpr (reflexive_size Z μ)
  have size := ZF.exists_inclusionInjection zf pairs (nxt.1.transitive.memberSubset ma)
  have big : M.IsInfiniteCardinal pairs w α := ⟨reg.1,compose_size Z inf.2 size⟩
  obtainₛ S,sp := ⟪ν ⟶ α⟫ using pairs
  obtain_dep ⟨U,up,sz⟩ := cap
  refine ⟨S,sp,bound_by_range Z hw reg big (nxt.1.transitive μ ma ν lt) sp ?_⟩
  intro i hi A a
  obtain_dep ⟨_,inj⟩ := (nxt.2 i (nxt.1.mem hi)).mp hi
  obtainₛ u,bij := ⟪idₛ(ν)⟫ using pairs
  exact compose_size Z (ZF.exists_functionSpaceTransportInjection zf pairs a up bij inj)
    (compose_size Z sz size)

theoremₛ below_power (inf : M.IsInfiniteCardinal pairs w μ) (py : M.IsPowerSetOf P μ)
    (size : M.IsCardinalOf pairs γ P) : M.mem μ γ := by
  obtain_dep ⟨j,hj⟩ := size.2.symm zf pairs
  have pow := ZF.cardinalLess_powerSet zf pairs py
  have lt : M.mem μ γ := by
    rcases KP.ordinal_trichotomy_l kp inf.1.1 size.1.1 with eq | h | h
    · exact (pow.2 (eq.symm ▸ size.2)).elim
    · exact h
    exact (pow.2 (ZF.equinumerous_of_cardinalLessOrEqual zf pairs pow.1
      (compose_size Z ⟨j,hj.1⟩ (ZF.exists_inclusionInjection zf pairs
        (inf.1.1.transitive.memberSubset h))))).elim
  exact lt

theoremₛ successor_below_power (inf : M.IsInfiniteCardinal pairs w μ)
    (nxt : M.IsHartogsNumber pairs α μ) (py : M.IsPowerSetOf P μ) : card α P := by
  obtain_dep ⟨γ,size⟩ := ZFC.cardinal_rep_l pairs Z P
  obtain_dep ⟨i,hi⟩ := size.2
  have lt := below_power Z inf py size
  exact compose_size Z (successor_size Z lt size.1 nxt) ⟨i,hi.1⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
