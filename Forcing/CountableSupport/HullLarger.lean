import HullOneRound
import MatrixPowers

/-! Constructing the large regular cardinals for successive rounds in ZFC. -/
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
set_predicate Larger_d / larger_m (w μ θ) in M using I :=
  ⟪Formula.satisfies_isRegularCardinal_iff(θ) ∧
    Formula.satisfies_isInfiniteCardinal_iff(w,θ) ∧ μ ∈ θ ∧ Capacity_d(μ,θ)⟫

/-- Take θ = (2^μ)⁺. Count the functions with range bounded
by i < θ using the power-set calculation in YesMetaZFC. -/
theoremₛ larger (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w μ) :
    ∃ θ, Larger_d pairs w μ θ := by
  obtainₛ P,power := ⟪𝒫(μ)⟫
  obtain_dep ⟨κ,count⟩ := ZFC.cardinal_rep_l pairs Z P
  obtain_dep ⟨j,hj⟩ := count.2.symm zf pairs
  have pk : card P κ := ⟨j,hj.1⟩
  have mk := compose_size Z (ZF.cardinalLess_powerSet zf pairs power).1 pk
  have big : M.IsInfiniteCardinal pairs w κ := ⟨count.1,compose_size Z inf.2 mk⟩
  obtain_dep ⟨θ,nxt⟩ := ZF.exists_hartogsNumber zf pairs κ
  have reg := ZFC.hartogs_regular_l pairs Z hw big nxt
  have lt := (nxt.2 μ inf.1.1).mpr mk
  have kt := (nxt.2 κ big.1.1).mpr (reflexive_size Z κ)
  have le := ZF.exists_inclusionInjection zf pairs (nxt.1.transitive.memberSubset kt)
  have main : M.IsInfiniteCardinal pairs w θ := ⟨reg.1,compose_size Z big.2 le⟩
  obtainₛ S,sp := ⟪μ ⟶ θ⟫ using pairs
  obtainₛ T,sm := ⟪μ ⟶ P⟫ using pairs
  have bound := ZF.power_function_bound_l pairs zf hw inf (reflexive_size Z μ) power sm
  refine ⟨θ,reg,main,lt,S,sp,bound_by_range Z hw reg main lt sp ?_⟩
  intro i hi A a
  obtain_dep ⟨g,hg⟩ := count.2
  obtain_dep ⟨t,ht⟩ := compose_size Z ((nxt.2 i (nxt.1.mem hi)).mp hi) ⟨g,hg.1⟩
  obtainₛ id',bij := ⟪idₛ(μ)⟫ using pairs
  have smallA := ZF.exists_functionSpaceTransportInjection zf pairs a sm bij ht
  exact compose_size Z smallA (compose_size Z bound (compose_size Z pk le))

end Submatrix
end InfinitaryCombinatorics.CountableSupport
