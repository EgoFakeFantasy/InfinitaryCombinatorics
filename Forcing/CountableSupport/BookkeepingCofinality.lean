import BookkeepingLength
import HullTargets

/-! Projection to block numbers rules out a short cofinal sequence. The extra terminal column costs no additional cardinality. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Bookkeeping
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
variable {π ℓ ν₀ ν₁ ν₂ ν₃ θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ : M.Domain}
local_alias "times" => M.IsOrdinalMultiplication pairs
local_alias "plus" => M.IsOrdinalAddition pairs
theoremₛ length_cofinality (oa : ord α) (hk : M.mem k α)
    (reg : M.IsRegularCardinal pairs μ) (len : times π α μ) :
    M.IsCofinality pairs μ π := by
  have om := reg.1.1
  obtain_dep ⟨f,_,_,co⟩ := column Z oa reg.isLimitOrdinal len hk
  refine ⟨reg.1,⟨f,co⟩,?_⟩
  rintro ν ⟨g,gc⟩
  obtain ⟨on,fn,dom⟩ := gc.2.1.1.1
  rcases KP.ordinal_trichotomy_l kp om on with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  obtainₛ X,ran := ⟪ranₛ(g)⟫
  have large' := gc.range_isCofinalSubset Z.1 ran
  obtainₛ r,fr,read := ⟪i ∈ X ↦ j ∈ μ | ∃ a, At_d(α,μ,j,a,i)⟫ using pairs
  case total => exact fun i hi => (decompose Z oa om len i).mp (large'.2.1 i hi)
  case unique => rintro _ _ _ _ ⟨_,a⟩ ⟨_,b⟩; exact (unique Z oa om a b).1
  case bound => rintro _ _ _ ⟨_,a⟩; exact a.1
  obtain_dep ⟨y,hy,stop⟩ := bound_range Z reg h
    (small_range Z on (reflexive_size Z ν) fn dom ran) fr
  obtain_dep ⟨p,a⟩ := stage Z oa om hy hk
  obtain_dep ⟨i,hi,pi⟩ := (large'.2.2 p).mp ((decompose Z oa om len p).mpr ⟨y,k,a⟩)
  obtain_dep ⟨j,_,ij⟩ := fr.2.2 i hi
  obtain_dep ⟨_,_,c⟩ := (read i j).mp ij
  have ip := (compare Z oa om c a).mpr (Or.inl (stop i j ij))
  exact (KP.mem_irrefl_d kp i ((co.1.1.mem (large'.2.1 i hi)).transitive p pi i ip)).elim

theoremₛ successor_size (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w α)
    (size : card π α) (succ : M.SuccessorOf δ π) : card δ α := by
  obtain_dep ⟨Y,sy,all⟩ := Submatrix.marker Z hw inf size π
  apply subset_size Z _ sy
  intro x hx
  exact (all x).mpr (((succ x).mp hx).imp_right (fun h => Z.1.eq_of_same_members x π h))

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Length_d / length_m (w α μ π δ) in M using I₀ :=
  ⟪Formula.satisfies_isOrdinalMultiplication_iff(π,α,μ) ∧
    Formula.satisfies_isCofinality_iff(μ,π) ∧
    Formula.satisfies_isSuccessor_iff(δ,π) ∧ α ⊆ π ∧
    Formula.satisfies_cardinalLessOrEqual_iff(δ,α) ∧ w ∈ μ⟫

theoremₛ length (hw : M.IsOmega w) (target : Target_d pairs w μ)
    (big : M.IsInfiniteCardinal pairs w α) (le : M.MemberSubset μ α) :
    ∃ π δ, Length_d pairs w α μ π δ := by
  have om := target.1.1.1
  have inf : M.IsInfiniteCardinal pairs w μ :=
    ⟨target.1.1,ZF.exists_inclusionInjection zf pairs (om.transitive.memberSubset target.2)⟩
  obtain_dep ⟨π,len,_⟩ := ZF.ordinalMultiplication_existsUnique zf pairs α om
  obtainₛ δ,succ := ⟪succₛ(π)⟫
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  have h := om.transitive w target.2 o ho
  refine ⟨π,δ,len,length_cofinality Z big.1.1 (le o h) target.1 len,succ,?_,
    successor_size Z hw big (length_size Z hw big inf (ZF.exists_inclusionInjection zf pairs le) len)
      succ,target.2⟩
  exact fun i hi => (decompose Z big.1.1 om len i).mpr ⟨o,i,first Z big.1.1 om empty h hi⟩

end Guardrail.Bookkeeping
end InfinitaryCombinatorics.CountableSupport
