import GuardrailCofinal
import YesMetaZFC.SetTheory.Ord.Arithmetic.Comparison

/-! Block coordinates in the model's ordinal product, using the upstream membership and uniqueness theorems. -/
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
variable (I₀ : kpair_convention_l.Interpretation M) in
/-- The stage i in block j at offset k satisfies i = α · j + k. -/
set_predicate At_d / atBlock_m (α μ j k i) in M using I₀ :=
  ⟪j ∈ μ ∧ k ∈ α ∧ ∃ z, Formula.satisfies_isOrdinalMultiplication_iff(z,α,j) ∧
    Formula.satisfies_isOrdinalAddition_iff(i,z,k)⟫

variable (oa : ord α) (om : ord μ)
include oa om

theoremₛ decompose (len : times π α μ) (i : M.Domain) :
    M.mem i π ↔ ∃ j k, At_d pairs α μ j k i := by
  rw [ZF.ordinalMultiplication_mem_iff zf pairs oa om len]
  constructor
  · rintro ⟨j,hj,z,m,k,hk,s⟩
    exact ⟨j,k,hj,hk,z,m,s⟩
  rintro ⟨j,k,hj,hk,z,m,s⟩
  exact ⟨j,hj,z,m,k,hk,s⟩

theoremₛ stage (hj : M.mem j μ) (hk : M.mem k α) :
    ∃ i, At_d pairs α μ j k i := by
  obtain_dep ⟨z,m,_⟩ := ZF.ordinalMultiplication_existsUnique zf pairs α (om.mem hj)
  obtain_dep ⟨i,s,_⟩ := ZF.ordinalAddition_existsUnique zf pairs z (oa.mem hk)
  exact ⟨i,hj,hk,z,m,s⟩

theoremₛ compare (a : At_d pairs α μ j k i) (b : At_d pairs α μ x y r) :
    M.mem i r ↔ M.mem j x ∨ j = x ∧ M.mem k y := by
  obtain_dep ⟨hj,hk,_,m,s⟩ := a
  obtain_dep ⟨hx,hy,_,m',s'⟩ := b
  exact ZF.ordinalMultiplication_block_values_mem_iff zf pairs oa ⟨k,hk⟩
    (om.mem hj) (om.mem hx) m m' hk hy s s'

theoremₛ unique (a : At_d pairs α μ j k i) (b : At_d pairs α μ x y i) :
    j = x ∧ k = y := by
  obtain_dep ⟨hj,hk,_,m,s⟩ := a
  obtain_dep ⟨hx,hy,_,m',s'⟩ := b
  exact ZF.ordinalMultiplication_block_coordinates_unique zf pairs oa ⟨k,hk⟩
    (om.mem hj) (om.mem hx) m m' hk hy s s'

theoremₛ single (a : At_d pairs α μ j k i) (b : At_d pairs α μ j k r) : i = r := by
  obtain_dep ⟨hj,hk,z,m,s⟩ := a
  obtain_dep ⟨_,_,u,m',s'⟩ := b
  obtain_dep ⟨_,_,one⟩ := ZF.ordinalMultiplication_existsUnique zf pairs α (om.mem hj)
  have eq := (one z m).trans (one u m').symm
  subst u
  obtain_dep ⟨_,_,two⟩ := ZF.ordinalAddition_existsUnique zf pairs z (oa.mem hk)
  exact (two i s).trans (two r s').symm

theoremₛ first (empty : ∀ x, ¬ M.mem x o) (ho : M.mem o μ) (hi : M.mem i α) :
    At_d pairs α μ o i i := by
  obtain_dep ⟨r,_,_,z,m,s⟩ := stage Z oa om ho hi
  have zero := (ZF.ordinalMultiplication_zero_iff zf pairs oa empty).mp m
  have e := ZF.ordinalAddition_empty_left zf pairs zero i (oa.mem hi) r s
  subst r
  exact ⟨ho,hi,z,m,s⟩

end Guardrail.Bookkeeping
end InfinitaryCombinatorics.CountableSupport
