import BookkeepingSchedule
import BookkeepingNames

/-! A ground schedule for all names before any of the iterands have been chosen. -/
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
section
variable (M : Structure.{u})
set_predicate Task_d / task_m (J i ξ r) in M :=
  ⟪∃ u, entry_sat_l(i,u,J) ∧ kpair_sat_l(u,ξ,r)⟫
set_predicate Free_d / free_m (J i) in M :=
  ⟪∀ ξ r, ¬ Task_d(J,i,ξ,r)⟫
end

variable (I₀ : kpair_convention_l.Interpretation M) in
/-- The index ξ selects the factor and the size of the family it
has to handle. The one pool suffices simultaneously for all ξ. -/
set_predicate Book_d / book_m (b α μ ν π E N J g) in M using I₀ :=
  ⟪(∀ i ξ r η t, Task_d(J,i,ξ,r) → Task_d(J,i,η,t) →
    Formula.satisfies_extensionalEq_iff_eq(ξ,η) ∧ Formula.satisfies_extensionalEq_iff_eq(r,t)) ∧
    (∀ i ∈ α, Free_d(J,i)) ∧ Formula.satisfies_isCofinalOrdinalSequence_iff(g,μ,π) ∧
    (∀ j i, entry_sat_l(j,i,g) → Free_d(J,i)) ∧
    ∀ ξ ∈ μ, ∀ r, Submatrix.nice_sat_l(ν,b,E,N,r) →
      ∀ i ∈ π, ∃ k ∈ π, i ∈ k ∧ Task_d(J,k,ξ,r)⟫

theoremₛ book (hw : M.IsOmega w) (big : M.IsInfiniteCardinal pairs w α)
    (reg : M.IsRegularCardinal pairs μ) (sm : card μ α)
    (inf : M.IsInfiniteCardinal pairs w ν) (cap : Capacity_d pairs ν α)
    (len : Length_d pairs w α μ π δ) (sp : card P α)
    (rows : Rows_d pairs w b P δ E) (sn : card N α) :
    ∃ J g, Book_d pairs b α μ ν π E N J g := by
  obtain_dep ⟨L,all,sz⟩ := names Z hw big inf cap
    (row_size Z hw big len.2.2.2.2.1 sp rows) sn b
  obtainₛ X,box := ⟪μ × L⟫ using pairs
  obtain_dep ⟨J,g,fn,initial,co,skip,hit⟩ := schedule Z hw big reg len.2.2.2.2.2 len.1
    (ZF.infinite_product_l pairs zf hw big sm sz box)
  refine ⟨J,g,?_,?_,co,?_,?_⟩
  · rintro i ξ r η t ⟨u,iu,tag⟩ ⟨v,iv,tag'⟩
    have eq := fn i u v iu iv
    subst v
    exact kpair_injective_l M tag tag'
  · rintro i hi _ _ ⟨u,iu,_⟩
    exact initial i hi u iu
  · rintro j i ji _ _ ⟨u,iu,_⟩
    exact skip j i ji u iu
  intro ξ hξ r nice i hi
  obtain_dep ⟨u,tag⟩ := (pairs).total ξ r
  obtain_dep ⟨k,hk,ik,ku⟩ := hit u ((box u).mpr ⟨ξ,hξ,r,(all r).mpr nice,tag⟩) i hi
  exact ⟨k,hk,ik,u,ku,tag⟩

end Guardrail.Bookkeeping
end InfinitaryCombinatorics.CountableSupport
