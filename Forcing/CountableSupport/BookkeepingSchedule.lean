import BookkeepingLength

/-! Reserve the first block and one cofinal column for Cohen forcing. Every other task receives arbitrarily late stages. -/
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
set_predicate Schedule_d / schedule_m (α μ π X J g) in M using I₀ :=
  ⟪(∀ i x y, entry_sat_l(i,x,J) → entry_sat_l(i,y,J) → Formula.satisfies_extensionalEq_iff_eq(x,y)) ∧
    (∀ i ∈ α, ∀ x, ¬ entry_sat_l(i,x,J)) ∧
    Formula.satisfies_isCofinalOrdinalSequence_iff(g,μ,π) ∧
    (∀ j i, entry_sat_l(j,i,g) → ∀ x, ¬ entry_sat_l(i,x,J)) ∧
    ∀ x ∈ X, ∀ i ∈ π, ∃ r ∈ π, i ∈ r ∧ entry_sat_l(r,x,J)⟫

theoremₛ schedule (hw : M.IsOmega w) (big : M.IsInfiniteCardinal pairs w α)
    (reg : M.IsRegularCardinal pairs μ) (lt : M.mem w μ)
    (len : times π α μ) (size : card X α) :
    ∃ J g, Schedule_d pairs α μ π X J g := by
  have oa := big.1.1
  have om := reg.1.1
  obtain_dep ⟨Y,⟨f,fn,inj⟩,tag⟩ := Submatrix.marker Z hw big size X
  obtain_dep ⟨m,hm,xm⟩ := fn.2.2 X ((tag X).mpr (Or.inr rfl))
  obtain_dep ⟨g,_,start,co⟩ := column Z oa reg.isLimitOrdinal len hm
  obtainₛ U,un := ⟪π ∪ X⟫
  obtainₛ J,_rel,edge := ⟪i,x ∈ U | i ∈ π ∧ i ∉ α ∧ x ∈ X ∧
    ∃ j k, At_d(α,μ,j,k,i) ∧ entry_sat_l(x,k,f)⟫ using pairs
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  have omem := om.transitive w lt o ho
  refine ⟨J,g,?_,fun i hi x e => ((edge i x).mp e).2.2.2.1 hi,co,?_,?_⟩
  · intro i x y ix iy
    obtain_dep ⟨_,_,_,_,_,_,k,a,xk⟩ := (edge i x).mp ix
    obtain_dep ⟨_,_,_,_,_,_,_,c,yk⟩ := (edge i y).mp iy
    have eq := (unique Z oa om a c).2
    exact inj x y k xk (eq.symm ▸ yk)
  · intro j i ji x ix
    obtain_dep ⟨_,_,_,_,hx,_,_,c,xk⟩ := (edge i x).mp ix
    have eq := (unique Z oa om ((start j i).mp ji) c).2
    exact KP.mem_irrefl_d kp X ((inj x X m (eq.symm ▸ xk) xm) ▸ hx)
  intro x hx i hi
  obtain_dep ⟨k,hk,xk⟩ := fn.2.2 x ((tag x).mpr (Or.inl hx))
  obtain_dep ⟨j,_,a⟩ := (decompose Z oa om len i).mp hi
  obtain_dep ⟨l,hl,jl⟩ := reg.isLimitOrdinal.2.2 j a.1
  obtain_dep ⟨r,c⟩ := stage Z oa om hl hk
  have hr := (decompose Z oa om len r).mpr ⟨l,k,c⟩
  refine ⟨r,hr,(compare Z oa om a c).mpr (Or.inl jl),
    (edge r x).mpr ⟨(un r).mpr (Or.inl hr),(un x).mpr (Or.inr hx),hr,?_,hx,l,k,c,xk⟩⟩
  intro ra
  have eq := (unique Z oa om c (first Z oa om empty omem ra)).1
  exact empty j (eq ▸ jl)

end Guardrail.Bookkeeping
end InfinitaryCombinatorics.CountableSupport
