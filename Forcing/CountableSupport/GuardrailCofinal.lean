import GuardrailLaw

/-! Pigeonhole for definable relations along an arbitrary regular cardinal. -/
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
section
variable (M : Structure.{u})

set_predicate Often_d / often_m (κ A) in M :=
  ⟪A ⊆ κ ∧ ∀ i ∈ κ, ∃ j ∈ A, i ∈ j⟫

set_predicate Stops_d / stops_m (A T x i) in M :=
  ⟪∀ j ∈ A, i ∈ j → ¬ entry_sat_l(j,x,T)⟫
end

theoremₛ bound_range (reg : M.IsRegularCardinal pairs κ)
    (lt : M.mem μ κ) (sz : card X μ) (fn : func f X κ) :
    ∃ i, M.mem i κ ∧ ∀ x y, ent x y f → M.mem y i := by
  obtainₛ U,ran := ⟪ranₛ(f)⟫
  have sub : M.MemberSubset U κ := by
    intro y hy
    obtain_dep ⟨_,xy⟩ := (ran y).mp hy
    exact fn.output_mem_of_pairMember xy
  obtain_dep ⟨i,hi,h⟩ := regular_cut Z reg lt sub (small_range Z (reg.1.1.mem lt) sz fn.1 fn.2.1 ran)
  exact ⟨i,hi,fun x y xy => h y ((ran y).mpr ⟨x,xy⟩)⟩

theoremₛ stops (reg : M.IsRegularCardinal pairs κ)
    (lt : M.mem μ κ) (sz : card X μ) (sub : M.MemberSubset A κ)
    (each : ∀ x, M.mem x X → ∃ i, M.mem i κ ∧ Stops_d M A T x i) :
    ∃ i, M.mem i κ ∧ ∀ x, M.mem x X → Stops_d M A T x i := by
  let ρ := ((Definable.nilEnv A).push A).push T
  let φ : BinarySchema 2 := {
    code := closedₛ stops_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel x i : φ.denote ρ x i ↔ Stops_d M A T x i :=
    readₛ stops_sat_l M Z.1 ((ρ.push x).push i)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := X) (Y := κ) (by
    intro x hx
    obtain_dep ⟨i,hi,e⟩ := each x hx
    exact ⟨i,hi,(rel x i).mpr e⟩)
  obtain_dep ⟨i,hi,bound⟩ := bound_range Z reg lt sz fn
  refine ⟨i,hi,fun x hx j hj ij => ?_⟩
  obtain_dep ⟨k,_,xk⟩ := fn.2.2 x hx
  exact (rel x k).mp (law x k xk) j hj
    ((reg.1.1.mem (sub j hj)).transitive i ij k (bound x k xk))

theoremₛ pigeonhole (reg : M.IsRegularCardinal pairs κ)
    (lt : M.mem μ κ) (sz : card X μ) (co : Often_d M κ A)
    (hit : ∀ i, M.mem i A → ∃ x, M.mem x X ∧ ent i x T) :
    ∃ x B, M.mem x X ∧ Often_d M κ B ∧ ∀ i, M.mem i B → M.mem i A ∧ ent i x T := by
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨i,hi,stop⟩ := stops Z reg lt sz co.1 (T := T) (by
    intro x hx
    apply Classical.byContradiction
    intro all
    obtainₛ B,cut := ⟪i ∈ A | entry_sat_l(i,x,T)⟫
    refine no ⟨x,B,hx,⟨fun i hi => co.1 i ((cut i).mp hi).1,?_⟩,fun i => (cut i).mp⟩
    intro i hi
    apply Classical.byContradiction
    intro none
    exact all ⟨i,hi,fun j hj ij h => none ⟨j,(cut j).mpr ⟨hj,h⟩,ij⟩⟩)
  obtain_dep ⟨j,hj,ij⟩ := co.2 i hi
  obtain_dep ⟨x,hx,jx⟩ := hit j hj
  exact stop x hx j hj ij jx

end Guardrail
end InfinitaryCombinatorics.CountableSupport
