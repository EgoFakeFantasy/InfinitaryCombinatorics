import PreliminaryOrder
import ConeSystems

/-! A small-family bound yields a single cone over a cover of the names. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace DiagramCodes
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
variable (M : Structure.{u}) in
set_predicate Answers_d / answers_m (f R A y) in M :=
  ⟪∀ i ∈ A, ∀ x, entry_sat_l(i,x,f) → entry_sat_l(x,y,R)⟫

/-- Use the old small subfamilies as an index set. Only their
union, the upper size bound and the inclusion order matter here.
New small subfamilies need not belong to the old set S. -/
theoremₛ cover_cone (o : ord β) (inc : Inclusion_d M S E)
    (smallS : ∀ A, M.mem A S → M.MemberSubset A P ∧ card A β)
    (cover : ∀ i, M.mem i P → ∃ A, M.mem A S ∧ M.mem i A)
    (eval : func f P X) (onto : ∀ x, M.mem x X → ∃ i, ent i x f)
    (bound : (Cones.system M X Y R).dual.Below pairs β) :
    Cones.COB_d pairs X Y R S E := by
  let ρ := ((Definable.nilEnv X).push f).push R
  let φ : BinarySchema 2 := {
    code := closedₛ answers_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel A y : φ.denote ρ A y ↔ Answers_d M f R A y :=
    readₛ answers_sat_l M Z.1 ((ρ.push A).push y)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g,fn,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := S) (Y := Y) (by
    intro A ha
    obtain ⟨sub,sz⟩ := smallS A ha
    obtain_dep ⟨h,res⟩ := ZF.exists_restriction zf pairs f A
    have hh := res.isSetFunctionFromTo eval sub
    obtain_dep ⟨U,ran⟩ := ZF.exists_range_of_setFunction zf pairs hh.1 hh.2.1
    obtain_dep ⟨y,hy,ok⟩ := bound U (small_range Z o sz hh.1 hh.2.1 ran) (by
      intro x hx
      obtain_dep ⟨_,ix⟩ := (ran x).mp hx
      exact hh.output_mem_of_pairMember ix)
    refine ⟨y,hy,(rel A y).mpr fun i hi x ix => ?_⟩
    exact Classical.byContradiction (ok x ((ran x).mpr ⟨i,(res.2 i x).mpr ⟨hi,ix⟩⟩)))
  refine ⟨g,fn,fun x hx => ?_⟩
  obtain_dep ⟨i,ix⟩ := onto x hx
  obtain_dep ⟨A,ha,hi⟩ := cover i (eval.input_mem_of_pairMember ix)
  exact ⟨A,ha,fun B hb ab y _ by' =>
    (rel B y).mp (pick B y by') i ((inc A ha B hb).mp ab i hi) x ix⟩

end DiagramCodes
end InfinitaryCombinatorics.CountableSupport
