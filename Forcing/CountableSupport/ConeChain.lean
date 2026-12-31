import ConeMaps
import HullOrders

/-! Produce long increasing sequences even for a non-transitive relation. -/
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
variable (M : Structure.{u}) in
set_predicate Above_d / above_m (P T f y) in M :=
  ⟪y ∈ P ∧ ∀ i x, entry_sat_l(i,x,f) → entry_sat_l(x,y,T)⟫

/-- No reflexivity or transitivity of T is used. Applied to
a forced strict relation, this produces pairwise distinct values. -/
theoremₛ build_chain (hw : M.IsOmega w) (o : ord γ) (dir : Strong_d pairs γ P T) :
    ∃ f, func f γ P ∧ ∀ i j x y, M.mem i j → ent i x f → ent j y f → ent x y T := by
  let ρ := ((Definable.nilEnv P).push P).push T
  let φ : BinarySchema 2 := { code := closedₛ above_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel f y : φ.denote ρ f y ↔ Above_d M P T f y :=
    readₛ above_sat_l M Z.1 ((ρ.push f).push y) (.bound 3) (.bound 2) (.bound 1) .newest
  have step j g (hj : M.mem j γ) (run : M.IsRecursiveSequence pairs (φ.denote ρ) g j) :
      ∃ y, φ.denote ρ g y := by
    obtain_dep ⟨A,ran⟩ := ZF.exists_range_of_setFunction zf pairs run.1.2.1 run.1.2.2
    have sub : M.MemberSubset A P := by
      intro x hx
      obtain_dep ⟨i,ix⟩ := (ran x).mp hx
      obtain_dep ⟨s,_,ok⟩ := run.2 i ((run.1.2.2 i).mpr ⟨x,ix⟩) x ix
      exact ((rel s x).mp ok).1
    have len := ZF.exists_inclusionInjection zf pairs (o.transitive.memberSubset hj)
    obtain_dep ⟨y,hy,h⟩ := dir A sub (small_range Z o len run.1.2.1 run.1.2.2 ran)
    exact ⟨y,(rel g y).mpr ⟨hy,fun i x ix => h x ((ran x).mpr ⟨i,ix⟩)⟩⟩
  obtain_dep ⟨f,sq⟩ := ZFC.transfinite_dependent_choice_l pairs Z hw o φ ρ step
  refine ⟨f,⟨sq.1.2.1,sq.1.2.2,?_⟩,?_⟩
  · intro i hi
    obtain_dep ⟨x,ix⟩ := (sq.1.2.2 i).mp hi
    obtain_dep ⟨s,_,ok⟩ := sq.2 i hi x ix
    exact ⟨x,((rel s x).mp ok).1,ix⟩
  intro i j x y ij ix jy
  obtain_dep ⟨s,cut,ok⟩ := sq.2 j ((sq.1.2.2 j).mpr ⟨y,jy⟩) y jy
  exact ((rel s y).mp ok).2 i x ((cut.2 i x).mpr ⟨ij,ix⟩)

theoremₛ strong_cone (o : ord γ) (dir : Strong_d pairs γ D E)
    (h : Cones.COB_d pairs P P T D E) : Strong_d pairs γ P T := by
  have below : (Cones.system M D D E).dual.Below pairs γ := by
    intro A sz sub
    obtain_dep ⟨y,hy,law⟩ := dir A sub sz
    exact ⟨y,hy,fun x hx no => no (law x hx)⟩
  intro A sub sz
  obtain_dep ⟨y,hy,law⟩ := ((Cones.cob_reduces Z).mp h).dual.below Z o below A sz sub
  exact ⟨y,hy,fun x hx => Classical.byContradiction (law x hx)⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport
