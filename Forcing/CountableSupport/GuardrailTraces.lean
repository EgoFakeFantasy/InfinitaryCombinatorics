import GuardrailSeparate
import SubmatrixRules
import HullCounting

/-! Compress a partial assignment into a table on the traces. -/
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
/-- On a small domain the coordinates can be identified using
only a small part of the set coding the coordinates. -/
theoremₛ distinguish (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w ν)
    (ne : M.mem o μ) (py : M.IsPowerSetOf P μ) (codes : M.IsSetInjectionFromTo pairs g I P)
    (sub : M.MemberSubset A I) (sz : card A ν) :
    ∃ D, M.MemberSubset D μ ∧ card D ν ∧
      ∀ i, M.mem i A → ∀ j, M.mem j A → ∀ x y U,
        ent i x g → ent j y g → Trace_d M x D U → Trace_d M y D U → i = j := by
  obtain_dep ⟨f,res⟩ := ZF.exists_restriction zf pairs g A
  have fn := res.isSetFunctionFromTo codes.1 sub
  obtainₛ B,ran := ⟪ranₛ(f)⟫
  obtain_dep ⟨D,inside,size,ok⟩ := separate Z hw inf ne
    (small_range Z inf.1.1 sz fn.1 fn.2.1 ran) (by
      intro x hx
      obtain_dep ⟨_,ix⟩ := (ran x).mp hx
      exact (py x).mp (fn.output_mem_of_pairMember ix))
  refine ⟨D,inside,size,fun i hi j hj x y U ix jy l r => ?_⟩
  have eq := ok x ((ran x).mpr ⟨i,(res.2 i x).mpr ⟨hi,ix⟩⟩)
    y ((ran y).mpr ⟨j,(res.2 j y).mpr ⟨hj,jy⟩⟩) fun z hz =>
      ⟨fun h => ((r z).mp ((l z).mpr ⟨h,hz⟩)).1,fun h => ((l z).mp ((r z).mpr ⟨h,hz⟩)).1⟩
  subst y
  exact codes.2 i j x ix jy

variable (M : Structure.{u}) in
set_predicate Paint_d / paint_m (g D f i v) in M :=
  ⟪∃ x y U, entry_sat_l(i,x,g) ∧ Trace_d(x,D,U) ∧ entry_sat_l(i,y,f) ∧ kpair_sat_l(v,U,y)⟫

theoremₛ paint (g₀ : func g I P) (py : M.IsPowerSetOf P μ) (f₀ : func f A X)
    (sub : M.MemberSubset A I) (ds : card D ν)
    (stock : Subsets_d pairs ν μ S) (rect : prod W S X) :
    ∃ F, func F A W ∧ ∀ i v, ent i v F → Paint_d M g D f i v := by
  let ρ := (((Definable.nilEnv I).push g).push D).push f
  let φ : BinarySchema 3 := {
    code := closedₛ paint_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i v : φ.denote ρ i v ↔ Paint_d M g D f i v :=
    readₛ paint_sat_l M Z.1 ((ρ.push i).push v)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := A) (Y := W) (by
    intro i hi
    obtain_dep ⟨x,hx,ix⟩ := g₀.2.2 i (sub i hi)
    obtain_dep ⟨y,hy,iy⟩ := f₀.2.2 i hi
    obtain_dep ⟨U,cut⟩ := trace Z x D
    have small := subset_size Z (A := U) (fun z hz => ((cut z).mp hz).2) ds
    have hu := (stock U).mpr ⟨fun z hz => (py x).mp hx z ((cut z).mp hz).1,small⟩
    obtain_dep ⟨v,key⟩ := (pairs).total U y
    exact ⟨v,(rect v).mpr ⟨U,hu,y,hy,key⟩,(rel i v).mpr ⟨x,y,U,ix,cut,iy,key⟩⟩)
  exact ⟨F,fn,fun i v iv => (rel i v).mp (law i v iv)⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
