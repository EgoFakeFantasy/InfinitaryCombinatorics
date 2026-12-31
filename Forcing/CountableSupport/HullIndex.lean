import HullChain
import ConeBounds

/-! Simultaneous directedness and cofinality estimates in the traces. -/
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
set_predicate HighAt_d / highAt_m (D E f i y) in M :=
  ⟪∀ U, entry_sat_l(i,U,f) → High_d(D,E,U,y)⟫

variable (reg : M.IsRegularCardinal pairs δ) (hsys : Hulls_d pairs A μ θ δ F J f H)
include reg hsys

theoremₛ stable_union (lt : M.mem ν δ) (le : card ν μ) :
    Stable_d pairs ν F H := by
  intro B sub sm y by'
  have rows := rows_of Z hsys
  obtain_dep ⟨i,K,_,ik,bk⟩ := capture Z rows reg hsys.2.2.1 sub lt sm
  exact (hsys.2.2.1 y).mpr (.inr ⟨i,K,ik,(rows.holds i K ik) B bk (compose_size Z sm le) y by'⟩)

theoremₛ bound_row (de : ent D E J) (cut : Trace_d M D H X)
    (hi : M.mem i δ) :
    ∃ y, M.mem y X ∧ HighAt_d M D E f i y := by
  obtain_dep ⟨j,hj,ij⟩ := reg.isLimitOrdinal.2.2 i hi
  obtain_dep ⟨U,iu⟩ := (hsys.1.2.2 i).mp hi
  obtain_dep ⟨K,jk⟩ := (hsys.1.2.2 j).mp hj
  obtain_dep ⟨y,yk,high⟩ := ((rows_of Z hsys).grows j K jk i ij U iu).2 D E de
  exact ⟨y,(cut y).mpr ⟨high.1,(hsys.2.2.1 y).mpr (.inr ⟨j,K,jk,yk⟩)⟩,
    fun B ib => hsys.1.2.1.2 i U B iu ib ▸ high⟩

/-- The trace is <δ-directed, and δ many points are cofinal.
These two estimates apply even to an order with a last point. -/
theoremₛ trace_index (de : ent D E J) (cut : Trace_d M D H X) :
    Cones.Index_d pairs X E δ δ := by
  constructor
  · intro α a B sub size
    have bh : M.MemberSubset B H := fun x hx => ((cut x).mp (sub x hx)).2
    obtain_dep ⟨i,U,hi,iu,bu⟩ := capture Z (rows_of Z hsys) reg hsys.2.2.1 bh a size
    obtain_dep ⟨y,hy,high⟩ := bound_row Z reg hsys de cut hi
    exact ⟨y,hy,fun x hx => (high U iu).2 x ((cut x).mp (sub x hx)).1 (bu x hx)⟩
  let ρ := (((Definable.nilEnv D).push D).push E).push f
  let φ : BinarySchema 3 := {
    code := closedₛ highAt_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i y : φ.denote ρ i y ↔ HighAt_d M D E f i y :=
    readₛ highAt_sat_l M Z.1 ((ρ.push i).push y)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g,fn,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := δ) (Y := X) (by
    intro i hi
    obtain_dep ⟨y,hy,high⟩ := bound_row Z reg hsys de cut hi
    exact ⟨y,hy,(rel i y).mpr high⟩)
  obtainₛ R,ran := ⟪ranₛ(g)⟫
  refine ⟨R,small_range Z reg.1.1 (reflexive_size Z δ) fn.1 fn.2.1 ran,?_,?_⟩
  · intro y hy
    obtain_dep ⟨i,iy⟩ := (ran y).mp hy
    exact fn.output_mem_of_pairMember iy
  intro x hx
  obtain_dep ⟨j,hj⟩ := reg.isLimitOrdinal.2.1
  obtain ⟨xd,xh⟩ := (cut x).mp hx
  obtain_dep ⟨i,hi,U,iu,xu⟩ := locate Z (rows_of Z hsys) hsys.2.2.1 hj xh
  obtain_dep ⟨y,_,iy⟩ := fn.2.2 i hi
  exact ⟨y,(ran y).mpr ⟨i,iy⟩,((rel i y).mp (pick i y iy) U iu).2 x xd xu⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport
