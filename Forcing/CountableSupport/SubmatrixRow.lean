import SubmatrixRecord
import NiceValues

/-! Selecting a nice name for a value of the generic cone. -/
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
variable (enum : Nat → M.Domain) (surj : Function.Surjective enum)
    (O : order D V D) (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
include enum surj O hb top

/-- Normalize one row globally. Its original value at each
generic is a subset of the checked answer domain. -/
theoremₛ record_row (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w ν)
    (cc : Ccc_d M pairs ν D V D) (sl : card L ν)
    {ψ : BinarySchema 1} (nt : Name_d M D t) (sol : Witness Z ψ b D V c N L S E t)
    (hi : M.mem i S) :
    ∃ s, Nice_d pairs ν b D L s ∧ Recorded_d M b D V t i s := by
  obtain_dep ⟨j,cj,nj,_⟩ := zf_check_l M zf hb i
  let φ : UnarySchema 2 := ⟨rowCode.code⟩
  let ρ := ((Definable.nilEnv t).push t).push j
  have rel {K : Structure.{u}} (ez : K.Models ZFC) (ξ : Env K 2) (y : K.Domain) :
      φ.denote ξ y ↔ Entry_d K (ξ.bound 0) y (ξ.bound 1) :=
    readₛ entry_sat_l K ez.1 (ξ.push y) (.bound 1) .newest (.bound 2)
  obtain_dep ⟨u,nu,ok⟩ := select Z enum surj O hb top φ ρ
    (Fin.cases nj (Fin.cases nt (fun k => Fin.elim0 k))) (by
    intro H gen ξ val
    have ez := preserves_zfc_l O Z gen
    obtain_dep ⟨e,chk,full,inj⟩ := check_map_l O zf gen (at_top O hb top gen)
    obtain_dep ⟨X,Y,T,_,_,_,fn,_⟩ := sol H gen e chk full inj ez (ξ.bound 1) (val 1)
    have eq : ξ.bound 0 = e i := qval_unique_l (val 0) (chk i j cj)
    obtain_dep ⟨y,_,entry⟩ := fn.2.2 (ξ.bound 0) ((full S _).mpr ⟨i,hi,eq.symm⟩)
    exact ⟨y,(rel ez ξ y).mpr entry⟩)
  obtain_dep ⟨s,nice,same⟩ := normalize Z hw O hb inf cc sl nu
  refine ⟨s,nice,j,cj,force_of Z enum surj O nt nj (simple_name Z hb nice.1) ?_⟩
  intro H gen K F a y vf va vy
  have ez := preserves_zfc_l O Z gen
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l O zf gen (at_top O hb top gen)
  obtain_dep ⟨X,Y,T,_,py,_,fn,_⟩ := sol H gen e chk full inj ez F vf
  obtain_dep ⟨x,vx⟩ := name_value_l (R := V) (z := D) (U := H) nu
  let ξ := (⟨Surface.sp_cons a (Surface.sp_cons F Fin.elim0),fun _ => F⟩ : Env K 2)
  have entry : Entry_d K a x F := (rel ez ξ x).mp
    (ok H gen ξ (Fin.cases va (Fin.cases vf (fun k => Fin.elim0 k))) x vx)
  have vs := same_value Z O gen e chk full hb nice.1 same vx
    ((py x).mp (fn.output_mem_of_pairMember entry))
  exact (rowCode_iff ez.1).mpr (qval_unique_l vs vy ▸ entry)

end Submatrix
end InfinitaryCombinatorics.CountableSupport
