import HullTower
import ReflectRow

/-! Capture at a single row by regularity of the internal length. -/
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
set_predicate ContainsAt_d / containsAt_m (f x i) in M :=
  ⟪∃ H, entry_sat_l(i,H,f) ∧ x ∈ H⟫

variable {good : M.Domain → Prop} {next : M.Domain → M.Domain → Prop}
    (T₀ : Tower Z A θ δ f good next)
include T₀

theoremₛ locate (past : Prior_d M A f H) (jδ : M.mem j δ) (hx : M.mem x H) :
    ∃ i, M.mem i δ ∧ ContainsAt_d M f x i := by
  rcases (past x).mp hx with h | ⟨i,U,iu,h⟩
  · obtain_dep ⟨K,jk⟩ := (T₀.sequence.2.2 j).mp jδ
    exact ⟨j,jδ,K,jk,T₀.seed j K jk x h⟩
  exact ⟨i,(T₀.sequence.2.2 i).mpr ⟨U,iu⟩,U,iu,h⟩

/-- Simultaneously locate a short family at one stage, by
choosing indices internally and bounding their exact range. -/
theoremₛ capture (reg : M.IsRegularCardinal pairs δ) (past : Prior_d M A f H)
    (sub : M.MemberSubset B H) (lt : M.mem μ δ) (bound : card B μ) :
    ∃ j K, M.mem j δ ∧ ent j K f ∧ M.MemberSubset B K := by
  let ρ := (Definable.nilEnv f).push f
  let φ : BinarySchema 1 := {
    code := closedₛ containsAt_m (.bound 2) (.bound 1) .newest }
  have rel x i : φ.denote ρ x i ↔ ContainsAt_d M f x i :=
    readₛ containsAt_sat_l M Z.1 ((ρ.push x).push i)
      (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g,fn,read⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := B) (Y := δ) (by
    intro x hx
    obtain_dep ⟨i,hi,h⟩ := locate Z T₀ past lt (sub x hx)
    exact ⟨i,hi,(rel x i).mpr h⟩)
  obtainₛ R,ran := ⟪ranₛ(g)⟫
  have into : M.MemberSubset R δ := by
    intro i hi
    obtain_dep ⟨x,xi⟩ := (ran i).mp hi
    exact fn.output_mem_of_pairMember xi
  obtain_dep ⟨j,hj,high⟩ := regular_cut Z reg lt into
    (small_range Z (reg.1.1.mem lt) bound fn.1 fn.2.1 ran)
  obtain_dep ⟨K,jk⟩ := (T₀.sequence.2.2 j).mp hj
  refine ⟨j,K,hj,jk,fun x hx => ?_⟩
  obtain_dep ⟨i,_,xi⟩ := fn.2.2 x hx
  obtain_dep ⟨U,iu,xu⟩ := (rel x i).mp (read x i xi)
  exact (T₀.grows j K jk i (high i ((ran i).mpr ⟨x,xi⟩)) U iu).1 x xu

theoremₛ union_tower (hw : M.IsOmega w) (big : M.IsInfiniteCardinal pairs w θ)
    (size : card A θ) (len : card δ θ) :
    ∃ H, Prior_d M A f H ∧ card H θ ∧ M.MemberSubset A H := by
  obtain_dep ⟨H,past,sh⟩ := prior Z hw big size len T₀.sequence T₀.size
  exact ⟨H,past,sh,fun x hx => (past x).mpr (.inl hx)⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport
