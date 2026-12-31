import SubmatrixCutoffs
import NiceValues
import SubmatrixRecord

/-! Old cutoffs for a name for a cone over a directed ground set. -/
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

/-- The cutoff works for every recorded row on its cone. In
particular the condition forcing the relation is the top one. -/
theoremₛ fix_cutoff (k : ord κ) (chain : ChainAt_d pairs κ D V)
    (pre : Preord_d M S E) (dir : Cones.Directed_d pairs S E κ)
    {ψ : BinarySchema 1} (nt : Name_d M D t) (sol : Witness Z ψ b D V c N L S E t)
    (ca : Check_d M b c a) (left : Simple_d M b D N x) :
    ∃ i, M.mem i S ∧ ∀ j, M.mem j S → ent i j E →
      ∀ s, Name_d M D s → Recorded_d M b D V t j s → Forced_d M ψ D V a x s := by
  have nx := simple_name Z hb left
  have na := check_name_l M (check_range_l M zf) hb ca
  obtain_dep ⟨A,nA,read⟩ := cutoff_name Z enum surj O hb top ψ c S E nt nx
  obtain_dep ⟨i,hi,hit⟩ := Cones.ground_index Z enum surj k O hb top chain dir nA (by
    intro H gen K e chk full inj a va
    have ez := preserves_zfc_l O Z gen
    obtain_dep ⟨F,vf⟩ := name_value_l (R := V) (z := D) (U := H) nt
    obtain_dep ⟨u,vu⟩ := name_value_l (R := V) (z := D) (U := H) nx
    exact rising ez (image_preord Z ez e inj full pre) (sol H gen e chk full inj ez F vf)
      (simple_value Z O gen e chk full left vu) (read H gen e chk full inj F u a vf vu va))
  refine ⟨i,hi,fun j hj ij s ns record => force_of Z enum surj O na nx ns ?_⟩
  intro H gen K d u v vd vu vv
  have ez := preserves_zfc_l O Z gen
  have gb := at_top O hb top gen
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l O zf gen gb
  obtain_dep ⟨F,vf⟩ := name_value_l (R := V) (z := D) (U := H) nt
  obtain_dep ⟨B,vB⟩ := name_value_l (R := V) (z := D) (U := H) nA
  have ib := (checked_mem Z O gen e chk hb vB i).mpr ⟨b,gb,hit b hb⟩
  have ok := (read H gen e chk full inj F u B vf vu vB (e i)
    ((image_member_l e inj full).mpr hi)).mp ib
  have edge := (image_entry_iff_l e inj full (KP.exists_pair kp) ez.1 i j E).mp ij
  rw [qval_unique_l vd (chk c a ca)]
  exact ok (e j) ((image_member_l e inj full).mpr hj) edge v
    (recorded_entry Z O gen e chk record vf vv)

end Submatrix
end InfinitaryCombinatorics.CountableSupport
