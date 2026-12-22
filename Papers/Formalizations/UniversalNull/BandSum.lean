import Formalizations.UniversalNull.BandReal

/-! Integer interval arithmetic for exact sums. A common rational
witness at a fixed mesh may be taken on that very mesh. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} {Z : M.Models ZFC}
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}

variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {hw : M.IsOmega w}
namespace Mesh

theorem split_counts {i j k n : Mesh Z hw} (kn : k ≤ n)
    (cap : i+j ≤ n) (low : i+j ≤ k+1) (hi : k ≤ i+1+(j+1)) :
    ∃ a b, (i ≤ a ∧ a ≤ i+1) ∧ (j ≤ b ∧ b ≤ j+1) ∧
      k ≤ a+b ∧ a+b ≤ k+1 ∧ a+b ≤ n := by
  rcases le_or_gt k (i+j) with e|e
  · exact ⟨i,j,⟨le_rfl,(grows _ one_pos).le⟩,⟨le_rfl,(grows _ one_pos).le⟩,e,low,cap⟩
  have le := step.mp e
  rw [add_right_comm] at le
  rcases le.eq_or_lt with a|a
  · exact ⟨i+1,j,⟨(grows _ one_pos).le,le_rfl⟩,⟨le_rfl,(grows _ one_pos).le⟩,
      a.ge,le_trans a.le (grows _ one_pos).le,le_trans a.le kn⟩
  have up := step.mp a
  rw [add_assoc (i+1)] at up
  exact ⟨i+1,j+1,⟨(grows _ one_pos).le,le_rfl⟩,⟨(grows _ one_pos).le,le_rfl⟩,
    hi,le_trans up (grows _ one_pos).le,le_trans up kn⟩

theorem band_size {n k a : Mesh Z hw} (kn : k ≤ n) (fx : Finite_d pairs w X)
    (sub : M.MemberSubset X n.val) (e : size Z hw fx = a) (h : k ≤ a ∧ a ≤ k+1) :
    Band_d pairs n.val k.val n.val X := by
  apply (within_iff n k n.small fx sub).mpr
  rw [size_self,e,mul_comm n]
  exact ⟨kn,mul_le_mul_of_nonneg_right h.1 n.nonneg,mul_le_mul_of_nonneg_right h.2 n.nonneg⟩

theorem band_sum {n i j k : Mesh Z hw} (pos : 0 < n) (hi : i ≤ n) (hj : j ≤ n) (hk : k ≤ n)
    (cap : i+j ≤ n) (low : i+j ≤ k+1) (up : k ≤ i+1+(j+1)) :
    ∃ D X Y W, Finite_d pairs w D ∧ (∃ d, M.mem d D) ∧ M.MemberSubset W D ∧
      (∀ t, M.mem t W ↔ M.mem t X ∨ M.mem t Y) ∧ (∀ t, M.mem t X → ¬ M.mem t Y) ∧
      Band_d pairs n.val i.val D X ∧ Band_d pairs n.val j.val D Y ∧ Band_d pairs n.val k.val D W := by
  obtain ⟨a,b,ia,jb,kl,ku,ab⟩ := split_counts hk cap low up
  let X := a.val
  let W := (a+b).val
  obtainₛ Y,cut := ⟪y ∈ W | y ∉ X⟫
  have xw : M.MemberSubset X W := part_le (le_add_of_nonneg_right b.nonneg)
  have yw : M.MemberSubset Y W := fun y h => ((cut y).mp h).1
  have wn := part_le ab
  have fy := ZF.finite_subset_l pairs zf (a+b).small yw
  have un : M.IsUnionOfTwo W X Y := by
    intro y
    rw [cut y]
    exact ⟨fun h => or_iff_not_imp_left.mpr fun n => ⟨h,n⟩,fun h => h.elim (xw y) And.left⟩
  have dis : M.IsDisjoint X Y := fun y h => ((cut y).mp h.2).2 h.1
  have eq := size_add (Z := Z) (hw := hw) a.small fy dis un (a+b).small
  rw [size_self,size_self] at eq
  have e : size Z hw fy = b := add_left_cancel eq.symm
  exact ⟨n.val,X,Y,W,n.small,(pos_iff n).mp pos,wn,un,fun y h k => dis y ⟨h,k⟩,
    band_size hi a.small (fun y h => wn y (xw y h)) (size_self a) ia,
    band_size hj fy (fun y h => wn y (yw y h)) e jb,
    band_size hk (a+b).small wn (size_self _) ⟨kl,ku⟩⟩

end Mesh
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
