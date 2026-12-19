import MorassSegmentBranch

/-! # Reading lengths from the marked initial segments

The graph B uses the ordinal of all marks at h itself. The bound
on that row may be far larger, and cannot serve as its length.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate MarkLength_d / markLength_m (D h z) in M :=
  ⟪∀ y, y ∈ z ↔ rd_entry0_sat_l(h,y,D)⟫

theoremₛ NodeRows.length (rows : NodeRows Z κ θ D) (hk : M.mem h κ) :
    ∃ z, M.mem z κ ∧ MarkLength_d D h z := by
  obtainₛ z, cut := ⟪y ∈ κ | rd_entry0_sat_l(h,y,D)⟫
  have read : MarkLength_d D h z :=
    fun y => (cut y).trans ⟨And.right,fun m => ⟨rows.small m,m⟩⟩
  have tr : M.TransitiveSet z := fun y yz t ty =>
    (read _).mpr ((rows.rows.1 _ _ ((read _).mp yz)).2 _ ty)
  have zo := KP.ordinal_of_transitive_l (ZF.modelsKP Z) tr
    (fun y yz => rows.ko.mem ((cut _).mp yz).1)
  obtain ⟨d,dk,b⟩ := rows.rows.2 _ hk
  exact ⟨z,ordinal_down_l (ZF.modelsKP Z) zo rows.ko
    (fun y yz => b y ((read _).mp yz)) dk,read⟩

theoremₛ NodeRows.lengths (rows : NodeRows Z κ θ D) :
    ∃ B, (∀ h z, Rd_entry_d h z B ↔ M.mem h κ ∧ M.mem z κ ∧ MarkLength_d D h z) ∧
      ∀ h, M.mem h κ → ∃ z, M.mem z κ ∧ Rd_entry_d h z B ∧ MarkLength_d D h z := by
  let I := pairs Z
  obtainₛ B, _rel, read := ⟪h, z ∈ κ | MarkLength_d(D,h,z)⟫ using I
  refine ⟨B,read,?_⟩
  intro h hk
  obtain ⟨z,zk,len⟩ := rows.length hk
  exact ⟨z,zk,(read _ _).mpr ⟨hk,zk,len⟩,len⟩

end InfinitaryCombinatorics.Jensen.Morass
