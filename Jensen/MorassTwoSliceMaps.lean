import MorassTwoSliceComparison

/-! # All maps into one ordinal section

Replacement collects the unique comparisons from every earlier section, including
maps with empty domain. The relation has no entries at spurious indices.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

set_predicate SliceMaps_d / morassTwoSliceMaps_m (δ r j A) in M :=
  ⟪(∃ W, fn0_sat_l(j,W,A)) ∧ ∀ i t, rd_entry0_sat_l(i,t,A) ↔
    i ∈ j ∧ SliceArrow_d(δ,r,i,j,t)⟫

theoremₛ SliceMaps_d.make (Z : M.Models ZF) (od : M.IsOrdinal δ) (r : M.Domain)
    (oj : M.IsOrdinal j) : ∃ A, SliceMaps_d δ r j A := by
  let I := pairs Z
  obtainₛ W, _range, A, fn, read := ⟪i ∈ j ↦ t | SliceArrow_d(δ,r,i,j,t)⟫ using I
  case total => exact fun _ ij => SliceArrow_d.make Z od r oj ij
  case unique => exact fun _ _ _ _ m => m.unique Z
  exact ⟨A,⟨W,fn0_of_function_l (ZF.modelsKP Z) fn⟩,read⟩

theoremₛ SliceMaps_d.unique (m : SliceMaps_d δ r j A) (Z : M.Models ZF)
    (n : SliceMaps_d δ r j C) : A = C := by
  obtain ⟨_,f⟩ := m.1
  obtain ⟨_,g⟩ := n.1
  have ac := relation_subset Z (fn0_function_l (ZF.modelsKP Z) f).1.1
    (B := C) (fun i t e => (n.2 i t).mpr ((m.2 i t).mp e))
  have ca := relation_subset Z (fn0_function_l (ZF.modelsKP Z) g).1.1
    (B := A) (fun i t e => (m.2 i t).mpr ((n.2 i t).mp e))
  exact Z.1.eq_of_same_members _ _ fun z => ⟨ac z,ca z⟩

structure SliceTable (Z : M.Models ZF) (δ r Γ B : M.Domain) : Prop where
  od : M.IsOrdinal δ
  ord : M.IsOrdinal Γ
  rows : Morass.Table_d B Γ
  read : ∀ j, M.mem j Γ → ∀ a A, Cell_d B j a A →
    (∃ X f, RankSlice_d δ r j X a f) ∧ SliceMaps_d δ r j A

end InfinitaryCombinatorics.Jensen.MorassTwo
