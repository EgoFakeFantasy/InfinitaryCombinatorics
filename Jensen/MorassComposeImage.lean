import MorassContinuousBranches

/-! # Composing a collapse with the restriction to a copied set

The domain of the resulting collapse is exactly the original
subset. The equivalence on its graph also transports membership
tests on smaller copied subsets.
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

theoremₛ compose_copy (Z : M.Models ZF)
    (iso : Mc_iso_d H V f) (cp : Copies_d f X P) (g : Mc_iso_d P W k) :
    ∃ j, Mc_iso_d X W j ∧
      ∀ x y, Rd_entry_d x y j ↔ ∃ z, M.mem z P ∧ Rd_entry_d x z f ∧ Rd_entry_d z y k := by
  let I := pairs Z
  obtainₛ j, fn, read := ⟪x ∈ X ↦ y ∈ W |
    ∃ z ∈ P, rd_entry0_sat_l(x,z,f) ∧ rd_entry0_sat_l(z,y,k)⟫ using I
  case total =>
    intro x xx
    obtain ⟨z,zp,xz⟩ := cp.1 _ xx
    obtain ⟨y,_,zy⟩ := g.function.2.1 _ zp
    exact ⟨y,z,zp,xz,zy⟩
  case bound =>
    rintro _ _ _ ⟨_,_,_,zy⟩
    exact (g.function.bound_l zy).2
  case unique =>
    rintro _ _ _ _ ⟨_,_,a,b⟩ ⟨_,_,c,d⟩
    obtain rfl := Transitions.value_unique iso.function a c
    exact Transitions.value_unique g.function b d
  have val x y : Rd_entry_d x y j ↔
      ∃ z, M.mem z P ∧ Rd_entry_d x z f ∧ Rd_entry_d z y k := by
    refine (read _ _).trans ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨_,zp,e,_⟩ := h
    exact (cp.at_edge iso e).mpr zp
  refine ⟨j,⟨⟨fn0_of_function_l (ZF.modelsKP Z) fn,?_,?_⟩,?_⟩,val⟩
  · intro y yw
    obtain ⟨z,zy⟩ := g.onto _ yw
    have zp := (g.function.bound_l zy).1
    obtain ⟨x,_,xz⟩ := cp.2 _ zp
    exact ⟨x,(val _ _).mpr ⟨z,zp,xz,zy⟩⟩
  · intro _ _ _ _ a b
    obtain ⟨_,_,e,h⟩ := (val _ _).mp a
    obtain ⟨_,_,u,d⟩ := (val _ _).mp b
    exact (iso.member _ _ _ _ e u).trans (g.member _ _ _ _ h d)
  intro _ _ _ a b
  obtain ⟨_,_,e,h⟩ := (val _ _).mp a
  obtain ⟨_,_,u,d⟩ := (val _ _).mp b
  obtain rfl := g.injective _ _ _ h d
  exact iso.injective _ _ _ e u

theoremₛ VisibleReduction_d.pull_copy (h : VisibleReduction_d Y P Q)
    (Z : M.Models ZF) (iso : Mc_iso_d H V f) (cp : Copies_d f X P)
    (cq : Copies_d f J Q) : VisibleReduction_d Y X J := by
  obtain ⟨W,wy,k,tw,g,read⟩ := h
  obtain ⟨j,u,val⟩ := compose_copy Z iso cp g
  refine ⟨W,wy,j,tw,u,?_⟩
  intro x y e
  obtain ⟨z,_,xz,zy⟩ := (val _ _).mp e
  exact (cq.at_edge iso xz).trans (read z y zy)

end InfinitaryCombinatorics.Jensen.Morass
