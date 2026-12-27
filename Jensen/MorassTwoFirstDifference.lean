import MorassTwoAlternateLaw
import MorassTwoUpperGaps
import MorassTwoFinalRungs

/-! # The first difference of two horizontal maps

At the least input with different outputs the larger value leaves
a gap. Thus locating a disagreement only requires one gap preimage.
The two maps need not be comparable pointwise.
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

set_predicate DifferAt_d / morassTwoDifferAt_m (f g x) in M :=
  ⟪∃ y z, rd_entry0_sat_l(x,y,f) ∧ rd_entry0_sat_l(x,z,g) ∧ ¬ Same_d(y,z)⟫

set_predicate FirstDifference_d / morassTwoFirstDifference_m (f g x) in M :=
  ⟪DifferAt_d(f,g,x) ∧ ∀ u ∈ x, ¬ DifferAt_d(f,g,u)⟫

theoremₛ DifferAt_d.first (d : DifferAt_d f g x) (Z : M.Models ZF) (af : Arrow_d a b f)
    (oa : M.IsOrdinal a) : ∃ t, Le_d t x ∧ FirstDifference_d f g t := by
  obtainₛ X, read := ⟪u ∈ a | Le_d(u,x) ∧ DifferAt_d(f,g,u)⟫
  obtain ⟨_,_,e,_⟩ := id d
  have xa := (af.fn.bound_l e).1
  obtain ⟨t,m,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨x,(read _).mpr ⟨xa,.inl rfl,d⟩⟩
  obtain ⟨ta,l,h⟩ := (read _).mp m
  exact ⟨t,l,h,fun u ut v => least _ ((read _).mpr
    ⟨oa.transitive _ ta _ ut,.inr (l.below (oa.mem xa) ut),v⟩) ut⟩

theoremₛ FirstDifference_d.unique (p₀ : FirstDifference_d f g x) (Z : M.Models ZF)
    (af : Arrow_d a b f) (oa : M.IsOrdinal a) (p₁ : FirstDifference_d f g y) : x = y := by
  obtain ⟨_,_,u,_⟩ := p₀.1
  obtain ⟨_,_,v,_⟩ := p₁.1
  rcases oa.compare_eq_l Z.1 (af.fn.bound_l u).1 (af.fn.bound_l v).1 with eq|h|h
  · exact eq
  · exact (p₁.2 _ h p₀.1).elim
  exact (p₀.2 _ h p₁.1).elim

theoremₛ FirstDifference_d.gap (p₀ : FirstDifference_d f g x) (Z : M.Models ZF)
    (af : Arrow_d a b f) (ag : Arrow_d a b g) (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) :
    ArrowGap_d f x ∨ ArrowGap_d g x := by
  obtain ⟨⟨y,z,xy,xz,ne⟩,first⟩ := p₀
  have sub := oa.transitive _ (af.fn.bound_l xy).1
  rcases ob.compare_eq_l Z.1 (af.fn.bound_l xy).2 (ag.fn.bound_l xz).2 with eq|h|h
  · exact (ne eq).elim
  · right
    refine ⟨_,xz,_,h,?_⟩
    intro u ux v uv
    obtain ⟨w,uw⟩ := af.get (sub _ ux)
    obtain rfl := Classical.byContradiction (fun n : w ≠ v => first _ ux ⟨_,_,uw,uv,n⟩)
    exact (af.strict uw xy).mp ux
  left
  refine ⟨_,xy,_,h,?_⟩
  intro u ux v uv
  obtain ⟨w,uw⟩ := ag.get (sub _ ux)
  obtain rfl := Classical.byContradiction (fun n : v ≠ w => first _ ux ⟨_,_,uv,uw,n⟩)
  exact (ag.strict uw xz).mp ux

end InfinitaryCombinatorics.Jensen.MorassTwo
