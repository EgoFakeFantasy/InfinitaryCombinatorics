import MorassTwoSliceMaps

/-! # The internal table of collapsed sections

Collect all rows at once. An arrow in the resulting table is exactly a
comparison of collapses, so both inclusions of the range are available.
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

namespace SliceTable

theoremₛ make (Z : M.Models ZF) (od : M.IsOrdinal δ) (r : M.Domain)
    (o : M.IsOrdinal Γ) : ∃ B, SliceTable Z δ r Γ B := by
  let I := pairs Z
  obtainₛ W, _range, B, fn, read := ⟪j ∈ Γ ↦ z | ∃ X a f A,
    kpair_sat_l(z,a,A) ∧ RankSlice_d(δ,r,j,X,a,f) ∧ SliceMaps_d(δ,r,j,A)⟫ using I
  case total =>
    intro j jg
    obtain ⟨X,a,f,p⟩ := RankSlice_d.make Z od r j
    obtain ⟨A,q⟩ := SliceMaps_d.make Z od r (o.mem jg)
    obtain ⟨_,k⟩ := I.total a A
    exact ⟨_,X,a,f,A,k,p,q⟩
  case unique =>
    rintro _ _ _ _ ⟨_,_,_,_,k,p,q⟩ ⟨_,_,_,_,l,s,t⟩
    obtain ⟨_,rfl,_⟩ := p.unique Z s
    obtain rfl := q.unique Z t
    exact kpair_unique_l M Z.1 k l
  have c := fn0_of_function_l (ZF.modelsKP Z) fn
  refine ⟨B,od,o,⟨?_,?_⟩,?_⟩
  · intro j jg
    obtain ⟨_,_,e⟩ := c.2.1 _ jg
    obtain ⟨_,_,_,_,_,k,_⟩ := (read _ _).mp e
    exact ⟨_,_,_,e,k⟩
  · rintro _ _ _ _ _ _ ⟨_,e,k⟩ ⟨_,d,l⟩
    obtain rfl := Transitions.value_unique c e d
    exact kpair_injective_l M k l
  rintro _ _ _ _ ⟨_,e,k⟩
  obtain ⟨_,_,_,_,_,l,p,q⟩ := (read _ _).mp e
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M k l
  exact ⟨⟨_,_,p⟩,q⟩

variable (ctx : SliceTable Z δ r Γ B)
include ctx

theoremₛ maps (jg : M.mem j Γ) (ij : M.mem i j) :
    Map_d B i j t ↔ SliceArrow_d δ r i j t := by
  constructor
  · rintro ⟨_,_,_,c,e⟩
    exact (((ctx.read _ jg _ _ c).2.2 _ _).mp e).2
  intro a
  obtain ⟨_,_,c⟩ := ctx.rows.cell jg
  exact ⟨ij,_,_,c,((ctx.read _ jg _ _ c).2.2 _ _).mpr ⟨ij,a⟩⟩

theoremₛ leg (jg : M.mem j Γ) (ij : M.mem i j) : ∃ t, Map_d B i j t := by
  obtain ⟨t,a⟩ := SliceArrow_d.make Z ctx.od r (ctx.ord.mem jg) ij
  exact ⟨t,(ctx.maps jg ij).mpr a⟩

end SliceTable

end InfinitaryCombinatorics.Jensen.MorassTwo
