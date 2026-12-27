import MorassTwoRankSlice

/-! # Comparing two initial sections

The point read over an original element is its rank in the second section.
Uniqueness makes these maps into one internal, commuting family.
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

set_predicate SliceArrow_d / morassTwoSliceArrow_m (δ r i j t) in M :=
  ⟪∃ X a f Y b g, RankSlice_d(δ,r,i,X,a,f) ∧ RankSlice_d(δ,r,j,Y,b,g) ∧
    Comparison_d(a,b,f,g,t)⟫

namespace SliceArrow_d

theoremₛ make (Z : M.Models ZF) (od : M.IsOrdinal δ) (r : M.Domain)
    (oj : M.IsOrdinal j) (ij : M.mem i j) : ∃ t, SliceArrow_d δ r i j t := by
  obtain ⟨_,_,_,p⟩ := RankSlice_d.make Z od r i
  obtain ⟨_,_,_,q⟩ := RankSlice_d.make Z od r j
  obtain ⟨_,c⟩ := comparison_ex Z p.2.2 q.2.2 (p.sub q oj ij)
  exact ⟨_,_,_,_,_,_,_,p,q,c⟩

theoremₛ read (m : SliceArrow_d δ r i j t) (Z : M.Models ZF)
    (p : RankSlice_d δ r i X a f) (q : RankSlice_d δ r j Y b g) :
    Comparison_d a b f g t := by
  obtain ⟨_,_,_,_,_,_,v,w,c⟩ := m
  obtain ⟨rfl,rfl,rfl⟩ := v.unique Z p
  obtain ⟨rfl,rfl,rfl⟩ := w.unique Z q
  exact c

theoremₛ arrow (m : SliceArrow_d δ r i j t) (Z : M.Models ZF)
    (p : RankSlice_d δ r i X a f) (q : RankSlice_d δ r j Y b g) : Arrow_d a b t := by
  have e := m.read Z p q
  refine ⟨e.1,?_⟩
  intro _ _ _ _ u v
  obtain ⟨_,xu,xv⟩ := (e.2 _ _).mp u
  obtain ⟨_,yu,yv⟩ := (e.2 _ _).mp v
  exact (p.2.2.member _ _ _ _ xu yu).symm.trans (q.2.2.member _ _ _ _ xv yv)

theoremₛ unique (m : SliceArrow_d δ r i j t) (Z : M.Models ZF)
    (n : SliceArrow_d δ r i j s) : t = s := by
  obtain ⟨_,_,_,_,_,_,p,q,_⟩ := id m
  apply (m.arrow Z p q).ext Z (n.arrow Z p q)
  intro _ _ _ e d
  exact Transitions.value_unique (n.read Z p q).1
    (((n.read Z p q).2 _ _).mpr (((m.read Z p q).2 _ _).mp e)) d

theoremₛ product (m : SliceArrow_d δ r i j t) (Z : M.Models ZF)
    (n : SliceArrow_d δ r j k s) (v : SliceArrow_d δ r i k u) : Product_d t s u := by
  obtain ⟨_,_,_,_,_,_,p,q,c⟩ := m
  obtain ⟨_,_,_,_,_,_,_,a,_⟩ := id n
  exact c.compose (n.read Z q a) (v.read Z p a) q.2.2

end SliceArrow_d

end InfinitaryCombinatorics.Jensen.MorassTwo
