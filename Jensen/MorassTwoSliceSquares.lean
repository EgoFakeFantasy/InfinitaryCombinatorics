import MorassTwoSliceRestriction

/-! # Pullbacks between restricted embeddings

Moving up from an earlier rank and restricting the ambient embedding
commute. For the converse, the rank of an image is exactly the rank of
its source. This identifies the earlier source of every common point.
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

theoremₛ SliceRestriction_d.square
    (p : RankSlice_d δ r i X a f) (q : RankSlice_d γ s i Y b g)
    (q' : RankSlice_d γ s j Y' b' g')
    (am : Arrow_d δ γ m) (u : Fn0_d δ κ r) (v : Fn0_d γ κ s)
    (mul : Product_d m s r) (t₀ : SliceRestriction_d a b f g m t)
    (t₁ : SliceRestriction_d a' b' f' g' m n)
    (c₀ : Comparison_d a a' f f' h) (c₁ : Comparison_d b b' g g' k) :
    MarkPullback_d h t n k := by
  constructor
  · intro _ _ _ _ ab ac bd
    obtain ⟨x,y,xa,xy,yb⟩ := (t₀.2 _ _).mp ab
    exact (t₁.2 _ _).mpr ⟨x,y,c₀.product p.2.2 _ _ _ xa ac,xy,c₁.product q.2.2 _ _ _ yb bd⟩
  intro _ _ _ bd cd
  obtain ⟨y,yb,yd⟩ := (c₁.2 _ _).mp bd
  obtain ⟨x,z,xc,xz,zd⟩ := (t₁.2 _ _).mp cd
  obtain rfl := q'.2.2.injective _ _ _ yd zd
  have xx := (p.pull_rank q am u v mul xz).mpr (q.2.2.function.bound_l yb).1
  obtain ⟨a,_,xa⟩ := p.2.2.function.2.1 _ xx
  exact ⟨a,(t₀.2 _ _).mpr ⟨x,_,xa,xz,yb⟩,(c₀.2 _ _).mpr ⟨x,xa,xc⟩⟩

theoremₛ SliceRestriction_d.last (Z : M.Models ZF) (p : RankSlice_d δ r κ δ δ f)
    (q : RankSlice_d γ s κ γ γ g) (am : Arrow_d δ γ m)
    (t₀ : SliceRestriction_d δ γ f g m t) : t = m := by
  have ff := Fine.fixes_transitive Z p.2.2 p.2.1.transitive p.2.1.transitive (fun _ h => h)
  have fg := Fine.fixes_transitive Z q.2.2 q.2.1.transitive q.2.1.transitive (fun _ h => h)
  apply t₀.1.ext Z am
  intro x y z xy xz
  exact t₀.1.eq xy ((t₀.2 _ _).mpr ⟨x,z,ff _ (am.fn.bound_l xz).1,xz,fg _ (am.fn.bound_l xz).2⟩)

end InfinitaryCombinatorics.Jensen.MorassTwo
