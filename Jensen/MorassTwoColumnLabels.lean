import MorassTwoTwinShiftLaw

/-! # Ordered labels along a vertical column

Labels can be sparse. Two labelled points can always be compared at
a common later site, so a label ranks the entire column represented
by the point. No prior well-foundedness of the column order is used.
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

set_predicate ColumnLabels_d / morassTwoColumnLabels_m (D U H p J δ G) in M :=
  ⟪Formula.satisfies_isOrdinal_iff(δ) ∧ (∀ i ∈ J, i ∈ H) ∧
    (∀ t ∈ H, ∃ i ∈ J, t ∈ i) ∧
    (∀ i ∈ J, ∀ l u, Cell_d(G,i,l,u) → l ∈ δ ∧ FibrePoint_d(D,p,i,u)) ∧
    (∀ i ∈ J, ∀ l u b v, Cell_d(G,i,l,u) → Cell_d(G,i,b,v) → (l ∈ b ↔ u ∈ v)) ∧
    ∀ i ∈ J, ∀ j ∈ J, i ∈ j → ∀ l u, Cell_d(G,i,l,u) →
      ∃ v, Rise_d(D,U,p,i,u,j,v) ∧ Cell_d(G,j,l,v)⟫

set_predicate ColumnTag_d / morassTwoColumnTag_m (J G r l) in M :=
  ⟪∃ i ∈ J, ∃ u, rd_entry0_sat_l(i,u,r) ∧ Cell_d(G,i,l,u)⟫

namespace ColumnLabels_d
variable (labels : ColumnLabels_d D U H p J δ G)
include labels

theoremₛ bound (tag : ColumnTag_d J G r l) : M.mem l δ := by
  obtain ⟨_,a,_,_,c⟩ := tag
  exact (labels.2.2.2.1 _ a _ _ c).1

theoremₛ order (ctx : Along Z D N U V H p)
    (cr : Column_d D U p r) (cs : Column_d D U p s)
    (a₀ : ColumnTag_d J G r l) (b₀ : ColumnTag_d J G s b) :
    M.mem l b ↔ ColumnLt_d r s := by
  obtain ⟨i,m,u,e,c⟩ := a₀
  obtain ⟨j,n,v,f,d⟩ := b₀
  obtain ⟨_,th,it,jt⟩ := higher Z ctx.lim (labels.2.1 _ m) (labels.2.1 _ n)
  obtain ⟨_,a,tj⟩ := labels.2.2.1 _ th
  have tr := (ctx.ord.mem (labels.2.1 _ a)).transitive
  obtain ⟨_,x,q⟩ := labels.2.2.2.2.2 _ m _ a (tr _ tj _ it) _ _ c
  obtain ⟨_,y,w⟩ := labels.2.2.2.2.2 _ n _ a (tr _ tj _ jt) _ _ d
  exact (labels.2.2.2.2.1 _ a _ _ _ _ q w).trans (ctx.test cr cs
    ((cr.read e).mpr (ctx.after x)) ((cs.read f).mpr (ctx.after y))).symm

theoremₛ least (ctx : Along Z D N U V H p)
    (all : ∀ r, M.mem r X → Column_d D U p r)
    (ne : ∃ r, M.mem r X ∧ ∃ l, ColumnTag_d J G r l) :
    ∃ r, M.mem r X ∧ (∃ l, ColumnTag_d J G r l) ∧
      ∀ s, M.mem s X → ∀ b, ColumnTag_d J G s b → ¬ ColumnLt_d s r := by
  obtainₛ Y, read := ⟪l ∈ δ | ∃ r ∈ X, ColumnTag_d(J,G,r,l)⟫
  obtain ⟨r,m,l,t₀⟩ := ne
  obtain ⟨_,a,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨l,(read _).mpr ⟨labels.bound t₀,r,m,t₀⟩⟩
  obtain ⟨_,s,n,t⟩ := (read _).mp a
  refine ⟨s,n,⟨_,t⟩,?_⟩
  intro q b e tag lt
  exact min _ ((read _).mpr ⟨labels.bound tag,q,b,tag⟩)
    ((labels.order ctx (all _ b) (all _ n) tag t).mpr lt)

end ColumnLabels_d

end InfinitaryCombinatorics.Jensen.MorassTwo
