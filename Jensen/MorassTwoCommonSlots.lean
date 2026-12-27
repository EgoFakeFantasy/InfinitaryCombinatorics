import MorassTwoMarkOrder

/-! # Shared values and disjointness over the common source

A common cut and a common unused position always give the
same value, even for charts with different domains. Each
individual chart meets the old image exactly in its marks.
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

theoremₛ PlacedMarks_d.common (p : PlacedMarks_d u β w α m f t g)
    (q : PlacedMarks_d u γ w α m a b h) (Z : M.Models ZF) (ow : M.IsOrdinal w)
    (e : Rd_entry_d z y g) (d : Rd_entry_d z l h)
    (r : MarkCut_d u f t z x) (s : MarkCut_d u a b z x) : y = l :=
  (p.2 _ _ _ e r).eq (q.2 _ _ _ d s) Z ow

theoremₛ MarkSpan.placed_unique (ctx : MarkSpan Z σ u β f t)
    (ow : M.IsOrdinal w) (ar : Arrow_d u w m)
    (p : PlacedMarks_d u β w α m f t g) (q : PlacedMarks_d u β w α m f t h) : g = h := by
  apply p.1.1.ext Z q.1.1
  intro z y l e d
  by_cases some : ∃ i, Rd_entry_d i z t
  · obtain ⟨i,iz⟩ := some
    obtain ⟨x,ix⟩ := ctx.old.get (ctx.new.fn.bound_l iz).1
    obtain ⟨_,v⟩ := ar.get (ctx.old.fn.bound_l ix).2
    exact (p.1.1.eq e (p.1.2.1 _ _ _ _ ix iz v)).trans (q.1.1.eq (q.1.2.1 _ _ _ _ ix iz v) d)
  obtain ⟨_,cut⟩ := ctx.cut (p.1.1.fn.bound_l e).1 (fun i v => some ⟨i,v⟩)
  exact p.common q Z ow e d cut cut

theoremₛ MarkSpan.intersection (ctx : MarkSpan Z σ u β f t)
    (ow : M.IsOrdinal w) (ar : Arrow_d u w m)
    (p : CleanMarks_d u β w m f t g) (xy : Rd_entry_d x y m) (zy : Rd_entry_d z y g) :
    ∃ i, Rd_entry_d i x f ∧ Rd_entry_d i z t := by
  by_cases some : ∃ i, Rd_entry_d i z t
  · obtain ⟨i,iz⟩ := some
    obtain ⟨a,ia⟩ := ctx.old.get (ctx.new.fn.bound_l iz).1
    obtain ⟨_,v⟩ := ar.get (ctx.old.fn.bound_l ia).2
    obtain rfl := p.1.eq zy (p.2.1 _ _ _ _ ia iz v)
    obtain rfl := ar.inj Z ctx.ou xy v
    exact ⟨i,ia,iz⟩
  obtain ⟨_,cut⟩ := ctx.cut (p.1.fn.bound_l zy).1 (fun i v => some ⟨i,v⟩)
  exact ((p.2.2 _ _ _ zy cut).missing Z ar ow ctx.ou (ctx.bound cut) _ xy).elim

end InfinitaryCombinatorics.Jensen.MorassTwo
