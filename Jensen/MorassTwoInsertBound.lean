import MorassTwoInsertLabel

/-! # Comparing points in the interpolated row

If a marked point separates two omitted points, every pair of choices
is correctly ordered. Within one interval the reservation at the later
point is available at the earlier one too.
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

namespace Stretch
variable (ctx : Stretch Z D N j b u α v w t f r)
include ctx

theoremₛ lower (p : Filler_d D j b t f r z y)
    (ax : Rd_entry_d a x t) (ad : Rd_entry_d a d f) (xz : M.mem x z) : M.mem d y := by
  obtain ⟨_,_,m,h,e,n⟩ := p
  have l := (ctx.tail.2 _ _ e).below (ctx.ov.mem (ctx.tail.1.fn.bound_l e).2)
    (ctx.data.fn.bound_l ax).1
  exact (ctx.strict ctx.bn m (h.1 _ _ ax xz _ ad) n).mp l

omit ctx in
theoremₛ upper (p : Filler_d D j b t f r z y)
    (ax : Rd_entry_d a x t) (ad : Rd_entry_d a d f) (zx : M.mem z x) : M.mem y d := by
  obtain ⟨_,_,_,h,_,n⟩ := p
  exact h.2 _ _ ax zx _ _ _ ad n

theoremₛ below_filler (za : M.mem z α) (la : M.mem l α) (zl : M.mem z l)
    (nl : Omitted_d t l) (p : Filler_d D j b t f r z y)
    (min : ∀ x, M.mem x y → ¬ Filler_d D j b t f r z x)
    (q : Filler_d D j b t f r l d) : M.mem y d := by
  by_cases sep : ∃ a x, Rd_entry_d a x t ∧ M.mem z x ∧ M.mem x l
  · obtain ⟨_,_,e,m,n⟩ := sep
    obtain ⟨_,h⟩ := (ctx.act ctx.leg).get (ctx.uv _ (ctx.data.fn.bound_l e).1)
    exact (ctx.ow.mem (ctx.fill_mem q)).transitive _ (ctx.lower q e h n) _ (upper p e h m)
  obtain ⟨g,u,m,h,e,v⟩ := q
  have reserve : Reserve_d t f z g := by
    refine ⟨fun _ _ ax xz => h.1 _ _ ax ((ctx.oa.mem la).transitive _ zl _ xz),?_⟩
    intro a x ax zx
    rcases ctx.oa.compare_eq_l Z.1 (ctx.data.fn.bound_l ax).2 la with rfl|xl|lx
    · exact (nl _ ax).elim
    · exact (sep ⟨_,_,ax,zx,xl⟩).elim
    exact h.2 _ _ ax lx
  obtain ⟨_,a⟩ := ctx.tail.1.get za
  obtain ⟨b',v'⟩ := (ctx.act m).get (ctx.tail.1.fn.bound_l a).2
  have bd := (ctx.strict ctx.bn m v' v).mp ((ctx.tail.1.strict a e).mp zl)
  have fill : Filler_d D j b t f r z b' := ⟨_,_,m,reserve,a,v'⟩
  rcases ctx.ow.compare_eq_l Z.1 (ctx.fill_mem p) (ctx.fill_mem fill) with rfl|l|l
  · exact bd
  · exact (ctx.ow.mem ((ctx.act m).fn.bound_l v).2).transitive _ bd _ l
  exact (min _ l fill).elim

end Stretch

end InfinitaryCombinatorics.Jensen.MorassTwo
