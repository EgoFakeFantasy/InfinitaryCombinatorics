import MorassTwoSlotValue

/-! # Reading positions relative to all marked points

An unused position has a canonical cut in the old row. Use
the first mark above it, or the end of the row if there is no
such mark. The cut is determined by the lower marks alone.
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

set_predicate MarkCut_d / morassTwoMarkCut_m (u f t z x) in M :=
  ⟪Omitted_d(t,z) ∧ (Same_d(x,u) ∨ ∃ i, rd_entry0_sat_l(i,x,f)) ∧
    ∀ i a b, rd_entry0_sat_l(i,a,f) → rd_entry0_sat_l(i,b,t) → (b ∈ z ↔ a ∈ x)⟫

set_predicate FitsMarks_d / morassTwoFitsMarks_m (m f t) in M :=
  ⟪∀ i x, rd_entry0_sat_l(i,x,f) → ArrowGap_d(t,i) → ArrowGap_d(m,x)⟫

structure MarkSpan (Z : M.Models ZF) (σ u β f t : M.Domain) : Prop where
  os : M.IsOrdinal σ
  ou : M.IsOrdinal u
  ob : M.IsOrdinal β
  old : Arrow_d σ u f
  new : Arrow_d σ β t

namespace MarkSpan
variable (ctx : MarkSpan Z σ u β f t)
include ctx

theoremₛ bound (p : MarkCut_d u f t z x) : Le_d x u := by
  rcases p.2.1 with e|⟨_,a⟩
  · exact .inl e
  exact .inr (ctx.old.fn.bound_l a).2

theoremₛ mono (p : MarkCut_d u f t z x) (q : MarkCut_d u f t l d)
    (lb : M.mem l β) (zl : Le_d z l) : Le_d x d := by
  refine Le_d.of_sub Z ((ctx.bound p).ord ctx.ou) ((ctx.bound q).ord ctx.ou) ?_
  intro a ax
  rcases q.2.1 with rfl|⟨i,e⟩
  · exact (ctx.bound p).below ctx.ou ax
  apply Classical.byContradiction
  intro no
  have da := Le_d.lt_of_not_rev Z ((ctx.bound q).ord ctx.ou)
    ((ctx.bound p).ord ctx.ou) fun h => no (h.below ((ctx.bound q).ord ctx.ou) ax)
  obtain ⟨_,h⟩ := ctx.new.get (ctx.old.fn.bound_l e).1
  exact KP.mem_irrefl_d (ZF.modelsKP Z) _ ((q.2.2 _ _ _ e h).mp
    (zl.below (ctx.ob.mem lb) ((p.2.2 _ _ _ e h).mpr da)))

theoremₛ unique (p : MarkCut_d u f t z x) (q : MarkCut_d u f t z d)
    (zb : M.mem z β) : x = d :=
  (ctx.mono p q zb (.inl rfl)).antisymm Z ((ctx.bound q).ord ctx.ou)
    (ctx.mono q p zb (.inl rfl))

theoremₛ gap (p : MarkCut_d u f t z x) (zb : M.mem z β)
    (ix : Rd_entry_d i x f) : ArrowGap_d t i := by
  obtain ⟨y,e⟩ := ctx.new.get (ctx.old.fn.bound_l ix).1
  have zy : M.mem z y := by
    rcases ctx.ob.compare_eq_l Z.1 zb (ctx.new.fn.bound_l e).2 with rfl|l|l
    · exact (p.1 _ e).elim
    · exact l
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ((p.2.2 _ _ _ ix e).mp l)).elim
  refine ⟨y,e,z,zy,?_⟩
  intro j ji b jb
  obtain ⟨_,a⟩ := ctx.old.get (ctx.new.fn.bound_l jb).1
  exact (p.2.2 _ _ _ a jb).mpr ((ctx.old.strict a ix).mp ji)

end MarkSpan

end InfinitaryCombinatorics.Jensen.MorassTwo
