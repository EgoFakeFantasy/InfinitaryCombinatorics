import MorassTwoSlotInterval

/-! # Existence of the first marked cut

An omitted value lies in a gap of the target marking
or strictly beyond its image. Conversely each witness to
a gap requires the indicated interval in the physical row.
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

namespace MarkSpan
variable (ctx : MarkSpan Z σ u β f t)
include ctx

theoremₛ before (ix : Rd_entry_d i x f) (iy : Rd_entry_d i y t)
    (zy : M.mem z y)
    (prior : ∀ j, M.mem j i → ∀ b, Rd_entry_d j b t → M.mem b z) :
    MarkCut_d u f t z x := by
  have oy := ctx.ob.mem (ctx.new.fn.bound_l iy).2
  refine ⟨fun j e => ?_,.inr ⟨i,ix⟩,?_⟩
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) z (prior _ ((ctx.new.strict e iy).mpr zy) _ e)
  intro j a b ja jb
  rw [← ctx.old.strict ja ix]
  exact ⟨fun bz => (ctx.new.strict jb iy).mpr (oy.transitive _ zy _ bz),
    fun ji => prior _ ji _ jb⟩

theoremₛ cut (zb : M.mem z β) (hole : Omitted_d t z) :
    ∃ x, MarkCut_d u f t z x := by
  obtainₛ A, above := ⟪i ∈ σ | ∃ y, rd_entry0_sat_l(i,y,t) ∧ z ∈ y⟫
  by_cases some : ∃ i, M.mem i A
  · obtain ⟨i,m,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) some
    obtain ⟨is,y,e,l⟩ := (above _).mp m
    obtain ⟨x,ix⟩ := ctx.old.get is
    refine ⟨x,ctx.before ix e l ?_⟩
    intro j ji b jb
    rcases ctx.ob.compare_eq_l Z.1 (ctx.new.fn.bound_l jb).2 zb with rfl|r|r
    · exact (hole _ jb).elim
    · exact r
    exact (least _ ((above _).mpr ⟨(ctx.new.fn.bound_l jb).1,_,jb,r⟩) ji).elim
  refine ⟨u,hole,.inl rfl,?_⟩
  intro i a b ia ib
  refine ⟨fun _ => (ctx.old.fn.bound_l ia).2,fun _ => ?_⟩
  rcases ctx.ob.compare_eq_l Z.1 (ctx.new.fn.bound_l ib).2 zb with rfl|r|r
  · exact (hole _ ib).elim
  · exact r
  exact (some ⟨i,(above _).mpr ⟨(ctx.new.fn.bound_l ib).1,b,ib,r⟩⟩).elim

theoremₛ available (p : MarkCut_d u f t z x) (zb : M.mem z β) (fits : FitsMarks_d m f t) :
    x = u ∨ ArrowGap_d m x := by
  rcases p.2.1 with e|⟨_,a⟩
  · exact .inl e
  exact .inr (fits _ _ a (ctx.gap p zb a))

end MarkSpan

end InfinitaryCombinatorics.Jensen.MorassTwo
