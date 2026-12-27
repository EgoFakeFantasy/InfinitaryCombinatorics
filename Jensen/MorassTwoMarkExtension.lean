import MorassTwoMarkChoice

/-! # Strict order of the chosen labels

The two new labels may have the same cut. In that case
the common minimum construction retains their strict order.
For distinct cuts the intervening old label separates them.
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

namespace Placing
variable (ctx : Placing Z σ u β f t w α m)
include ctx

theoremₛ upper (lb : M.mem l β) (zl : M.mem z l)
    (p : MarkCut_d u f t z x) (s : SlotValue_d w α m x z y)
    (ia : Rd_entry_d i a f) (il : Rd_entry_d i l t) (ad : Rd_entry_d a d m) : M.mem y d := by
  have au := (ctx.old.fn.bound_l ia).2
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ((ctx.bound p).ord ctx.ou)
      (ctx.ou.mem au) with rfl|xa|ax
  · exact s.room.2 _ ad
  · obtain ⟨b,e⟩ := ctx.roomy.1.get (ctx.ou.transitive _ au _ xa)
    exact (ctx.ow.mem (ctx.roomy.1.fn.bound_l ad).2).transitive _
      ((ctx.roomy.1.strict e ad).mp xa) _ (s.room.2 _ e)
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _
    ((ctx.ob.mem lb).transitive _ zl _ ((p.2.2 _ _ _ ia il).mpr ax))).elim

theoremₛ increasing (zb : M.mem z β) (lb : M.mem l β) (zl : M.mem z l)
    (p : ChosenMark_d u w α m f t z y) (q : ChosenMark_d u w α m f t l d) : M.mem y d := by
  rcases p with ⟨_,_,a,b,c⟩|⟨_,g,h⟩ <;> rcases q with ⟨_,_,e,i,j⟩|⟨_,k,v⟩
  · exact (ctx.roomy.1.strict c j).mp ((ctx.old.strict a e).mp ((ctx.new.strict b i).mpr zl))
  · exact v.room.1 _ ((k.2.2 _ _ _ a b).mp zl) _ c
  · exact ctx.upper lb zl g h e i j
  rcases ctx.mono g k lb (.inr zl) with rfl|l
  · exact h.strict v Z ctx.ow (ctx.ba _ zb) zl
  exact h.room.separate v.room ctx.roomy.1 ctx.ow v.1.mem ctx.ou l (ctx.bound k)

theoremₛ order (zb : M.mem z β) (lb : M.mem l β)
    (p : ChosenMark_d u w α m f t z y) (q : ChosenMark_d u w α m f t l d) :
    M.mem z l ↔ M.mem y d := by
  refine ⟨fun zl => ctx.increasing zb lb zl p q,?_⟩
  intro yd
  rcases ctx.ob.compare_eq_l Z.1 zb lb with rfl|h|h
  · obtain rfl := ctx.single zb p q
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ yd).elim
  · exact h
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _
    ((ctx.ow.mem (ctx.value_mem q)).transitive _ yd _ (ctx.increasing lb zb h q p))).elim

end Placing

end InfinitaryCombinatorics.Jensen.MorassTwo
