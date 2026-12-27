import MorassTwoInsertBound

/-! # The interpolation map

The extra coordinates of the source let the actual diagram absorb
the whole abstract target while respecting all prescribed images.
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

theoremₛ insert_lt (za : M.mem z α) (la : M.mem l α) (zl : M.mem z l)
    (p : Inserted_d D j b t f r z y) (q : Inserted_d D j b t f r l d) : M.mem y d := by
  rcases p with ⟨_,a,c⟩|⟨_,h,min⟩ <;> rcases q with ⟨_,e,n⟩|⟨o,u,_⟩
  · exact (ctx.strict ctx.bn ctx.leg c n).mp ((ctx.data.strict a e).mpr zl)
  · exact ctx.lower u a c zl
  · exact upper h e n zl
  exact ctx.below_filler za la zl o h min u

theoremₛ insert_order (za : M.mem z α) (la : M.mem l α)
    (p : Inserted_d D j b t f r z y) (q : Inserted_d D j b t f r l d) :
    M.mem z l ↔ M.mem y d := by
  refine ⟨fun zl => ctx.insert_lt za la zl p q,?_⟩
  intro yd
  rcases ctx.oa.compare_eq_l Z.1 za la with rfl|h|h
  · obtain rfl := ctx.insert_eq p q
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ yd).elim
  · exact h
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _
    ((ctx.ow.mem (ctx.insert_mem q)).transitive _ yd _ (ctx.insert_lt la za h q p))).elim

theoremₛ interpolate : ∃ g, Arrow_d α w g ∧
    ∀ x z y, Rd_entry_d x z t → Rd_entry_d x y f → Rd_entry_d z y g := by
  let I := pairs Z
  obtainₛ g, fn, read := ⟪z ∈ α ↦ y ∈ w | Inserted_d(D,j,b,t,f,r,z,y)⟫ using I
  case total => exact fun _ za => ctx.insert za
  case unique => exact fun _ _ _ _ => ctx.insert_eq
  case bound => exact fun _ _ _ => ctx.insert_mem
  refine ⟨g,⟨fn0_of_function_l (ZF.modelsKP Z) fn,?_⟩,?_⟩
  · intro _ _ _ _ p q
    obtain ⟨za,h⟩ := (read _ _).mp p
    obtain ⟨la,u⟩ := (read _ _).mp q
    exact ctx.insert_order za la h u
  exact fun _ _ _ p q => (read _ _).mpr ⟨(ctx.data.fn.bound_l p).2,.inl ⟨_,p,q⟩⟩

end Stretch

end InfinitaryCombinatorics.Jensen.MorassTwo
