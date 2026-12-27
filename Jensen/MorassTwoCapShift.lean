import MorassTwoCapCount

/-! # Successor labels for the two ordinary branches

The inclusion admits every label in [a,b]. The shifted branch hits
the entire new interval [a,b), so its only possible label is b.
In particular the first moved point goes to a.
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

theoremₛ cap_fixed (p : Arrow_d a b f) (fix : Fixed_d a f)
    (ob : M.IsOrdinal b) (at' : Le_d a t) (tb : Le_d t b) : Cap_d a b f t := by
  refine ⟨p,tb,?_⟩
  intro x y xy
  have xa := (p.fn.bound_l xy).1
  rw [p.eq xy (fix _ xa)]
  exact at'.below (tb.ord ob) xa

theoremₛ Cap_d.fixed_bound (cap : Cap_d a b f t) (fix : Fixed_d a f)
    (Z : M.Models ZF) (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) : Le_d a t :=
  Le_d.of_sub Z oa (cap.2.1.ord ob) fun _ l => cap.2.2 _ _ (fix _ l)

namespace Shift
variable (move₀ : Shift M c a b f)
include move₀

theoremₛ start (Z : M.Models ZF) : Rd_entry_d c a f := by
  have ir := KP.mem_irrefl_d (ZF.modelsKP Z)
  obtain ⟨x,e⟩ := move₀.onto _ move₀.ab (ir a)
  rcases move₀.oa.compare_eq_l Z.1 (move₀.arr.fn.bound_l e).1 move₀.ca with eq|xc|cx
  · exact eq ▸ e
  · have xa := (move₀.arr.fn.bound_l e).1
    exact (ir _ ((move₀.arr.eq (move₀.fix _ xc) e) ▸ xa)).elim
  obtain ⟨_,d,n⟩ := move₀.move
  exact (n ((move₀.arr.strict d e).mp cx)).elim

theoremₛ last (Z : M.Models ZF) (cap : Cap_d a b f t) : t = b := by
  rcases cap.2.1 with eq|tb
  · exact eq
  have at' := cap.2.2 _ _ (move₀.start Z)
  obtain ⟨_,p⟩ := move₀.onto _ tb ((show Le_d a t from .inr at').not_lt Z (move₀.ob.mem tb))
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (cap.2.2 _ _ p)).elim

theoremₛ preimage (Z : M.Models ZF) (ay : Le_d a y) (yb : Le_d y b) :
    ∃ x, Le_d c x ∧ Le_d x a ∧ CapValue_d a f b x y := by
  rcases yb with rfl|yb
  · exact ⟨_,.inr move₀.ca,.inl rfl,.top⟩
  obtain ⟨_,p⟩ := move₀.onto _ yb (ay.not_lt Z (move₀.ob.mem yb))
  exact ⟨_,(full_cap move₀.arr).reflect_le Z move₀.oa move₀.ob
    (.inl (move₀.start Z)) (.inl p) ay,.inr (move₀.arr.fn.bound_l p).1,.inl p⟩

theoremₛ initial_value (Z : M.Models ZF) (e : Rd_entry_d x y f) (ya : M.mem y a) :
    M.mem x c ∧ x = y := by
  have xc := (move₀.arr.strict e (move₀.start Z)).mpr ya
  exact ⟨xc,move₀.arr.eq (move₀.fix _ xc) e⟩

end Shift

end InfinitaryCombinatorics.Jensen.MorassTwo
