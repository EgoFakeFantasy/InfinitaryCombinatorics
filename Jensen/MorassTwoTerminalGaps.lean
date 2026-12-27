import MorassTwoLimitBindings

/-! # Exact behavior after an arbitrary incoming arrow

Precomposition adds exactly the gaps of the incoming map and
the preimages of the gaps seen at the old marked rows. Both the
map and its product are actual members of the final diagram.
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

set_predicate LaterGap_d / morassTwoLaterGap_m (S R i x) in M :=
  ⟪∃ j ∈ S, ∃ g, Map_d(R,i,j,g) ∧ ArrowGap_d(g,x)⟫

set_predicate TerminalGaps_d / morassTwoTerminalGaps_m (S R U) in M :=
  ⟪∀ i f, rd_entry0_sat_l(i,f,U) → ∀ x, ArrowGap_d(f,x) ↔ LaterGap_d(S,R,i,x)⟫

set_predicate LimitBehavior_d / morassTwoLimitBehavior_m (D θ S R F U) in M :=
  ⟪TerminalGaps_d(S,R,U) ∧
    (∀ i ∈ S, ∀ j g f, Map_d(R,i,j,g) → rd_entry0_sat_l(j,f,U) → Freezes_d(g,f)) ∧
    ∀ i f, rd_entry0_sat_l(i,f,U) →
      (∀ x, Pt_d(D,i,x) → (∀ j ∈ S, ∀ g, Map_d(R,i,j,g) → rd_entry0_sat_l(x,x,g)) →
        rd_entry0_sat_l(x,x,f)) ∧
      (∀ x y, rd_entry0_sat_l(x,y,f) → (∀ j ∈ S, ∀ g a, Map_d(R,i,j,g) →
        rd_entry0_sat_l(x,a,g) → Straight_d(g,a)) → Straight_d(f,y)) ∧
      ∀ l s t, Map_d(D,l,i,s) → Map_d(F,l,θ,t) → Product_d(s,f,t) →
        ∀ x, ArrowGap_d(t,x) ↔ (ArrowGap_d(s,x) ∨
          ∃ y, rd_entry0_sat_l(x,y,s) ∧ LaterGap_d(S,R,i,y))⟫

namespace CompletedTransport
variable (ctx : CompletedTransport Z D θ S R F J U)
include ctx

theoremₛ incoming_gaps (r : Rd_entry_d i f U) (m : Map_d D l i s)
    (n : Map_d F l θ t) (pr : Product_d s f t) :
    ArrowGap_d t x ↔ ArrowGap_d s x ∨ ∃ y, Rd_entry_d x y s ∧ LaterGap_d S R i y := by
  have it := (ctx.last r).1
  have ij := ctx.front.down ctx.tj it
  obtain ⟨_,_,a⟩ := ctx.front.cell (ctx.front.down ctx.tj n.1)
  obtain ⟨_,_,b⟩ := ctx.front.cell ij
  obtain ⟨_,_,c⟩ := ctx.front.cell ctx.tj
  have u := ctx.front.arrow ij a b (ctx.keep.leg it m)
  have v := ctx.front.arrow ctx.tj b c (ctx.last r)
  have w := ctx.front.arrow ctx.tj a c n
  constructor
  · intro gap
    obtain ⟨_,xz,_⟩ := id gap
    obtain ⟨y,xy⟩ := u.get (w.fn.bound_l xz).1
    rcases gap.factors Z u v w (ctx.front.row ctx.tj c).1 pr xy with e|e
    · exact .inl e
    exact .inr ⟨y,xy,(ctx.gap_iff r).mp e⟩
  rintro (e|⟨_,xy,e⟩)
  · exact e.lift_first u v w (ctx.front.row ij b).1 pr
  exact ((ctx.gap_iff r).mpr e).lift_last u v w pr xy

theoremₛ behavior (freeze : FrozenGaps_d S R) : LimitBehavior_d D θ S R F U :=
  ⟨fun _ _ r _ => ctx.gap_iff r,fun _ l _ _ _ => ctx.freezes freeze l,
    fun _ _ r => ⟨fun _ => ctx.fixed r,fun _ _ => ctx.straight r,
      fun _ _ _ s t p _ => ctx.incoming_gaps r s t p⟩⟩

end CompletedTransport

end InfinitaryCombinatorics.Jensen.MorassTwo
