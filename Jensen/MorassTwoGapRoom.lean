import MorassTwoInterpolationLaw

/-! # Room for an entire ordinal at every gap

For an entrance m, the interval just before its value at x
lies strictly above every earlier value. At the end of the
source use the whole remaining tail.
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

set_predicate GapRoom_d / morassTwoGapRoom_m (m x y) in M :=
  ⟪(∀ a ∈ x, ∀ b, rd_entry0_sat_l(a,b,m) → b ∈ y) ∧
    ∀ b, rd_entry0_sat_l(x,b,m) → y ∈ b⟫

set_predicate RoomCopy_d / morassTwoRoomCopy_m (w α m x s) in M :=
  ⟪Arrow_d(α,w,s) ∧ ∀ z y, rd_entry0_sat_l(z,y,s) → GapRoom_d(m,x,y)⟫

set_predicate Roomy_d / morassTwoRoomy_m (u w α m) in M :=
  ⟪Arrow_d(u,w,m) ∧ ∀ x, (Same_d(x,u) ∨ ArrowGap_d(m,x)) →
    ∃ s, RoomCopy_d(w,α,m,x,s)⟫

theoremₛ GapRoom_d.separate (a : GapRoom_d m x y) (b : GapRoom_d m l d)
    (p : Arrow_d u w m) (ow : M.IsOrdinal w) (dd : M.mem d w)
    (ou : M.IsOrdinal u) (xl : M.mem x l) (lu : Le_d l u) : M.mem y d := by
  obtain ⟨z,xz⟩ := p.get (lu.below ou xl)
  exact (ow.mem dd).transitive _ (b.1 _ xl _ xz) _ (a.2 _ xz)

theoremₛ GapRoom_d.missing (a : GapRoom_d m x y) (Z : M.Models ZF)
    (p : Arrow_d u w m) (ow : M.IsOrdinal w) (ou : M.IsOrdinal u)
    (xu : Le_d x u) : Omitted_d m y := by
  intro t e
  have tu := (p.fn.bound_l e).1
  have oy := ow.mem (p.fn.bound_l e).2
  have irr := KP.mem_irrefl_d (ZF.modelsKP Z) y
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (xu.ord ou) (ou.mem tu) with rfl|l|l
  · exact irr (a.2 _ e)
  · obtain ⟨_,g⟩ := p.get (ou.transitive _ tu _ l)
    exact irr (oy.transitive _ ((p.strict g e).mp l) _ (a.2 _ g))
  exact irr (a.1 _ l _ e)

theoremₛ copy_in_room (Z : M.Models ZF) (s : Arrow_d α v r) (q : Arrow_d v w g)
    (inside : ∀ t d y, Rd_entry_d t d r → Rd_entry_d d y g → GapRoom_d m x y) :
    ∃ k, RoomCopy_d w α m x k := by
  let I := pairs Z
  obtainₛ k, fn, read :=
    ⟪t ∈ α ↦ y ∈ w | ∃ d, rd_entry0_sat_l(t,d,r) ∧ rd_entry0_sat_l(d,y,g)⟫ using I
  case total =>
    intro y h
    obtain ⟨_,e⟩ := s.get h
    obtain ⟨_,a⟩ := q.get (s.fn.bound_l e).2
    exact ⟨_,_,e,a⟩
  case unique =>
    rintro _ _ _ _ ⟨_,a,b⟩ ⟨_,c,d⟩
    obtain rfl := s.eq a c
    exact q.eq b d
  case bound =>
    rintro _ _ _ ⟨_,_,e⟩
    exact (q.fn.bound_l e).2
  refine ⟨k,⟨fn0_of_function_l (ZF.modelsKP Z) fn,?_⟩,?_⟩
  · intro _ _ _ _ a b
    obtain ⟨_,_,c,d⟩ := (read _ _).mp a
    obtain ⟨_,_,e,f⟩ := (read _ _).mp b
    exact (s.strict c e).trans (q.strict d f)
  intro _ _ a
  obtain ⟨_,_,c,d⟩ := (read _ _).mp a
  exact inside _ _ _ c d

end InfinitaryCombinatorics.Jensen.MorassTwo
