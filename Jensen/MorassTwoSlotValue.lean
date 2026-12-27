import MorassTwoWideGaps

/-! # Canonical labels in the reserved intervals

Take a pointwise minimum over all copies of the ordinal.
The minimum still increases strictly. It depends on the
interval and the index alone.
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

set_predicate RoomValue_d / morassTwoRoomValue_m (w α m x z y) in M :=
  ⟪∃ s, RoomCopy_d(w,α,m,x,s) ∧ rd_entry0_sat_l(z,y,s)⟫

set_predicate SlotValue_d / morassTwoSlotValue_m (w α m x z y) in M :=
  ⟪RoomValue_d(w,α,m,x,z,y) ∧ ∀ d ∈ y, ¬ RoomValue_d(w,α,m,x,z,d)⟫

theoremₛ RoomValue_d.mem (v : RoomValue_d w α m x z y) : M.mem y w := by
  obtain ⟨_,h,e⟩ := v
  exact (h.1.fn.bound_l e).2

theoremₛ SlotValue_d.room (v : SlotValue_d w α m x z y) : GapRoom_d m x y := by
  obtain ⟨⟨_,h,e⟩,_⟩ := v
  exact h.2 _ _ e

theoremₛ Roomy_d.slot (p : Roomy_d u w α m) (Z : M.Models ZF)
    (gap : x = u ∨ ArrowGap_d m x) (za : M.mem z α) :
    ∃ y, SlotValue_d w α m x z y := by
  obtain ⟨s,c⟩ := p.2 _ gap
  obtain ⟨b,e⟩ := c.1.get za
  obtainₛ T, read := ⟪y ∈ w | RoomValue_d(w,α,m,x,z,y)⟫
  obtain ⟨y,h,l⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨b,(read _).mpr ⟨(c.1.fn.bound_l e).2,s,c,e⟩⟩
  exact ⟨y,((read y).mp h).2,fun _ r g => l _ ((read _).mpr ⟨g.mem,g⟩) r⟩

theoremₛ SlotValue_d.minimal (v : SlotValue_d w α m x z y)
    (q : RoomValue_d w α m x z d) (Z : M.Models ZF) (ow : M.IsOrdinal w) :
    Le_d y d := by
  rcases ow.compare_eq_l Z.1 v.1.mem q.mem with e|l|l
  · exact .inl e
  · exact .inr l
  exact (v.2 _ l q).elim

theoremₛ SlotValue_d.eq (v : SlotValue_d w α m x z y)
    (q : SlotValue_d w α m x z d) (Z : M.Models ZF) (ow : M.IsOrdinal w) :
    y = d :=
  (v.minimal q.1 Z ow).antisymm Z (ow.mem q.1.mem) (q.minimal v.1 Z ow)

theoremₛ SlotValue_d.strict (v : SlotValue_d w α m x z y)
    (q : SlotValue_d w α m x l d) (Z : M.Models ZF) (ow : M.IsOrdinal w)
    (za : M.mem z α) (zl : M.mem z l) : M.mem y d := by
  obtain ⟨⟨s,c,e⟩,_⟩ := q
  obtain ⟨b,p⟩ := c.1.get za
  exact (v.minimal ⟨s,c,p⟩ Z ow).inside (ow.mem (c.1.fn.bound_l e).2) ((c.1.strict p e).mp zl)

end InfinitaryCombinatorics.Jensen.MorassTwo
