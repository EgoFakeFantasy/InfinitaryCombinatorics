import MorassTwoAnchorLaw

/-! # Disjoint slots immediately below an anchored mark

At a gap of an increasing map there is a least ordinal strictly above
all preceding values. It is below the marked value and outside the
entire range. Choose these ordinals once, before any suborder is given.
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

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

set_predicate GapSlot_d / morassTwoGapSlot_m (d x z) in M :=
  ⟪∀ t ∈ x, ∀ b, rd_entry0_sat_l(t,b,d) → b ∈ z⟫

set_predicate FirstSlot_d / morassTwoFirstSlot_m (d x y z) in M :=
  ⟪z ∈ y ∧ GapSlot_d(d,x,z) ∧ ∀ b ∈ z, ¬ GapSlot_d(d,x,b)⟫

set_predicate SlotEntry_d / morassTwoSlotEntry_m (g d i z) in M :=
  ⟪∃ x y, rd_entry0_sat_l(i,x,g) ∧ rd_entry0_sat_l(x,y,d) ∧ FirstSlot_d(d,x,y,z)⟫

set_predicate GapSlots_d / morassTwoGapSlots_m (g d v) in M :=
  ⟪∀ i z, rd_entry0_sat_l(i,z,v) ↔ SlotEntry_d(g,d,i,z)⟫

theoremₛ ArrowGap_d.first_slot (gap : ArrowGap_d d x) (Z : M.Models ZF)
    (ad : Arrow_d u w d) (ow : M.IsOrdinal w) (xy : Rd_entry_d x y d) :
    ∃ z, FirstSlot_d d x y z := by
  obtain ⟨p,e,t,ty,cut⟩ := gap
  have eq := ad.eq e xy
  subst p
  obtainₛ X, read := ⟪b ∈ y | GapSlot_d(d,x,b)⟫
  obtain ⟨z,h,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨t,(read _).mpr ⟨ty,cut⟩⟩
  obtain ⟨zy,c⟩ := (read _).mp h
  exact ⟨z,zy,c,fun b bz g =>
    min b ((read b).mpr ⟨(ow.mem (ad.fn.bound_l xy).2).transitive _ zy _ bz,g⟩) bz⟩

theoremₛ FirstSlot_d.missed (s₀ : FirstSlot_d d x y z) (Z : M.Models ZF)
    (ad : Arrow_d u w d) (xy : Rd_entry_d x y d)
    (tz : Rd_entry_d t z d) : False := by
  have tx := (ad.strict tz xy).mpr s₀.1
  exact KP.mem_irrefl_d (ZF.modelsKP Z) z (s₀.2.1 t tx _ tz)

theoremₛ MarkGaps_d.slots (gap : MarkGaps_d g d) (Z : M.Models ZF)
    (ag : Arrow_d γ u g) (ad : Arrow_d u w d) (ow : M.IsOrdinal w) :
    ∃ v, Fn0_d γ w v ∧ GapSlots_d g d v := by
  let I := pairs Z
  obtainₛ v, fn, read := ⟪i ∈ γ ↦ z ∈ w | SlotEntry_d(g,d,i,z)⟫ using I
  case total =>
    intro i ig
    obtain ⟨_,ix⟩ := ag.get ig
    obtain ⟨_,xy⟩ := ad.get (ag.fn.bound_l ix).2
    obtain ⟨_,p⟩ := (gap _ _ ix).first_slot Z ad ow xy
    exact ⟨_,_,_,ix,xy,p⟩
  case unique =>
    rintro _ _ _ _ ⟨_,_,a,b,p⟩ ⟨_,_,c,e,q⟩
    obtain rfl := ag.eq a c
    obtain rfl := ad.eq b e
    rcases (ow.mem (ad.fn.bound_l b).2).compare_eq_l Z.1 p.1 q.1 with r|r|r
    · exact r
    · exact (q.2.2 _ r p.2.1).elim
    exact (p.2.2 _ r q.2.1).elim
  case bound =>
    rintro _ _ _ ⟨_,_,_,e,h⟩
    exact ow.transitive _ (ad.fn.bound_l e).2 _ h.1
  refine ⟨v,fn0_of_function_l (ZF.modelsKP Z) fn,fun i z => (read _ _).trans ⟨And.right,?_⟩⟩
  intro p
  obtain ⟨_,_,ix,_⟩ := id p
  exact ⟨(ag.fn.bound_l ix).1,p⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
