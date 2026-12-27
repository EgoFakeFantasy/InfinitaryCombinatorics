import MorassTwoTimedSlots
import MorassTwoSwitchSquare

/-! # Pulling back an exact intersection of labelled ranges

The intersection of a marked list and an arrow determines a
unique increasing lift along the arrow. The same test works at
each level of the chosen clock.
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

set_predicate ExactImage_d / morassTwoExactImage_m (m t n) in M :=
  ⟪∀ j y, rd_entry0_sat_l(j,y,t) →
    ((∃ x, rd_entry0_sat_l(x,y,n)) ↔ ∃ i, rd_entry0_sat_l(i,j,m))⟫

set_predicate MarkFiber_d / morassTwoMarkFiber_m (m t n i x) in M :=
  ⟪∃ j y, rd_entry0_sat_l(i,j,m) ∧ rd_entry0_sat_l(j,y,t) ∧ rd_entry0_sat_l(x,y,n)⟫

theoremₛ ExactImage_d.lift (h : ExactImage_d m t n) (Z : M.Models ZF)
    (ou : M.IsOrdinal u) (am : Arrow_d σ γ m) (at₀ : Arrow_d γ w t)
    (an' : Arrow_d u w n) : ∃ r, Arrow_d σ u r ∧ MarkPullback_d m r t n := by
  let I := pairs Z
  obtainₛ r, fn, read := ⟪i ∈ σ ↦ x ∈ u | MarkFiber_d(m,t,n,i,x)⟫ using I
  case total =>
    intro i is'
    obtain ⟨_,ij⟩ := am.get is'
    obtain ⟨_,jy⟩ := at₀.get (am.fn.bound_l ij).2
    obtain ⟨_,xy⟩ := (h _ _ jy).mpr ⟨i,ij⟩
    exact ⟨_,_,_,ij,jy,xy⟩
  case unique =>
    rintro _ _ _ _ ⟨_,_,e,f',g'⟩ ⟨_,_,k,l,p⟩
    obtain rfl := am.eq e k
    obtain rfl := at₀.eq f' l
    exact an'.inj Z ou g' p
  case bound =>
    rintro _ _ _ ⟨_,_,_,_,xy⟩
    exact (an'.fn.bound_l xy).1
  refine ⟨r,⟨fn0_of_function_l (ZF.modelsKP Z) fn,?_⟩,?_,?_⟩
  · intro i k x z ix kz
    obtain ⟨_,_,_,e,f',g'⟩ := (read _ _).mp ix
    obtain ⟨_,_,_,o,l,v⟩ := (read _ _).mp kz
    exact (am.strict e o).trans ((at₀.strict f' l).trans (an'.strict g' v).symm)
  · intro i x j y ix ij xy
    obtain ⟨_,_,_,e,f',g'⟩ := (read _ _).mp ix
    obtain rfl := am.eq ij e
    obtain rfl := an'.eq xy g'
    exact f'
  intro x j y xy jy
  obtain ⟨_,ij⟩ := (h _ _ jy).mp ⟨_,xy⟩
  exact ⟨_,(read _ _).mpr ⟨(am.fn.bound_l ij).1,_,_,ij,jy,xy⟩,ij⟩

theoremₛ TimedMark_d.exact_image (timed : TimedMark_d C κ F ξ q p t)
    (ctx : Timing Z κ γ F N ξ q) (ok : M.IsOrdinal κ) (plan : TerminalPlan_d κ θ γ Γ C)
    (clock : SlotClock_d C κ F ξ q p) (ha : Rd_entry_d h a p) (at₀ : Map_d C h κ m)
    (leg : Leg_d F a ξ n) (hits : HitsMarks_d q n) : ExactImage_d m t n := by
  intro j z jz
  obtain ⟨y,jy,c⟩ := (timed _ _).mp jz
  obtain ⟨_,xy⟩ := hits _ _ jy
  have vis := c.visible ctx ok plan clock jy ha
  constructor
  · rintro ⟨_,v⟩
    exact (vis.mp ⟨_,_,_,leg,v,xy⟩).read plan at₀
  rintro ⟨_,ij⟩
  rcases c.le with rfl|zy
  · exact ⟨_,xy⟩
  exact (vis.mpr ⟨_,_,at₀,ij⟩).read_below ctx.st ctx.ξn zy leg xy

end InfinitaryCombinatorics.Jensen.MorassTwo
