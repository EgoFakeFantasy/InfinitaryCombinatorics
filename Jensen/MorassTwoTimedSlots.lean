import MorassTwoTimedCuts

/-! # A single increasing list realizing the schedule

All choices are canonical once the clock is fixed. Each new value
is above every earlier original mark. This uses their joint
occurrence on the original arrow.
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

set_predicate HitsMarks_d / morassTwoHitsMarks_m (q d) in M :=
  ⟪∀ j y, rd_entry0_sat_l(j,y,q) → ∃ x, rd_entry0_sat_l(x,y,d)⟫

theoremₛ Timing.timed_fn (ctx : Timing Z κ γ F N ξ q)
    (lk : M.IsLimitOrdinal κ) (plan : TerminalPlan_d κ θ γ Γ C)
    (clock : SlotClock_d C κ F ξ q p) (cw : Cell_d F ξ w A) :
    ∃ t, Fn0_d γ w t ∧ TimedMark_d C κ F ξ q p t := by
  let I := pairs Z
  obtain ⟨w',_,c,aq⟩ := ctx.mark
  have eq := (ctx.st.diag.1.eq ctx.ξn c cw).1
  subst w'
  have ow := (ctx.st.row ctx.ξn c).1
  obtainₛ t, fn, read := ⟪j ∈ γ ↦ z ∈ w | Activation_d(C,κ,F,ξ,q,p,j,z)⟫ using I
  case total =>
    intro j jg
    obtain ⟨_,e⟩ := aq.get jg
    obtain ⟨_,cut⟩ := ctx.activate lk plan clock e
    exact ⟨_,_,e,cut⟩
  case unique =>
    rintro _ _ _ _ ⟨_,e,u⟩ ⟨_,v,s⟩
    obtain rfl := aq.eq e v
    exact u.unique s Z lk.1 (ow.mem (aq.fn.bound_l e).2) clock.1
  case bound =>
    rintro _ _ _ ⟨_,e,u⟩
    exact u.le.inside ow (aq.fn.bound_l e).2
  refine ⟨t,fn0_of_function_l (ZF.modelsKP Z) fn,fun j z => (read _ _).trans ⟨And.right,?_⟩⟩
  rintro ⟨_,e,u⟩
  exact ⟨(aq.fn.bound_l e).1,_,e,u⟩

theoremₛ BirthCut_d.after (cut : BirthCut_d C κ F ξ p j y z)
    (ctx : Timing Z κ γ F N ξ q) (clock : SlotClock_d C κ F ξ q p)
    (leg : Leg_d F κ ξ d) (hits : HitsMarks_d q d)
    (iu : Rd_entry_d i u q) (jy : Rd_entry_d j y q) (ij : M.mem i j) : M.mem u z := by
  obtain ⟨_,_,_,aq⟩ := ctx.mark
  have uy := (aq.strict iu jy).mp ij
  rcases cut with ⟨rfl,_⟩|⟨_,_,_,_,_,e,c⟩
  · exact uy
  obtain ⟨_,v⟩ := hits _ _ iu
  obtain ⟨_,m⟩ := hits _ _ jy
  have pair : JointAt_d F κ ξ u y := ⟨_,_,_,leg,v,m⟩
  exact c.2.1 _ uy (pair.later ctx.st ctx.ξn (clock.2.1 _ _ e) (clock.1.fn.bound_l e).2)

theoremₛ Timing.timed (ctx : Timing Z κ γ F N ξ q)
    (lk : M.IsLimitOrdinal κ) (og : M.IsOrdinal γ) (plan : TerminalPlan_d κ θ γ Γ C)
    (clock : SlotClock_d C κ F ξ q p) (leg : Leg_d F κ ξ d) (hits : HitsMarks_d q d) :
    ∃ t, RowMark_d F ξ γ t ∧ TimedMark_d C κ F ξ q p t := by
  obtain ⟨_,_,c,_⟩ := ctx.mark
  obtain ⟨_,fn,timed⟩ := ctx.timed_fn lk plan clock c
  have ow := (ctx.st.row ctx.ξn c).1
  refine ⟨_,⟨_,_,c,arrow_of_rise Z og ow fn ?_⟩,timed⟩
  intro i j x z ix jz ij
  obtain ⟨_,iu,v⟩ := (timed _ _).mp ix
  obtain ⟨_,jy,u⟩ := (timed _ _).mp jz
  exact v.le.inside (ow.mem (fn.bound_l jz).2) (u.after ctx clock leg hits iu jy ij)

end InfinitaryCombinatorics.Jensen.MorassTwo
