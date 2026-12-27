import MorassTwoCutFrontLaw
import MorassTwoClockLaw

/-! # Which canonical cuts can be read on later rows?

The first successor time at which a label is present already
sees the cut from the preceding time. Every subsequent time
inherits that cut on every incoming representation of the label.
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

set_predicate NextLabel_d / morassTwoNextLabel_m (C κ i l) in M :=
  ⟪∃ h, Formula.satisfies_isSuccessor_iff(h,i) ∧ InPlan_d(C,κ,h,l)⟫

theoremₛ InPlan_d.before_limit (visible : InPlan_d C κ j l)
    (plan : TerminalPlan_d κ θ γ Γ C) (lim : M.IsLimitOrdinal j) :
    ∃ i, M.mem i j ∧ InPlan_d C κ i l := by
  apply Classical.byContradiction
  intro no
  exact FirstPlan_d.no_limit (i := j) (j := l) ⟨visible,fun _ ij h => no ⟨_,ij,h⟩⟩ plan lim

theoremₛ SlotClock_d.seen (clock : SlotClock_d C κ F ξ q p)
    (st : Stage Z F N) (ξn : M.mem ξ N) (ok : M.IsOrdinal κ)
    (ia : Rd_entry_d i a p) (jb : Rd_entry_d j b p) (ij : M.mem i j)
    (onset : NextLabel_d C κ i l) (ly : Rd_entry_d l y q)
    (cut : JointCut_d F a ξ y v) : JointAt_d F b ξ v y := by
  obtain ⟨h,s,mark⟩ := onset
  obtain ⟨_,e⟩ := clock.1.get mark.index
  have joint := clock.2.2.2.2 _ _ _ _ s ia e _ _ _ mark ly cut
  have le : Le_d h j := by
    rcases ok.compare_eq_l Z.1 mark.index (clock.1.fn.bound_l jb).1 with rfl|hj|jh
    · exact .inl rfl
    · exact .inr hj
    rcases pred_cases Z s jh with rfl|ji
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ij).elim
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) _
      ((ok.mem (clock.1.fn.bound_l jb).1).transitive _ ij _ ji)).elim
  rcases le with rfl|hj
  · exact (clock.1.eq e jb) ▸ joint
  exact joint.later st ξn ((clock.1.strict e jb).mp hj) (clock.1.fn.bound_l jb).2

theoremₛ SlotClock_d.cut_at (clock : SlotClock_d C κ F ξ q p)
    (ctx : Timing Z κ γ F N ξ q) (ok : M.IsOrdinal κ)
    (ia : Rd_entry_d i a p) (jb : Rd_entry_d j b p) (ij : M.mem i j)
    (onset : NextLabel_d C κ i l) (ly : Rd_entry_d l y q)
    (leg : Leg_d F b ξ n) (xy : Rd_entry_d x y n) (cut : JointCut_d F a ξ y v) :
    ∃ u, JointCut_d F a b x u ∧ Rd_entry_d u v n :=
  (cut.visible_iff ctx.st ctx.ξn ((clock.1.strict ia jb).mp ij) leg xy).mp
    (clock.seen ctx.st ctx.ξn ok ia jb ij onset ly cut)

end InfinitaryCombinatorics.Jensen.MorassTwo
