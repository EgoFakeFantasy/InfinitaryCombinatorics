import Formalizations.CHBracket.CommonBoxes

/-!
# The two marginal laws for finite Boolean tests

The second homomorphism need not be complete. Its behaviour on marked
conditions suffices to read any first-row or second-row event already
certified by the corresponding component.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace MeasureAt
variable {κ : Cardinal.{0}} (M : MeasureAt κ) [OrderBot (Stage κ)]
open Forcing.Boolean Family Plan

def twice : BoundedLatticeHom (Stage κ → Stage κ → B κ) M.SquareB where
  toFun v := M.second (fun i => M.H (v i))
  map_sup' v w := by
    change M.second (fun i => M.H (v i ⊔ w i)) = _
    simp only [SupHomClass.map_sup]
    exact SupHomClass.map_sup M.second (fun i => M.H (v i)) (fun i => M.H (w i))
  map_inf' v w := by
    change M.second (fun i => M.H (v i ⊓ w i)) = _
    simp only [InfHomClass.map_inf]
    exact InfHomClass.map_inf M.second (fun i => M.H (v i)) (fun i => M.H (w i))
  map_top' := by
    change M.second (fun _ => M.H ⊤) = ⊤
    rw [TopHomClass.map_top]; exact TopHomClass.map_top M.second
  map_bot' := by
    change M.second (fun _ => M.H ⊥) = ⊥
    rw [BotHomClass.map_bot]; exact BotHomClass.map_bot M.second

theorem marked (z : M.Square ⊤) (v : Stage κ → M.C)
    (h : ∀ᶠ i in M.U, cone (M.replace z i) ≤ v i) : cone z ≤ M.second v := by
  have le : cone (M.mark z) ≤ (M.germ M.Star).lift v := by
    apply ((M.germ M.Star).read _ v).mpr
    have e : ∀ᶠ i in M.U, (M.germ M.Star).row (M.mark z) i = M.replace z i :=
      Germ.coe_eq.mp (M.germ_row (M.mark z))
    exact (e.and h).mono fun _ u => (congrArg cone u.1).le.trans u.2
  have tag : cone z ≤ M.tower.π ⊤ (cone (M.mark z)) := M.tower.tag (i := ⊤) z
  exact tag.trans (OrderHomClass.mono (M.tower.π ⊤) le)

theorem early (z : M.Square ⊤) {v : Stage κ → B κ} (h : cone z.left ≤ M.H v) :
    cone z ≤ M.twice (fun i _ => v i) := by
  refine M.marked z (fun i => M.H (fun _ => v i)) ?_
  filter_upwards [(M.read _ _).mp h,M.replace_base z] with i k e
  rw [M.constant_event,M.base_iff,e]
  exact k

theorem late (z : M.Square ⊤) {v : Stage κ → B κ} (h : cone z.right ≤ M.H v) :
    cone z ≤ M.twice (fun _ j => v j) :=
  M.marked z (fun _ => M.H v) (Eventually.of_forall fun i =>
    (cone_mono (M.replace_le z i)).trans h)

end MeasureAt

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
