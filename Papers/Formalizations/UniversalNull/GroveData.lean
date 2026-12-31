import Formalizations.UniversalNull.GroveRho
import Formalizations.UniversalNull.SamplerActivation
import Formalizations.UniversalNull.GroveProbability
import Formalizations.UniversalNull.GroveTau

/-! Birth and activation over a nontrivial prefix. The same relative
product carries the two strictly positive quotient names. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open Relative
variable {R T : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra T]
    (f : CompleteLatticeHom R T)
variable (hi : Function.Injective f)

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

open Birth

set_option maxHeartbeats 1100000 in
theorem grove_data (p : Over f) :
    Nonempty (SamplerData (groveFrame f hi b a hb ha)) := by
  let W := fun D : Table => Classical.choice (installed (Z := Point T) b a hb ha D.c D.apart)
  let shift (D : Table) : TableShift (law b a) D :=
    ⟨(W D).d,(W D).pieces,(W D).embedding,(W D).cover,(W D).null⟩
  choose θ h using fun D => arrange_state f hi (W D)
  obtain ⟨φ,hit,rev⟩ := grove_tau f hi b a hb ha Unit
  refine ⟨⟨?_,?_,shift,(fun D => diracName (θ D)),diracName φ,?_,?_,
    grove_possible f hi b a hb W θ h,hit⟩⟩
  · intro I _
    exact Classical.choice (grove_ground_prob f hi p I)
  · intro I J _ _ d
    exact Classical.choice (grove_position_prob f hi p d)
  · intro D I J _ _ d H m x
    exact grove_rho f hi (W D) b a hb ha d (h D) (diracName (θ D)).op m x
  intro J _ H m x
  exact rev (diracName φ).op m x

theorem grove_activation (p : Over f) :
    let S := groveFrame f hi b a hb ha
    Nonempty (Over (Grove.base f)) ∧
    Nonempty (Over S.activation.baseCol.left) ∧ Nonempty (Over S.activation.baseCol.right) ∧
    Nonempty (Over S.activateArrow.y) ∧
    ∃ D : SamplerData S, S.activateArrow.Preserves D D.activate := by
  obtain ⟨D⟩ := grove_data f hi b a hb ha p
  exact ⟨grove_probability f hi p,D.activation_strict.1,D.activation_strict.2,
    D.activation_old,D,D.activation_preserves⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
