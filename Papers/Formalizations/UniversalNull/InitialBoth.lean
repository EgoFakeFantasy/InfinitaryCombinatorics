import Formalizations.UniversalNull.SinglePin
import Formalizations.UniversalNull.PositionQuotient
import Formalizations.UniversalNull.ForestStrictCharge

/-! The initial amalgam with actual position embeddings and one
common pair of columns. Both quotient probabilities are strictly
positive. No sampling states occur among the hypotheses. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Birth
open scoped InfinitaryCombinatorics.Forcing
variable {Z : Type u} [TopologicalSpace Z] {I J K : Type}

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

theorem install_possible [CompactSpace Z] [Nonempty Z]
    (e : ForestBA Z ≃o events (residual (World Z)))
    (F : ∀ n (c : Fin n → Cell), Apart c → Installed Z (law b a) c) :
    (∀ s, 0 < b {s}) →
    ForwardPossible (law b a)
      (fun D v => installHom (F D.n D.c D.apart) e v ≠ ⊥) := by
  intro h x nx
  exact birth_possible b a h F (e x) (fun z => nx (e.injective
    (z.trans (BotHomClass.map_bot e).symm)))

open Relative
variable {T : Type u} [CompleteBooleanAlgebra T] [Nonempty (Point T)]
    {p : T → ℝ≥0∞} (hp : Charge p) (pos : ∀ t, t ≠ ⊥ → 0 < p t)

set_option maxHeartbeats 800000 in
include hp pos in
theorem initial_both_at
    {e : ForestBA (Point T) ≃o events (residual (World (Point T)))}
    {α : Dynamics (ForestBA (Point T))} (act : ∀ g p, α.map g (cone p) = cone (moveOpen g p))
    {j : CompleteLatticeHom (RowBA (Point T) Unit)
      (Extension (inputs b a Unit) (ForestBA (Point T)))}
    (samp : Sampling b a hb ha e α j) :
    ∃ c : Columns (labelCol (Point T) Unit) j,
      (∀ t, c.left (labelCol (Point T) Unit t) = c.right (j t)) ∧
      (∃ q, StrictName (project c.left) q) ∧ (∃ q, StrictName (project c.right) q) := by
  let F := fun (n : ℕ) (s : Fin n → Cell) (h : Apart s) =>
    Classical.choice (installed (Z := Point T) b a hb ha s h)
  let R := fun D : Table => installHom (F D.n D.c D.apart) e
  let k := fun (D : Table) (i : Fin D.n) => mountMap (Z := Point T) (onlyAt i)
  let J := fun D : Table => Classical.choice (boolean_state_strict (R D)).integral
  let β := mountAct α Unit
  let δ := α.append (tupleMotion b a hb ha Unit)
  let l : FixedAction Move (labelCol (Point T) Unit) :=
    ⟨β.map,β.one,β.mul,mount_fixed α act⟩
  let r : FixedAction Move j := ⟨δ.map,δ.one,δ.mul,samp.fixed⟩
  obtain ⟨θ,hθ⟩ := initial_reverse b a j
  refine both_directions (labelCol (Point T) Unit) j J
    (fun D => boolean_state_strict (R D)) b a hb ha (distribution _ _) (singleIso b a _) k
    (fun D i => positions_quotient (onlyAt i) hp pos) ?_ (install_possible b a e F hb)
    (mounted_free _ _).injR samp.inj l r (boolean_state_strict θ) ?_
    (initial_reverse_hit b a hb ha hθ samp act)
  · exact fun D i t => Eventually.of_forall (slot_pin b a hb ha samp (F D.n D.c D.apart) (J D) i t)
  intro t
  apply Eventually.of_forall
  intro x hx
  unfold booleanState MassOp.bit
  rw [hθ.label,indicator_of_mem (show x ∈ traceSet (j t) from hx)]

include hp pos hb ha in
theorem initial_both :
    ∃ j : CompleteLatticeHom (RowBA (Point T) Unit)
        (Extension (inputs b a Unit) (ForestBA (Point T))),
      Function.Injective j ∧
      ∃ c : Columns (labelCol (Point T) Unit) j,
        (∀ t, c.left (labelCol (Point T) Unit t) = c.right (j t)) ∧
        (∃ q, StrictName (project c.left) q) ∧ (∃ q, StrictName (project c.right) q) := by
  obtain ⟨e,r⟩ := forest_presentation (Point T)
  obtain ⟨α,_,h⟩ := open_compression b a hb ha (Point T)
  obtain ⟨j,s⟩ := initial_sampling b a hb ha e r α h Unit
  exact ⟨j,s.inj,initial_both_at b a hb ha hp pos h s⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
