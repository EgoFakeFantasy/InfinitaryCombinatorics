import Formalizations.UniversalNull.InitialFrame
import Formalizations.UniversalNull.SamplerData
import Formalizations.UniversalNull.BorelMasks
import Formalizations.UniversalNull.InitialBoth

/-! Realize every sampler identity and all prescribed probability names on
a single actual system of forcing completions, before adding a prefix. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Birth
open scoped InfinitaryCombinatorics.Forcing
variable {Z : Type u} [TopologicalSpace Z] {I J K : Type}

open MassOp

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

variable {T : Type u} [CompleteBooleanAlgebra T] [Nonempty (Point T)]
    {p : T → ℝ≥0∞} (hp : Charge p) (pos : ∀ t, t ≠ ⊥ → 0 < p t)


set_option maxHeartbeats 1100000 in
include hp pos in
theorem initial_data_at
    (e : ForestBA (Point T) ≃o events (residual (World (Point T))))
    (rep : ∀ p, e (cone p) = opens p)
    (α : Dynamics (ForestBA (Point T)))
    (act : ∀ g p, α.map g (cone p) = cone (moveOpen g p))
    (comp : Compresses (law b a) α) :
    Nonempty (SamplerData (initialFrame b a hb ha e rep α act comp)) := by
  let F := fun (n : ℕ) (s : Fin n → Cell) (h : Apart s) =>
    Classical.choice (installed (Z := Point T) b a hb ha s h)
  let B (D : Table) := F D.n D.c D.apart
  let R (D : Table) := diracName (installHom (B D) e)
  let s (D : Table) : TableShift (law b a) D :=
    ⟨(B D).d,(B D).pieces,(B D).embedding,(B D).cover,(B D).null⟩
  let hJ := forestJ_spec b a hb ha e rep α act
  let hV := forestV_spec b a hb ha e rep α act comp
  obtain ⟨θ,h⟩ := initial_reverse b a (forestJ b a hb ha e rep α act Unit)
  refine ⟨⟨?_,?_,s,R,diracName θ,?_,?_,install_possible b a e F hb,
    initial_reverse_hit b a hb ha h (hJ Unit) act⟩⟩
  · intro I _
    exact ⟨_,(ground_quotient hp pos I).choose_spec⟩
  · intro I J _ _ f
    exact ⟨_,(positions_quotient f hp pos).choose_spec⟩
  · intro D I J _ _ f H m x
    exact forward_borel b a hb ha (B D) f rep (hJ _) (hJ _) (hV _ _) (R D).op m x
  intro J _ H m x
  exact reverse_identity b a hb ha h (hJ _) (hJ _) (hJ _) (hV _ _) (diracName θ).op m x

include hp pos hb ha in
theorem initial_data :
    ∃ S : SamplerFrame b a hb ha (ForestBA (Point T)) (mounts (Point T)) (rows (Point T)),
      Nonempty (SamplerData S) ∧
      ∀ y, y ≠ ⊥ → (⨆ g, S.baseAct.map g y) = ⊤ := by
  obtain ⟨e,r⟩ := forest_presentation (Point T)
  obtain ⟨α,c,h⟩ := open_compression b a hb ha (Point T)
  exact ⟨_,initial_data_at b a hb ha hp pos e r α h c,open_saturation α h⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
