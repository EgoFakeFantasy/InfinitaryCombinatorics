import Formalizations.MeetingMADBoundary.Search
import Formalizations.MeetingMADBoundary.Destruction

namespace Formalizations.MeetingMADBoundary
open Set Cardinal InfinitaryCombinatorics InfinitaryCombinatorics.Invariants
open InfinitaryCombinatorics.MADTheory InfinitaryCombinatorics.SetIdeal
open InfinitaryCombinatorics.Forcing

variable {α : Type*} [LinearOrder α] [WellFoundedLT α]

/-- Exactly the first-exit cohort of a proper constant nofork segment,
excluding the genuine split at its right endpoint. This definition
contains neither a branch escape premise nor a forcing conclusion. -/
def stepCohort {D : CutSystem α} {E : Set (Set ℕ)} {st : SearchState D E}
    (step : SplitStep st) (terminal : E → Label α) : Set (Set ℕ) :=
  {a | ∃ ha : a ∈ E, (st.held ∩ a).Infinite ∧
    ∃ b : Bool, ∃ t : α, st.label.stop ≤ t ∧ t < step.split ∧
      Label.FirstDisagree (step.child b).label (terminal ⟨a,ha⟩) t}

variable [NoMaxOrder α] [OrderBot α]

/-- A completed immutable system produces a finite fork tree from any
ordinary-positive starting raw, by actual transfinite nofork choices
up to the next genuine split. -/
noncomputable def completedTree {D : CutSystem α} {E : Set (Set ℕ)}
    (det : FullDetector D E) (Y : Set ℕ) (hp : ¬ InIdeal E Y)
    (terminal : E → Label α)
    (priv : ∀ a : E, ∃ t < (terminal a).stop, chosen D (terminal a).bit t = a.val)
    (follows : ∀ a : E, ∀ t < (terminal a).stop,
      AlmostSubset a.val (chosen D (terminal a).bit t)) : ActualForkTree α E :=
  buildActualForkTree det nextPosition (rootState ⊥ (fun _ => bot_le) Y hp)
    (fun _ => bot_le) terminal priv follows

theorem completed_cohort_eq {D : CutSystem α} {E : Set (Set ℕ)}
    (det : FullDetector D E) (Y : Set ℕ) (hp : ¬ InIdeal E Y)
    (terminal : E → Label α)
    (priv : ∀ a : E, ∃ t < (terminal a).stop, chosen D (terminal a).bit t = a.val)
    (follows : ∀ a : E, ∀ t < (terminal a).stop,
      AlmostSubset a.val (chosen D (terminal a).bit t)) (s : List Bool) :
    (completedTree det Y hp terminal priv follows).cohort s =
      stepCohort (nextSplit det nextPosition
        (searchTree det nextPosition (rootState ⊥ (fun _ => bot_le) Y hp) s)) terminal := rfl

/-- M1: immutable private labels and label following.
M2: the full ordinary branch detector.
M3: only the proper nofork cohorts actually visited by the generated
finite tree need cardinality below b. No proper-stage size bound on the
final actor family is assumed. This is the exact ground combinatorial
boundary before a forcing reduction. -/
theorem completed_unique_visits {D : CutSystem α} {E : Set (Set ℕ)}
    (ha : ADFamily E) (det : FullDetector D E) (Y : Set ℕ) (hp : ¬ InIdeal E Y)
    (terminal : E → Label α)
    (priv : ∀ a : E, ∃ t < (terminal a).stop, chosen D (terminal a).bit t = a.val)
    (follows : ∀ a : E, ∀ t < (terminal a).stop,
      AlmostSubset a.val (chosen D (terminal a).bit t))
    (nofork_bound : ∀ s, #((completedTree det Y hp terminal priv follows).cohort s) < boundingNumber) :
    ∃ p : List Bool → ℕ, Function.Injective p ∧
      ∀ e ∈ E, (Sacks.visits (p ⁻¹' e)).Subsingleton := by
  obtain ⟨p,hp',_,h⟩ := actual_fork_unique_visits ha
    (completedTree det Y hp terminal priv follows) nofork_bound
  exact ⟨p,hp',h⟩

/-- Full native Boolean endpoint under precisely the completed-tree
hypotheses. In particular every forcing adding a new real destroys
maximality of a MAD output satisfying these hypotheses. -/
theorem completed_by_new_real {D : CutSystem α} {E : Set (Set ℕ)}
    (ha : ADFamily E) (det : FullDetector D E) (Y : Set ℕ) (hp : ¬ InIdeal E Y)
    (terminal : E → Label α)
    (priv : ∀ a : E, ∃ t < (terminal a).stop, chosen D (terminal a).bit t = a.val)
    (follows : ∀ a : E, ∀ t < (terminal a).stop,
      AlmostSubset a.val (chosen D (terminal a).bit t))
    (nofork_bound : ∀ s, #((completedTree det Y hp terminal priv follows).cohort s) < boundingNumber) :
    Sacks.ByNewReal (generatedIdeal E) :=
  actual_fork_by_new_real ha (completedTree det Y hp terminal priv follows) nofork_bound

/-- Convenient formulation when the original chronological H lemma
gives the bound on each actual constant nofork step, not a separately
chosen family of finite trees. -/
theorem completed_by_new_real_step_bound {D : CutSystem α} {E : Set (Set ℕ)}
    (ha : ADFamily E) (det : FullDetector D E) (Y : Set ℕ) (hp : ¬ InIdeal E Y)
    (terminal : E → Label α)
    (priv : ∀ a : E, ∃ t < (terminal a).stop, chosen D (terminal a).bit t = a.val)
    (follows : ∀ a : E, ∀ t < (terminal a).stop,
      AlmostSubset a.val (chosen D (terminal a).bit t))
    (nofork_bound : ∀ (st : SearchState D E) (step : SplitStep st),
      #(stepCohort step terminal) < boundingNumber) :
    Sacks.ByNewReal (generatedIdeal E) := by
  apply completed_by_new_real ha det Y hp terminal priv follows
  intro s
  rw [completed_cohort_eq]
  exact nofork_bound _ _

/-- Below an arbitrary Boolean condition forcing a fresh binary real,
the same receiver produces one locally infinite orthogonal name. -/
theorem completed_destroys {D : CutSystem α} {E : Set (Set ℕ)}
    (ha : ADFamily E) (det : FullDetector D E) (Y : Set ℕ) (hp : ¬ InIdeal E Y)
    (terminal : E → Label α)
    (priv : ∀ a : E, ∃ t < (terminal a).stop, chosen D (terminal a).bit t = a.val)
    (follows : ∀ a : E, ∀ t < (terminal a).stop,
      AlmostSubset a.val (chosen D (terminal a).bit t))
    (nofork_bound : ∀ s, #((completedTree det Y hp terminal priv follows).cohort s) < boundingNumber)
    {B : Type} [CompleteBooleanAlgebra B] {v : ℕ → Bool → B} {q : B}
    (hv : PartitionName v) (fresh : Sacks.Fresh v q) :
    Sacks.Destroys (generatedIdeal E) q :=
  actual_fork_destroys ha (completedTree det Y hp terminal priv follows) nofork_bound hv fresh

end Formalizations.MeetingMADBoundary
