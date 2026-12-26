import Formalizations.UniversalNull.RandomPreservation

/-! Completeness for a full finite tuple of forest inputs over any
complete Boolean algebra, using the existing section supremum theorem. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

open KeyFiltration DiagonalDensity

variable {ι : Type*} [Fintype ι]
    (μ : Measure (ι → Input)) [IsProbabilityMeasure μ] (pos : ∀ c, 0 < μ.real (rectangle c))
    (M : Type u) [CompleteBooleanAlgebra M]

include pos in
theorem input_lub (s : Set (Rand μ M)) : ∃ p, IsLUB s p := by
  choose E me eq using fun i : s => event_rep _ i.val
  obtain ⟨U,mU,up,least⟩ := section_sup μ pos E me
  refine ⟨event _ U mU,?_,?_⟩
  · intro p hp
    rw [← (show event _ _ _ = p from eq ⟨p,hp⟩)]
    exact eventually_curry_iff.mpr (up ⟨p,hp⟩)
  intro p hp
  obtain ⟨W,mw,rfl⟩ := event_rep _ p
  apply eventually_curry_iff.mpr
  apply least W mw
  intro i
  exact eventually_curry_iff.mp (show event _ (E i) (me i) ≤ event _ W mw by
    rw [eq i]
    exact hp i.property)

def Algebra (μ : Measure (ι → Input)) (_pos : ∀ c, 0 < μ.real (rectangle c))
    (M : Type*) [CompleteBooleanAlgebra M] := ↥(Rand μ M)

instance randomBA : CompleteBooleanAlgebra (Algebra μ pos M) := by
  letI : SupSet (Rand μ M) := ⟨fun s => (input_lub μ pos M s).choose⟩
  exact { eventBA (order μ M), completeLatticeOfSup (Rand μ M) (fun s =>
    (input_lub μ pos M s).choose_spec) with }

def eventsIso : Algebra μ pos M ≃o Rand μ M := OrderIso.refl _

def canonical (ν : Measure (ι → Input)) [IsProbabilityMeasure ν] (T : Type u)
    [CompleteBooleanAlgebra T] : Law ν T := Classical.choice (law_exists ν T)

section SameUniverse
variable {τ : Type} [Fintype τ] (ν : Measure (τ → Input)) [IsProbabilityMeasure ν]
    (hr : ∀ c, 0 < ν.real (rectangle c))

def inputColumn (T : Type u) [CompleteBooleanAlgebra T] :
    CompleteLatticeHom T (Algebra ν hr T) :=
  prefixColumn (eventsIso ν hr T) (canonical ν T)

theorem input_embedding : Function.Injective (inputColumn ν hr M) :=
  prefix_injective _ _

theorem input_state : ∃ q, StrictName (project (inputColumn ν hr M)) q := by
  let P := canonical ν M
  let e := eventsIso ν hr M
  let k : BoundedLatticeHom (Algebra ν hr M) (Rand ν M) := .ofClass e
  refine ⟨fun x b => P.p x (e b),fun x => (P.strict.charge x).pull k,
    fun b => P.strict.read (e b),fun b => ?_⟩
  have eq : project (inputColumn ν hr M) b = P.proj (e b) := prefix_project _ _ b
  rw [eq]
  exact P.strict.support _

variable {M} {A : Type u} [CompleteBooleanAlgebra A]
    {i : CompleteLatticeHom M A} {p : Point M → A → ℝ≥0∞}

theorem random_square (h : StrictName (project i) p) :
    ∃ (j : CompleteLatticeHom (Algebra ν hr M) (Algebra ν hr A))
      (z : Point (Algebra ν hr M) → Algebra ν hr A → ℝ≥0∞),
      Function.Injective j ∧
      (∀ b, eventsIso ν hr A (j b) = lift ν i (eventsIso ν hr M b)) ∧
      (∀ t, j (inputColumn ν hr M t) = inputColumn ν hr A (i t)) ∧
      (∀ a, project j (inputColumn ν hr A a) = inputColumn ν hr M (project i a)) ∧
      StrictName (project j) z ∧
      (∀ b, Continuous (fun x => z x b)) ∧
      ∀ a, ∀ᶠ x in residual (Point (Algebra ν hr M)),
        z x (inputColumn ν hr A a) =
          p (stonePull (inputColumn ν hr M).toBoundedLatticeHom x) a :=
  preserve (eventsIso ν hr M) (eventsIso ν hr A) (canonical ν M) (canonical ν A) h

end SameUniverse

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
