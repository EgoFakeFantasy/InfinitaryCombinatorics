import Formalizations.UniversalNull.RegionalBound
import Formalizations.UniversalNull.InputMotion
import Formalizations.UniversalNull.RandomFunctor

/-! A single-region form of compression. The limsup is a joint Borel
event, with a common level and move for all the target points. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open MeasurableSpace

structure Dynamics (A : Type*) [CompleteBooleanAlgebra A] where
  map : Move → A ≃o A
  one : ∀ y, map 1 y = y
  mul : ∀ g h y, map g (map h y) = map (g*h) y

variable {M A : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra A]
    {L : Set Input} {ι : Type} [Fintype ι]

theorem Inside.inv {g : Move} (h : Inside L g) : Inside L g⁻¹ :=
  fun y hy => inv_smul_eq_iff.mpr (h y hy).symm

theorem Inside.mono {g : Move} (h : Inside L g) {T : Set Input} (le : L ⊆ T) :
    Inside T g := fun y hy => h y (fun u => hy (le u))

theorem Inside.mem {g : Move} (h : Inside L g) (y : Input) : g • y ∈ L ↔ y ∈ L := by
  constructor
  · intro p
    by_contra no
    exact no (h _ no ▸ p)
  intro p
  by_contra no
  have e := h.inv _ no
  rw [inv_smul_smul] at e
  exact no (e ▸ p)

theorem sends_meas (L : Set Input) (c : ι → Cell) (d : ℕ) (g : Move) :
    MeasurableSet {y | Sends L c d y g} := by
  let f := fun y : ι → Input => fun i => slot d (y i)
  have me (y : ι → Input) : MeasurableSet {z | f z = f y} := by
    have e : {z | f z = f y} = rectangle (f y) := by
      ext z
      constructor
      · intro h i _
        change z i ∈ cyl (f y i)
        rw [← (show f z = f y from h)]
        exact rfl
      intro h
      funext i
      exact congrArg (fun v => Sigma.mk d v) (show code d (z i) = code d (y i) from h i trivial)
    rw [e]
    exact MeasurableSet.pi countable_univ fun i _ => cyl_measurable _
  have e : {y | Sends L c d y g} =
      ⋃ r : ι → Cell, ⋃ (_ : Inside L g ∧ Carries g c r), {z | f z = r} := by
    ext y
    simp [Sends,f]
  rw [e]
  refine MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ => ?_
  by_cases h : ∃ y, f y = r
  · obtain ⟨y,rfl⟩ := h
    exact me y
  simp [show {z | f z = r} = ∅ from Set.eq_empty_of_forall_notMem fun y e => h ⟨y,e⟩]

def returns (α : Dynamics A) (q : A) (L : Set Input) (c : ι → Cell) :
    Set (Point A × (ι → Input)) :=
  {p | ∃ᶠ d in atTop, ∃ g, Sends L c d p.2 g ∧ p.1 (α.map g q)}

theorem returns_meas (α : Dynamics A) (q : A) (L : Set Input) (c : ι → Cell) :
    MeasurableSet (returns α q L c) := by
  have e : returns α q L c = ⋂ N : ℕ, ⋃ d ≥ N, ⋃ g : Move,
      traceSet (α.map g q) ×ˢ {y | Sends L c d y g} := by
    ext p
    simp only [returns,mem_ofPred_eq,frequently_atTop,mem_iInter,mem_iUnion,mem_prod,traceSet]
    constructor <;> intro h N <;> obtain ⟨d,hd,g,s,m⟩ := h N <;> exact ⟨d,hd,g,m,s⟩
  rw [e]
  exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun d =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun g =>
      (trace_open _).measurableSet.prod (sends_meas _ _ _ _)

variable (μ : Measure Input) [IsProbabilityMeasure μ]

def returnEvent (α : Dynamics A) (q : A) (L : Set Input) (c : ι → Cell) :
    Rand (Measure.pi (fun _ : ι => μ)) A :=
  event _ _ (returns_meas α q L c)

def Compresses (α : Dynamics A) : Prop :=
  ∀ L, Region L → ∀ q : A, q ≠ ⊥ → ∀ ε : ℝ, 0 < ε →
    ∃ n : ℕ, ∃ c : Fin (n+1) → Cell, Apart c ∧ support c ⊆ L ∧
      μ.real (L \ support c) < ε ∧ returnEvent μ α q L c ≠ ⊥

omit [Fintype ι] in
theorem returns_mono (α : Dynamics A) {q r : A} (le : q ≤ r) {T : Set Input} (sub : L ⊆ T)
    (c : ι → Cell) : returns α q L c ⊆ returns α r T c := by
  intro p h
  apply Frequently.mono h
  rintro d ⟨g,⟨inside,car⟩,mem⟩
  exact ⟨g,⟨inside.mono sub,car⟩,OrderHomClass.mono p.1 ((α.map g).monotone le) mem⟩

omit [IsProbabilityMeasure μ] in
theorem return_mono (α : Dynamics A) {q r : A} (le : q ≤ r) {T : Set Input} (sub : L ⊆ T)
    (c : ι → Cell) : returnEvent μ α q L c ≤ returnEvent μ α r T c :=
  (event_le _).mpr (Eventually.of_forall fun _ => fun h => returns_mono α le sub c h)

omit [IsProbabilityMeasure μ] in
theorem return_lift (α : Dynamics M) (β : Dynamics A) (i : CompleteLatticeHom M A)
    (comm : ∀ g y, i (α.map g y) = β.map g (i y)) (q : M) (L : Set Input) (c : ι → Cell) :
    lift _ i (returnEvent μ α q L c) = returnEvent μ β (i q) L c := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  refine Eventually.of_forall fun p => ?_
  change (∃ᶠ d in atTop, ∃ g, Sends L c d p.2 g ∧ p.1 (i (α.map g q))) =
    (∃ᶠ d in atTop, ∃ g, Sends L c d p.2 g ∧ p.1 (β.map g (i q)))
  simp_rw [comm]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
