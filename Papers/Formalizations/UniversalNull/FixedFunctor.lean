import Formalizations.UniversalNull.FixedPresentation
import Formalizations.UniversalNull.ProductFixedInputs
import Formalizations.UniversalNull.FixedLimitColumn

/-! Restriction to fixed algebras is functorial. For directed unions
the maps on fixed random extensions themselves form a dense union. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
variable {A B C : Type u} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    [CompleteBooleanAlgebra C]

variable (α : Dynamics A) (β : Dynamics B) (i : CompleteLatticeHom A B)
    (comm : ∀ g x, i (α.map g x) = β.map g (i x))

include comm in
theorem maps_fixed (x : FixedBA α) :
    (i.comp (fixedIn α)) x ∈ range (fixedIn β) := by
  apply (fixedIn_range β _).mpr
  intro g
  change β.map g (i (fixedIn α x)) = i (fixedIn α x)
  rw [← comm,fixedIn_fixed]

def fixedMap := factorColumn (i.comp (fixedIn α)) (fixedIn β) (fixedIn_inj β)
  (maps_fixed α β i comm)

theorem fixedMap_eq (x : FixedBA α) :
    fixedIn β (fixedMap α β i comm x) = i (fixedIn α x) :=
  factor_comm _ _ _ (maps_fixed α β i comm) x

theorem fixedMap_inj (hi : Function.Injective i) :
    Function.Injective (fixedMap α β i comm) :=
  factor_inj _ _ _ (maps_fixed α β i comm) (hi.comp (fixedIn_inj α))

theorem fixedMap_unique (v : CompleteLatticeHom (FixedBA α) (FixedBA β))
    (h : ∀ x, fixedIn β (v x) = i (fixedIn α x)) : v = fixedMap α β i comm := by
  apply CompleteLatticeHom.ext
  intro x
  exact fixedIn_inj β ((h x).trans (fixedMap_eq _ _ _ _ _).symm)

set_option maxHeartbeats 800000 in
theorem fixedMap_comp (η : Dynamics C) (j : CompleteLatticeHom B C)
    (eq : ∀ g x, j (β.map g x) = η.map g (j x)) :
    (fixedMap β η j eq).comp (fixedMap α β i comm) =
      fixedMap α η (j.comp i) (fun g x => (congrArg j (comm g x)).trans (eq g _)) := by
  apply CompleteLatticeHom.ext
  intro x
  apply fixedIn_inj η
  exact (fixedMap_eq β η j eq (fixedMap α β i comm x)).trans
    ((congrArg j (fixedMap_eq α β i comm x)).trans
      (fixedMap_eq α η (j.comp i) (fun g y => (congrArg j (comm g y)).trans (eq g _)) x).symm)

variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (s : Motion Move Ω μ)

def fixedRebase := fixedMap (α.append s) (β.append s) (rebase μ i)
  (fun g x => (append_natural α s β i (fun h a => (comm h a).symm) g x).symm)

theorem fixedRebase_eq (x : FixedBA (α.append s)) :
    fixedIn (β.append s) (fixedRebase α β i comm s x) =
      rebase μ i (fixedIn (α.append s) x) := fixedMap_eq _ _ _ _ _

theorem fixedRebase_inj (hi : Function.Injective i) :
    Function.Injective (fixedRebase α β i comm s) :=
  fixedMap_inj _ _ _ _ (rebase_inj μ i hi)

def fixedBase := fixedMap α (α.append s) (extend μ A) (fun _ _ => rfl)

theorem fixedBase_eq (x : FixedBA α) :
    fixedIn (α.append s) (fixedBase α s x) = extend μ A (fixedIn α x) :=
  fixedMap_eq _ _ _ _ _

theorem fixedBase_inj : Function.Injective (fixedBase α s) :=
  fixedMap_inj _ _ _ _ (extend_inj μ)

universe v
variable {κ : Type v} [Preorder κ] [IsDirectedOrder κ]
    {T : κ → Type u} [∀ j, CompleteBooleanAlgebra (T j)]
    {e : ∀ j, CompleteLatticeHom (T j) A} {τ : ∀ j, Dynamics (T j)}
    {α} (h : DenseUnion e τ α)

def DenseUnion.inputsMap (j : κ) := fixedRebase (τ j) α (e j) (h.comm j) s

omit [IsDirectedOrder κ] in
theorem DenseUnion.input_eq (j : κ) (x : FixedBA ((τ j).append s)) :
    fixedIn (α.append s) (h.inputsMap s j x) =
      rebase μ (e j) (fixedIn ((τ j).append s) x) := fixedRebase_eq _ _ _ _ _ _

omit [IsDirectedOrder κ] in
theorem DenseUnion.input_inj (j : κ) : Function.Injective (h.inputsMap s j) :=
  fixedRebase_inj _ _ _ _ _ (h.inj j)

omit [IsDirectedOrder κ] in
theorem DenseUnion.input_nested (j k : κ) (le : j ≤ k) :
    range (h.inputsMap s j) ⊆ range (h.inputsMap s k) := by
  obtain ⟨f,hf⟩ := h.nested j k le
  have eq (g x) : f ((τ j).map g x) = (τ k).map g (f x) := by
    apply h.inj k
    have eq (y) : e k (f y) = e j y := DFunLike.congr_fun hf y
    rw [eq,h.comm,h.comm,eq]
  rintro _ ⟨x,rfl⟩
  refine ⟨fixedRebase _ _ _ eq s x,fixedIn_inj (α.append s) ?_⟩
  rw [DenseUnion.input_eq,DenseUnion.input_eq,fixedRebase_eq,rebase_comp,hf]

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

variable (ι : Type) [Fintype ι]

theorem DenseUnion.input_dense (comp : ∀ j, Compresses (law b a) (τ j))
    (x : FixedBA (α.append (tupleMotion b a hb ha ι))) (ne : x ≠ ⊥) :
    ∃ j d, h.inputsMap (tupleMotion b a hb ha ι) j d ≠ ⊥ ∧
      h.inputsMap (tupleMotion b a hb ha ι) j d ≤ x :=
  fixed_limit_dense b a hb ha h _ (fun j => fixedIn ((τ j).append (tupleMotion b a hb ha ι)))
    (fixedIn _) (fixedIn_inj _) (fun _ => fixedIn_range _) (fixedIn_range _)
    (h.input_eq _) comp x ne

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
