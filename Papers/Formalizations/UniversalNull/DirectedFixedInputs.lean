import Formalizations.UniversalNull.UnionReading
import Formalizations.UniversalNull.FixedFunctor

/-! The two fixed readings at a directed limit. Both domains are
constructed from the final algebras. The old isomorphisms determine
their common extension before any test box is selected. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open MeasurableSpace
universe v
variable {κ : Type v} [Preorder κ] [IsDirectedOrder κ]
    {B : κ → Type u} [∀ i, CompleteBooleanAlgebra (B i)]
    {A : Type u} [CompleteBooleanAlgebra A]
variable {ι ρ : Type} [Fintype ι] [Fintype ρ]
variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

variable {M : κ → Type u} [∀ i, CompleteBooleanAlgebra (M i)]
    {N : Type u} [CompleteBooleanAlgebra N]
    {e : ∀ j, CompleteLatticeHom (B j) A} {m : ∀ j, CompleteLatticeHom (M j) N}
    {β : ∀ j, Dynamics (B j)} {τ : ∀ j, Dynamics (M j)} {α : Dynamics A} {σ : Dynamics N}
    (h : DenseUnion e β α) (t : DenseUnion m τ σ)

abbrev Sample (α : Dynamics A) (ι : Type) [Fintype ι] :=
  FixedBA (α.append (tupleMotion b a hb ha ι))

abbrev sampleIn (α : Dynamics A) (ι : Type) [Fintype ι] :=
  fixedIn (α.append (tupleMotion b a hb ha ι))


theorem directed_reading (ca : ∀ j, Compresses (law b a) (β j))
    (cm : ∀ j, Compresses (law b a) (τ j))
    (R : ∀ j, Sample b a hb ha (β j) ι ≃o Sample b a hb ha (τ j) ρ)
    (agree : ∀ j k, j ≤ k → ∀ x y, h.inputsMap (tupleMotion b a hb ha ι) k y = h.inputsMap (tupleMotion b a hb ha ι) j x →
      t.inputsMap (tupleMotion b a hb ha ρ) k (R k y) = t.inputsMap (tupleMotion b a hb ha ρ) j (R j x)) :
    ∃! r : Sample b a hb ha α ι ≃o Sample b a hb ha σ ρ,
      ∀ j x, r (h.inputsMap (tupleMotion b a hb ha ι) j x) = t.inputsMap (tupleMotion b a hb ha ρ) j (R j x) := by
  apply union_reading (h.inputsMap (tupleMotion b a hb ha ι)) (t.inputsMap (tupleMotion b a hb ha ρ)) R (h.input_inj (tupleMotion b a hb ha ι)) (t.input_inj (tupleMotion b a hb ha ρ))
    _ (h.input_dense b a hb ha ι ca) (t.input_dense b a hb ha ρ cm)
  intro j k le x
  obtain ⟨y,hy⟩ := h.input_nested (tupleMotion b a hb ha ι) j k le (mem_range_self x)
  exact ⟨y,hy,agree _ _ le _ _ hy⟩

variable {C : Type u} [CompleteBooleanAlgebra C]

theorem directed_path (ca : ∀ j, Compresses (law b a) (β j))
    (f g : CompleteLatticeHom (Sample b a hb ha α ι) C)
    (eq : ∀ j x, f (h.inputsMap (tupleMotion b a hb ha ι) j x) = g (h.inputsMap (tupleMotion b a hb ha ι) j x)) : f = g :=
  union_ext _ (h.input_dense b a hb ha ι ca) f g eq

variable [Nonempty κ] {p : ∀ j, Point (M j) → B j → ℝ≥0∞} {q : Point N → A → ℝ≥0∞}
    {Λ : Type} [MeasurableSpace Λ] [CountablyGenerated Λ] {ν : Measure Λ} [IsProbabilityMeasure ν]

theorem directed_identity (ca : ∀ j, Compresses (law b a) (β j))
    (I : ∀ j, NameIntegral (p j)) (K : NameIntegral q) (coh : ∀ j, Coherent (e j) (m j) (p j) q)
    (v : ∀ j, CompleteLatticeHom (Sample b a hb ha (β j) ι) (Extension ν (M j)))
    (V : CompleteLatticeHom (Sample b a hb ha α ι) (Extension ν N))
    (vl : ∀ j z, V (h.inputsMap (tupleMotion b a hb ha ι) j z) = rebase ν (m j) (v j z))
    {H : Set (ι → Input)} (mH : MeasurableSet H) {T : Set Λ} (mT : MeasurableSet T)
    (old : ∀ j z, (I j).massOp.run (massAt (inputs b a ι) H (sampleIn b a hb ha (β j) ι z)) =
      massAt ν T (v j z)) (x : Sample b a hb ha α ι) :
    K.massOp.run (massAt (inputs b a ι) H (sampleIn b a hb ha α ι x)) = massAt ν T (V x) :=
  new_limit e m I K coh (h.inputsMap (tupleMotion b a hb ha ι)) (h.input_nested (tupleMotion b a hb ha ι))
    (h.input_dense b a hb ha ι ca) (fun j => sampleIn b a hb ha (β j) ι) v
    (sampleIn b a hb ha α ι) V (h.input_eq (tupleMotion b a hb ha ι)) vl mH mT old x

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
