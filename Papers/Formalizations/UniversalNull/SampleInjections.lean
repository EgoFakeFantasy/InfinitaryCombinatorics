import Formalizations.UniversalNull.MountedColumns

/-! Reindexing a sampled tuple is exactly reindexing the old rows.
The argument on cones is pointwise, including the unassigned rows. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Birth
open scoped InfinitaryCombinatorics.Forcing
variable {Z : Type u} [TopologicalSpace Z] {I J K : Type}

theorem reads_fill [Nonempty Z] (f : I ↪ J) (p : Rows Z I)
    (x : World Z) (y : J → Input) :
    reads x y (fillRow f p).val ↔ reads x (y ∘ f) p.val := by
  constructor
  · intro h i
    have a := h (f i)
    unfold fillRow at a
    rw [replaced] at a
    exact a
  intro h j
  unfold fillRow
  by_cases hj : j ∈ range f
  · obtain ⟨i,rfl⟩ := hj
    rw [replaced]
    exact h i
  rw [retained f p _ hj]
  exact ⟨⟨0,code 0 (y j)⟩,rfl,fun _ _ => mem_univ _⟩


variable [Nonempty Z] [CompactSpace Z] [Fintype I] [Fintype J]
variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

variable {e : ForestBA Z ≃o events (residual (World Z))}
    {α : Dynamics (ForestBA Z)}
    {i : CompleteLatticeHom (RowBA Z I) (Extension (inputs b a I) (ForestBA Z))}
    {j : CompleteLatticeHom (RowBA Z J) (Extension (inputs b a J) (ForestBA Z))}

theorem tuple_law (f : I ↪ J) :
    MeasurePreserving (fun y : J → Input => y ∘ f) (inputs b a J) (inputs b a I) := by
  refine ⟨Measurable.of_eval (fun t => measurable_pi_apply (f t)),?_⟩
  have eq := Measure.map_infinitePi_infinitePi_of_inj
    (Ω := fun _ => Input) (P := fun _ : J => law b a) f.injective
  rw [Measure.infinitePi_eq_pi,Measure.infinitePi_eq_pi] at eq
  exact eq

def pickInputs (f : I ↪ J) (A : Type u) [CompleteBooleanAlgebra A] :=
  changeInput (tuple_law b a f).measurable (tuple_law b a f).quasiMeasurePreserving A

theorem pick_base (f : I ↪ J) {A : Type u} [CompleteBooleanAlgebra A] (x : A) :
    pickInputs b a f A (extend _ _ x) = extend _ _ x := rfl

theorem pick_lift (f : I ↪ J) {A B : Type u} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    (k : CompleteLatticeHom A B) (v : Extension (inputs b a I) A) :
    pickInputs b a f B (rebase _ k v) = rebase _ k (pickInputs b a f A v) :=
  changeInput_rebase _ _ k v

variable (s : Sampling b a hb ha e α i) (t : Sampling b a hb ha e α j)

include s t in
theorem sample_pick_cone (f : I ↪ J) (p : Rows Z I) :
    pickInputs b a f (ForestBA Z) (i (cone p)) = j (rowsMap f (cone p)) := by
  apply (onSpace e (inputs b a J)).injective
  rw [rows_cone,t.cone_eq]
  have m := tuple_law b a f
  refine (onSpace_input e m.measurable m.quasiMeasurePreserving _ (measurable_reads p.val)
    (s.cone_eq p)).trans ?_
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun w => propext (reads_fill f p w.1 w.2).symm

include s t in
theorem sample_pick (f : I ↪ J) (x : RowBA Z I) :
    pickInputs b a f (ForestBA Z) (i x) = j (rowsMap f x) :=
  DFunLike.congr_fun (complete_ext cone cone_span ((pickInputs b a f _).comp i)
    (j.comp (rowsMap f)) (sample_pick_cone b a hb ha s t f)) x

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
