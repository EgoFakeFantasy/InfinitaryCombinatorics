import Formalizations.UniversalNull.FreeProbability

/-! Probabilities on finite row completions and over the ground
inclusion. Finite averaging needs no countably additive extension. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Birth
open scoped InfinitaryCombinatorics.Forcing
variable {Z : Type u} [TopologicalSpace Z] {I J K : Type}

theorem row_filter [Nonempty Z] (z : I → Z) :
    ∃ x : Point (RowBA Z I), ∀ q : Rows Z I, (∀ i, z i ∈ (q.val i).val) → x (cone q) := by
  let D := {q : Rows Z I // ∀ i, z i ∈ (q.val i).val}
  obtain ⟨x,h⟩ := extend_demands (fun p : D => cone p.val) (fun _ => (⊤ : Prop))
    ⟨⟨rowUnit Z I,fun _ => mem_univ _⟩,rfl⟩ (fun p e => (cone_pos p.val e).elim) (by
      intro p q
      let r : Rows Z I := ⟨fun i => ⟨_,(p.val.val i).property.inter (q.val.val i).property⟩,
        fun i => ⟨z i,p.property i,q.property i⟩⟩
      exact ⟨⟨r,fun i => ⟨p.property i,q.property i⟩⟩,
        le_inf (cone_mono fun _ => inter_subset_left) (cone_mono fun _ => inter_subset_right),
        le_top⟩)
  exact ⟨x,fun q t => h ⟨q,t⟩ trivial⟩

variable {T A : Type u} [CompleteBooleanAlgebra T] [CompleteBooleanAlgebra A]
    {p : T → ℝ≥0∞} (hp : Charge p) (pos : ∀ t, t ≠ ⊥ → 0 < p t)

include hp pos in
theorem box_charge [Fintype I] (f : (I → Point T) → Point A) :
    ∃ q : A → ℝ≥0∞, Charge q ∧ ∀ t : Rows (Point T) I, ∀ a,
      (∀ z, (∀ i, z i ∈ (t.val i).val) → f z a) → 0 < q a := by
  obtain ⟨J,one,lower⟩ := label_average hp pos I
  let v := booleanState (BoundedLatticeHom.id A)
  have h (z) : Charge (v (f z)) :=
    (boolean_state_strict (BoundedLatticeHom.id A)).charge _
  refine ⟨_,average_charge J one _ h,?_⟩
  intro t a all
  obtain ⟨d,hd,lb⟩ := lower t.val t.property 1 one_pos
  refine hd.trans_le (lb _ ?_)
  intro z hz
  change 1 ≤ MassOp.bit (traceSet a) (f z)
  rw [MassOp.bit,indicator_of_mem (show f z ∈ traceSet a from all z hz)]

include hp pos in
theorem row_probability [Nonempty (Point T)] (I : Type) [Fintype I] :
    ∃ q : RowBA (Point T) I → ℝ≥0∞, Charge q ∧ ∀ x, x ≠ ⊥ → 0 < q x := by
  choose v eq using fun z : I → Point T => row_filter z
  obtain ⟨q,h,low⟩ := box_charge hp pos v
  refine ⟨q,h,?_⟩
  intro x nx
  obtain ⟨_,⟨t,rfl⟩,le⟩ := cone_dense.2 _ nx
  exact low t x fun z hz => (trace_le _ _).mpr le (eq z t hz)

include hp pos in
theorem ground_quotient [Nonempty (Point T)] (I : Type) [Fintype I] :
    ∃ q, StrictName (project (groundCol (Point T) I)) q := by
  obtain ⟨p,h,k⟩ := row_probability hp pos I
  obtain ⟨q,a,_⟩ := (mounted_free (Point T) I).quotient h k
  exact ⟨q,a⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
