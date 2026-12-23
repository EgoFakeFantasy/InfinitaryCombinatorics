import Formalizations.UniversalNull.LocalRefinement

/-! Density on a disjoint box after adjoining one coordinate.
The old tests are combined by a single finite meet. -/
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
variable {F : Stages B A} {H : Subgroup Move} {L : Set Input} {u : A}
    {Ω : Type} [MeasurableSpace Ω] [CountablyGenerated Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def inputEvent (A : Type*) [CompleteBooleanAlgebra A] (J : Set Ω) : Extension μ A :=
  (present μ A).symm (test μ A J)

theorem inputEvent_univ : inputEvent μ A univ = ⊤ := by
  apply (present μ A).injective
  rw [inputEvent,OrderIso.apply_symm_apply,test_eq _ _ MeasurableSet.univ,TopHomClass.map_top]
  rfl

theorem cut_rep (p : Extension μ A) (J : Set Ω) (mJ : MeasurableSet J)
    (h : p ≤ inputEvent μ A J) :
    ∃ E, ∃ m : MeasurableSet E, (∀ x, fibre E x ⊆ J) ∧
      (present μ A).symm (event _ E m) = p := by
  obtain ⟨E,m,e⟩ := event_rep _ (present μ A p)
  refine ⟨E ∩ Prod.snd ⁻¹' J,m.inter (measurable_snd mJ),fun x y hy => hy.2,?_⟩
  apply (present μ A).injective
  rw [OrderIso.apply_symm_apply]
  change event _ E m ⊓ event _ _ (measurable_snd mJ) = present μ A p
  rw [e,← test_eq μ A mJ]
  exact inf_eq_left.mpr ((present μ A).le_symm_apply.mp h)

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

theorem Stages.DenseAt.step (d : F.DenseAt H u) (sep : Away H L) (reg : Region L)
    (comp : Compresses (law b a) F.act) :
    (F.append (inputMotion b a hb ha)).DenseAt (H ⊔ localGroup L)
      (extend (law b a) A u ⊓ inputEvent (law b a) A L) := by
  intro v nv le hv
  obtain ⟨K,m,sub,e⟩ := cut_rep _ v L reg.meas (le.trans inf_le_right)
  have bd : event (order (law b a) A) K m ≤ base (law b a) A u := by
    have p := le.trans inf_le_left
    rw [← e] at p
    exact p
  have ne : event (order (law b a) A) K m ≠ ⊥ := by
    intro z
    exact nv (by rw [← e,z,BotHomClass.map_bot])
  rw [← e] at hv ⊢
  exact local_refine b a hb ha d sep reg comp m sub bd ne hv

omit [IsDirectedOrder κ] in
theorem Stages.DenseAt.shrink {J : Subgroup Move} (d : F.DenseAt H u) (le : H ≤ J) :
    F.DenseAt J u :=
  fun p n l h => d p n l (fun g hg => h g (le hg))

omit [IsDirectedOrder κ] in
theorem Stages.dense_empty (F : Stages B A) (dense : ∀ v, v ≠ ⊥ → ∃ z, F.Old z ∧ z ≠ ⊥ ∧ z ≤ v) :
    F.DenseAt ⊥ ⊤ := fun v h _ _ => dense v h

theorem away_sup {G : Subgroup Move} (a : Away H L) (d : Away G L) : Away (H ⊔ G) L := by
  have h : H ≤ localGroup Lᶜ := fun g hg y hy => a g hg y (not_not.mp hy)
  have k : G ≤ localGroup Lᶜ := fun g hg y hy => d g hg y (not_not.mp hy)
  exact fun g hg y hy => (show Inside Lᶜ g from sup_le h k hg) y (not_not.mpr hy)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
