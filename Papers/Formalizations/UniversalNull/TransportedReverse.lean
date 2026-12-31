import Formalizations.UniversalNull.InputMotion
import Formalizations.UniversalNull.ThinRegion
import Formalizations.UniversalNull.RekeyDensity

/-! A single old translate gives possible positivity for the
diagonally transported new event. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

variable {G Ω : Type*} [Group G] [MeasurableSpace Ω] {μ : Measure Ω}
    {M A : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra A]

variable [IsProbabilityMeasure μ] [MeasurableSpace.CountablyGenerated Ω]
    {W : Type*} [CompleteBooleanAlgebra W] (e : W ≃o Rand μ M)
    {p : Point M → A → ℝ≥0∞} {r : A → M} (I : NameIntegral p) (Q : Law μ A)

theorem reverse_step (s : Motion G Ω μ) (α : G → A ≃o A)
    (h : StrictName r p) (hit : ∀ a, a ≠ ⊥ → ∃ g, r (α g a) ≠ ⊥)
    (v : Rand μ A) (ne : v ≠ ⊥) :
    ∃ g, down e (projection I Q (s.action α g v)) ≠ ⊥ := by
  obtain ⟨E,m,rfl⟩ := event_rep _ v
  have off : event (order μ A) E m ⊓ test μ A univ ≠ ⊥ := by
    rw [test_eq _ _ MeasurableSet.univ]
    change event (order μ A) E m ⊓ ⊤ ≠ ⊥
    rwa [inf_top_eq]
  obtain ⟨a,na,ε,pos,lo⟩ := event_piece Q m MeasurableSet.univ off
  obtain ⟨g,ng⟩ := hit a na
  let i := CompleteLatticeHom.OrderIso.toCompleteLatticeHom (α g)
  have ac : μ.restrict univ ≪ μ.map (s.k g) := by
    rw [Measure.restrict_univ]
    exact s.inverse_ac g
  refine ⟨g,rekey_positive (s.meas g) (s.ns g) e I Q h
    (change_meas i m) univ ac ng pos ?_⟩
  exact (residual_pull i.toBoundedLatticeHom _ (Relative.proj_gc i)).eventually lo


omit [IsProbabilityMeasure μ] [MeasurableSpace.CountablyGenerated Ω] in
theorem Motion.natural (s : Motion G Ω μ) (α : G → A ≃o A) (β : G → M ≃o M)
    (j : CompleteLatticeHom M A) (equiv : ∀ g t, α g (j t) = j (β g t))
    (g : G) (v : Rand μ M) :
    s.action α g (lift μ j v) = lift μ j (s.action β g v) := by
  obtain ⟨E,m,rfl⟩ := event_rep _ v
  have sq (x : Point A × Ω) :
      changeBase j (s.transform α g x) = s.transform β g (changeBase j x) := by
    refine Prod.ext ?_ rfl
    apply BoundedLatticeHom.ext
    intro a
    change x.1 (α g (j a)) = x.1 (j (β g a))
    rw [equiv]
  rw [lift_eq,s.action_eq,s.action_eq,lift_eq]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun _ => by simp only [mem_preimage,sq]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
