import Formalizations.UniversalNull.RandomFunctor
import Formalizations.UniversalNull.TransportedReverse
import Formalizations.UniversalNull.RelativeStrict

/-! The common fixed random operation and the finite rectangle test.
No assumption of density of the mixed rectangles in the whole target. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open MeasurableSpace ProbabilityTheory Synchronous DiagonalDensity
variable {Ω : Type} [MeasurableSpace Ω] [CountablyGenerated Ω]
    {M A : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra A]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

variable {G : Type*} [Group G] (α : G → A ≃o A) (i : CompleteLatticeHom M A)

theorem lift_fixed (fixed : ∀ a, a ∈ range i ↔ ∀ g, α g a = a) (v : Rand μ A) :
    v ∈ range (lift μ i) ↔ ∀ g, (fixedMotion G μ).action α g v = v := by
  constructor
  · rintro ⟨b,rfl⟩ g
    obtain ⟨E,m,rfl⟩ := event_rep _ b
    have e (x : Point A × Ω) :
        changeBase i ((fixedMotion G μ).transform α g x) = changeBase i x := by
      refine Prod.ext ?_ rfl
      apply BoundedLatticeHom.ext
      intro a
      change x.1 (α g (i a)) = x.1 (i a)
      rw [(fixed _).mp (mem_range_self _) g]
    rw [lift_eq,Motion.action_eq]
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun w => by simp only [mem_preimage,e]
  intro h
  have ran (d : Part Ω) : cuts μ v d ∈ range i := by
    apply (fixed _).mpr
    intro g
    let j := CompleteLatticeHom.OrderIso.toCompleteLatticeHom (α g)
    have eq : lift μ j v = v := by
      obtain ⟨E,m,rfl⟩ := event_rep _ v
      exact h g
    exact (lift_cuts μ j v d).symm.trans (congrArg (fun z => cuts μ z d) eq)
  choose u hu using ran
  exact ⟨decoded μ u, (lift_decode μ i _).trans
    ((congrArg (decoded μ) (funext hu)).trans (decode_cuts μ _))⟩

theorem rebase_fixed (fixed : ∀ a, a ∈ range i ↔ ∀ g, α g a = a) (v : Extension μ A) :
    v ∈ range (rebase μ i) ↔ ∀ g, (fixedMotion G μ).action α g (present μ A v) =
      present μ A v :=
  lift_fixed μ α i fixed (present μ A v)

theorem rebase_id (b : Extension μ A) :
    rebase μ (CompleteLatticeHom.id A) b = b := by
  apply (present μ A).injective
  rw [rebase_eq]
  obtain ⟨E,m,e⟩ := event_rep _ (present μ A b)
  rw [← e]
  rfl

variable {W : Type u} [CompleteBooleanAlgebra W]

theorem rebase_comp (k : CompleteLatticeHom A W) (v : Extension μ M) :
    rebase μ k (rebase μ i v) = rebase μ (k.comp i) v := by
  apply (present μ W).injective
  rw [rebase_eq,rebase_eq,rebase_eq]
  obtain ⟨E,m,e⟩ := event_rep _ (present μ M v)
  rw [← e]
  rfl

open Relative in
theorem finite_rectangles {f : CompleteLatticeHom M A} {g : CompleteLatticeHom M W}
    (c : Columns f g) (z : Extension μ A) (v : W) :
    rebase μ c.left z ⊓ extend μ (ProductBA f g) (c.right v) = ⊥ ↔
      project ((extend μ A).comp f) z ⊓ project g v = ⊥ := by
  rw [project_comp,inf_comm,← project_inf_eq_bot,project_rebase,
    ← project_inf_eq_bot,left_correct f g c.left c.right c.projL c.projR,
    foot,inf_comm,← project_inf_eq_bot]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
