import Formalizations.UniversalNull.AdjointColumn

/-! A state-preserving square of actual complete embeddings. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

variable {M A : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra A]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {W V : Type u} [CompleteBooleanAlgebra W] [CompleteBooleanAlgebra V]
    (e : W ≃o Rand μ M) (d : V ≃o Rand μ A)
    (P : Law μ M) (Q : Law μ A)
    {i : CompleteLatticeHom M A} {p : Point M → A → ℝ≥0∞}
    [MeasurableSpace.CountablyGenerated Ω]

theorem preserve (h : StrictName (project i) p) :
    ∃ (j : CompleteLatticeHom W V) (z : Point W → V → ℝ≥0∞),
      Function.Injective j ∧
      (∀ b, d (j b) = lift μ i (e b)) ∧
      (∀ t, j (prefixColumn e P t) = prefixColumn d Q (i t)) ∧
      (∀ a, project j (prefixColumn d Q a) = prefixColumn e P (project i a)) ∧
      StrictName (project j) z ∧
      (∀ b, Continuous (fun x => z x b)) ∧
      ∀ a, ∀ᶠ x in residual (Point W),
        z x (prefixColumn d Q a) = p (stonePull (prefixColumn e P).toBoundedLatticeHom x) a := by
  obtain ⟨r,q,adj,correct,hq,cq,old⟩ := square_state e P Q h
  let f := (down d).comp ((lift μ i).comp (e : BoundedLatticeHom W (Rand μ M)))
  have gc : GaloisConnection (fun b => r (d b)) f := fun b t =>
    (adj (d b) t).trans d.le_symm_apply.symm
  let j := column _ _ gc
  let z := fun x b => q x (d b)
  have jp (b) : project j b = r (d b) := column_proj _ _ _ _
  have dj (b) : d (j b) = lift μ i (e b) := d.apply_symm_apply _
  have pre (t) : e (prefixColumn e P t) = base μ M t := e.apply_symm_apply _
  have up (a) : d (prefixColumn d Q a) = base μ A a := d.apply_symm_apply _
  refine ⟨j,z,fun b c he => e.injective (lift_injective P Q h
    ((dj b).symm.trans ((congrArg d he).trans (dj c)))),dj,?_,?_,
    ⟨fun x => (hq.charge x).pull (d : BoundedLatticeHom V (Rand μ A)),fun b => hq.read (d b),?_⟩,
    fun b => cq (d b),?_⟩
  · intro t
    apply d.injective
    rw [dj,pre,up,lift_base]
  · intro a
    rw [jp,up,correct]
    rfl
  · intro b
    rw [jp]
    exact hq.support (d b)
  intro a
  dsimp only [z]
  rw [up]
  exact old a

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
