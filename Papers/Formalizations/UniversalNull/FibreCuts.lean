import Formalizations.UniversalNull.OldReturnTests

/-! Cuts on the base for an invariant section. The cut is taken only
after fixing the event, with the exceptional set allowed to depend on
the individual group element. -/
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

variable (μ : Measure Input) [IsProbabilityMeasure μ]
    {H : Subgroup Move} {b : A} {α : Dynamics A} {F : Stages B A}

def FixedFibre (α : Dynamics A) (H : Subgroup Move) (E : Set (Point A × Input)) :=
  ∀ g ∈ H, ∀ᶠ x in residual (Point A), ∀ᵐ y ∂μ,
    (movedPoint α g x,y) ∈ E ↔ (x,y) ∈ E

theorem fixed_cut {E : Set (Point A × Input)} (m : MeasurableSet E)
    (h : FixedFibre μ α H E) (δ : ℝ) :
    ∃ a : A, Invariant α H a ∧
      ∀ᶠ x in residual (Point A), x a ↔ δ < μ.real (fibre E x) := by
  obtain ⟨a,e⟩ := trace_rep (W := A) _ (measurableSet_lt (measurable_const (a := δ))
    (measurable_measure_prodMk_left (ν := μ) m).ennreal_toReal)
  refine ⟨a,?_,e⟩
  intro g hg
  have eq : ∀ᶠ x in residual (Point A), x (α.map g a) ↔ x a := by
    filter_upwards [e,(moved_residual α g).eventually e,h g hg] with x hx hy t
    have z : μ (fibre E (movedPoint α g x)) = μ (fibre E x) :=
      measure_congr t
    change movedPoint α g x a ↔ x a
    change movedPoint α g x a ↔ δ < (μ (fibre E (movedPoint α g x))).toReal at hy
    rw [z] at hy
    exact hy.trans hx.symm
  exact le_antisymm ((trace_residual_le _ _).mp (eq.mono fun _ k => k.mp))
    ((trace_residual_le _ _).mp (eq.mono fun _ k => k.mpr))

theorem fibre_zero {U : Set Input} : μ.real U ≤ 0 ↔ ∀ᵐ y ∂μ, y ∉ U := by
  rw [show μ.real U ≤ 0 ↔ μ.real U = 0 from ⟨fun h => le_antisymm h measureReal_nonneg,fun h => h.le⟩,measureReal_eq_zero_iff]
  exact compl_mem_ae_iff.symm

theorem mass_piece {K : Set (Point A × Input)} (m : MeasurableSet K)
    (inv : FixedFibre μ α H K)
    (bd : event (order μ A) K m ≤ base μ A b) (ne : event (order μ A) K m ≠ ⊥) :
    ∃ (δ : ℝ) (a : A), 0 < δ ∧ a ≠ ⊥ ∧ a ≤ b ∧ Invariant α H a ∧
      ∀ᶠ x in residual (Point A), x a → δ < μ.real (fibre K x) := by
  have pos : event (order μ A) K m ⊓ test μ A univ ≠ ⊥ := by
    have e : test μ A univ = ⊤ := by rw [test_eq _ _ MeasurableSet.univ]; rfl
    rwa [e,inf_top_eq]
  obtain ⟨q,nq,t,pt,k⟩ := event_piece (distribution μ A) m MeasurableSet.univ pos
  have small : t ≠ ∞ := by
    have ex : ∃ x : Point A, x q ∧ t ≤ μ (fibre K x ∩ univ) := by
      by_contra no
      exact nq (bot_unique ((trace_residual_le _ _).mp
        (k.mono fun x hx h => (no ⟨x,h,hx h⟩).elim)))
    obtain ⟨x,_,l⟩ := ex
    exact ne_top_of_le_ne_top (measure_ne_top _ _) l
  have gt := half_pos (ENNReal.toReal_pos pt.ne' small)
  obtain ⟨a,h,e⟩ := fixed_cut μ m inv (t.toReal / 2)
  refine ⟨_,a,gt,?_,?_,h,e.mono fun _ u => u.mp⟩
  · intro z
    apply nq
    apply bot_unique
    rw [← z]
    apply (trace_residual_le _ _).mp
    filter_upwards [e,k] with x hx kx
    intro xq
    apply hx.mpr
    have l := kx xq
    rw [inter_univ] at l
    exact lt_of_lt_of_le (by linarith) (ENNReal.toReal_mono (measure_ne_top _ _) l)
  apply (trace_residual_le _ _).mp
  filter_upwards [e,eventually_curry_iff.mp ((event_le _ (ht :=
    measurable_fst (trace_open b).measurableSet)).mp bd)] with x hx kx
  intro xa
  by_contra nb
  exact (gt.trans (hx.mp xa)).not_ge ((fibre_zero μ).mpr (kx.mono fun _ l r => nb (l r)))

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
