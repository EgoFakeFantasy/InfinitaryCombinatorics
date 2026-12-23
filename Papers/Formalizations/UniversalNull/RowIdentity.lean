import Formalizations.UniversalNull.RowTests
import Formalizations.UniversalNull.PinLaw

/-! Transfer from clopen row tests to arbitrary events in the completed
row forcing. The input map on the left can be merely Boolean. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Birth
open scoped InfinitaryCombinatorics.Forcing
variable {Z : Type u} [TopologicalSpace Z] {I J K : Type}

open MeasurableSpace MassOp
variable {Y M : Type u} [CompleteBooleanAlgebra Y] [CompleteBooleanAlgebra M]
    {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    [CountablyGenerated Ω] [CountablyGenerated Λ]
    {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem mass_zero (H : Set Ω) : massAt μ H (⊥ : Extension μ Y) = fun _ => 0 := by
  unfold massAt
  rw [integrate_trace,BotHomClass.map_bot,inf_bot_eq]
  exact funext fun y => ((distribution μ Y).strict.charge y).1

theorem mass_lift (l : CompleteLatticeHom Y M) {H : Set Ω} (mH : MeasurableSet H)
    (v : Extension μ Y) :
    massAt μ H (rebase μ l v) = (along l.toBoundedLatticeHom).run (massAt μ H v) :=
  integrate_rebase μ Y l mH v

theorem row_identity [Nonempty Z] {p : Point M → Y → ℝ≥0∞} (D : NameIntegral p)
    (i : BoundedLatticeHom (RowBA Z (I ⊕ J)) (Extension μ Y))
    (j : CompleteLatticeHom (RowBA Z (I ⊕ J)) (Extension ν M))
    (H : Set Ω) {T : Set Λ} (mT : MeasurableSet T)
    (old : ∀ (p : Rows Z I) (q : Rows Z J),
      D.massOp.run (massAt μ H (i (cone (sumRow p q)))) =
        massAt ν T (j (cone (sumRow p q)))) (x : RowBA Z (I ⊕ J)) :
    D.massOp.run (massAt μ H (i x)) = massAt ν T (j x) := by
  let B := {x : RowBA Z (I ⊕ J) | x = ⊥ ∨ ∃ q, x = cone q}
  refine dense_identity D i j H mT B (Or.inl rfl) (Or.inr ⟨_,row_top.symm⟩) ?_ ?_ ?_ x
  · rintro _ (rfl|⟨q,rfl⟩) _ (rfl|⟨w,rfl⟩)
    · exact Or.inl (inf_bot_eq _)
    · exact Or.inl (bot_inf_eq _)
    · exact Or.inl (inf_bot_eq _)
    exact row_inter q w
  · intro a na
    obtain ⟨_,⟨q,rfl⟩,l⟩ := cone_dense.2 _ na
    exact ⟨cone q,Or.inr ⟨q,rfl⟩,cone_pos _,l⟩
  rintro _ (rfl|⟨q,rfl⟩)
  · rw [BotHomClass.map_bot,BotHomClass.map_bot,mass_zero,mass_zero]
    exact funext fun x => D.unit x 0
  have e : sumRow (restrictRow (inLeft I J) q) (restrictRow (inRight I J) q) = q := by
    apply Subtype.ext
    funext a
    cases a <;> rfl
  have eq := old (restrictRow (inLeft I J) q) (restrictRow (inRight I J) q)
  rwa [e] at eq

theorem eval_mass (θ : BoundedLatticeHom Y M) (D : NameIntegral (booleanState θ))
    (H : Set Ω) (v : Extension μ Y) :
    D.massOp.run (massAt μ H v) = (along θ).run (massAt μ H v) :=
  boolean_state_eval θ D (integrate_cont _ _ _ _) ENNReal.one_ne_top (mass_bound H v)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
