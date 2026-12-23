import Formalizations.UniversalNull.NullPromise
import Formalizations.UniversalNull.ChainMap

/-! The projection formulation at a direct limit of correct squares.
The lower witness from one old stage works for the entire sequence. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace

variable {M N : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]
open Relative
variable {i : CompleteLatticeHom M N} {H : ℕ → ℕ → N}

variable {κ : Type u} [Preorder κ] [IsDirectedOrder κ]
    {B C : κ → Type u} [∀ j, CompleteBooleanAlgebra (B j)] [∀ j, CompleteBooleanAlgebra (C j)]
    {E : BooleanChain B} {F : BooleanChain C} (d : ChainMap E F)

theorem often_limit (h : ∀ i, ℕ → ℕ → C i) (k : ℕ → ℕ → F.limit)
    (r : ∀ i j n, F.into i (h i j n) = k j n)
    (st : ∀ i, Often (d.atStage i) (h i)) : Often d.induced k := by
  intro v nv l
  obtain ⟨i,y,m,a⟩ := F.dense_ne v nv
  obtain ⟨j,lj,z,nz,t⟩ := st i y m l
  refine ⟨j,lj,E.into i z,?_,fun n => ?_⟩
  · rwa [ne_eq,← BotHomClass.map_bot (E.into i),(E.into_inj _).eq_iff]
  apply (OrderHomClass.mono (E.into i) (t n)).trans
  rw [← d.induced_project,InfHomClass.map_inf,r]
  exact (Relative.proj_gc _).monotone_l (inf_le_inf a le_rfl)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
