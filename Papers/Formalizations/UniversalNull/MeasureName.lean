import Formalizations.UniversalNull.ExcludedTree
import Formalizations.UniversalNull.NameFamily

/-! Nullity is containment in a coded null hull. The sets being
covered need not be measurable. Quantification over the diffuse
comparison tables on the final algebra includes new measures. -/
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


variable {μ : Measure Bits} {b : WindowBound M} {x : Point M}

variable {J : Type*} [Countable J] {e : J → ℕ}

def RealFamily.NullAt (A : RealFamily M) (b : WindowBound M) (v : M) :=
  ∃ H : BoundedHull M, H.bound = b ∧ ∀ x, v ⊓ A.val x ≤ H.shell.belongs x

def RealFamily.UniversallyNull (A : RealFamily M) (v : M) :=
  ∀ b : WindowBound M, b.Diffuse → A.NullAt b v

theorem RealFamily.NullAt.mono {A : RealFamily M} {t v : M}
    (e : A.NullAt b t) (k : v ≤ t) : A.NullAt b v := by
  obtain ⟨H,u,l⟩ := e
  exact ⟨H,u,fun x => (inf_le_inf_right _ k).trans (l x)⟩

theorem RealFamily.UniversallyNull.mono {A : RealFamily M} {t v : M}
    (e : A.UniversallyNull t) (k : v ≤ t) : A.UniversallyNull v :=
  fun b d => (e b d).mono k

theorem WindowBound.Reads.up {U : Point M → Measure Bits}
    (w : ∀ᶠ x in residual (Point M), b.Reads x (U x)) (i : CompleteLatticeHom M N) :
    ∀ᶠ x in residual (Point N),
      (b.up i).Reads x (U (stonePull i.toBoundedLatticeHom x)) :=
  (residual_pull i.toBoundedLatticeHom (project i) (Relative.proj_gc i)).eventually w

theorem WindowBound.unique {v : WindowBound M}
    (k : ∀ j W, b.allow j W = v.allow j W) : b = v := by
  cases b; cases v; exact congrArg WindowBound.mk (funext fun j => funext (k j))

theorem CantorCode.excluded_positive (ν : CantorCode M) (b : Measure Bool)
    [IsProbabilityMeasure b] (L : J → BoundedHull M)
    (read : ∀ i, ∀ᶠ x in residual (Point M),
      (L i).bound.Reads x ((bits b).map (ν.val x)))
    (f : Function.Injective e) (r : M) :
    ν.positive (excludedTree (fun i => (L i).shell) e) b r := by
  let V := fun i => (L i).shell
  filter_upwards [excluded_complement V e,eventually_countable_forall.mpr read,
    eventually_countable_forall.mpr (fun i => (L i).valid)] with x g u l _
  let σ := (bits b).map (ν.val x)
  let R := removed (fun i => (V i).read x) e
  have h : σ R < 1 := removed_lt _ (fun i => l i _ (u i)) f
  apply lt_of_lt_of_le _ (measure_mono g)
  by_contra! bad
  have eq : σ Rᶜ = 0 := nonpos_iff_eq_zero.mp bad
  have full : σ Set.univ = 1 := by
    unfold σ
    rw [Measure.map_apply (ν.val x).continuous.measurable MeasurableSet.univ,
      preimage_univ,measure_univ]
  have z := measure_union_le (μ := σ) R Rᶜ
  rw [union_compl_self,full,eq,add_zero] at z
  exact h.not_ge z

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
