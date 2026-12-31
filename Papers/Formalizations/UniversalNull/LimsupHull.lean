import Formalizations.UniversalNull.TailWindows
import Formalizations.UniversalNull.MeasureName
import Formalizations.UniversalNull.MixDigits

/-! Every accepted digit limsup has a coded null hull for the
very same probability name. -/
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

variable (u : WindowBound M) (d : Digits M)

theorem WindowBound.limsup_hull (a : u.Diffuse) :
    ∃ p : BoundedHull M, p.bound = u ∧ ∀ y, u.limsup d y ≤ p.shell.belongs y := by
  let V (x : Point M) := tailWindows (u.selected d x)
  have m (j n W) : MeasurableSet {x | V x j n = W} :=
    tailWindows_meas (u.select_meas d) j n W
  have k : ∀ᶠ w in residual (Point M), ValidHull 0 (V w) :=
    Eventually.of_forall fun _ => ⟨fun _ _ => by simp,tailWindows_mono _⟩
  obtain ⟨H,r⟩ := hull_of_reading V m k
  have small (j n W) : H.val j n W ≤ u.allow j W := by
    apply (trace_residual_le _ _).mp
    filter_upwards [a,r,H.decides] with w h eq e t
    obtain ⟨μ,_,_,l⟩ := h
    apply (l _ _).mpr
    rw [← (e _ _ _).mp t,eq]
    exact (tailWindows_valid (u.select_small d l)).1 j n
  refine ⟨⟨H,u,small⟩,rfl,fun y => (trace_residual_le _ _).mp ?_⟩
  filter_upwards [u.limsup_mem d y,H.belongs_read y,r] with w h g e l
  apply g.mpr
  rw [e]
  exact h l

theorem RealFamily.null_of_no_escape {v : M} {A : RealFamily M} (l : u.Diffuse)
    (h : ∀ t ≤ v, A.Evades u t → t = ⊥) : A.NullAt u v := by
  obtain ⟨d,k⟩ := A.test_or_escape u v h
  obtain ⟨p,m,n⟩ := u.limsup_hull d l
  exact ⟨p,m,fun x => (k x).trans (n x)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
