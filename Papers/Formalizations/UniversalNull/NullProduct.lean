import Formalizations.UniversalNull.NullPromise
import Formalizations.UniversalNull.ProductMap

/-! The projection promise is preserved by any correct square with
dense rectangles. It needs neither a quotient probability nor the
existence of a generic object in the ambient universe. -/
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

variable {M' N' : Type u} [CompleteBooleanAlgebra M'] [CompleteBooleanAlgebra N']
    {k : CompleteLatticeHom M' N'} {a : CompleteLatticeHom M M'} {b : CompleteLatticeHom N N'}

theorem Often.rectangles (h : Often i H)
    (correct : ∀ y, project k (b y) = a (project i y))
    (dense : ∀ v, v ≠ ⊥ → ∃ y w, b y ⊓ k w ≠ ⊥ ∧ b y ⊓ k w ≤ v) :
    Often k (fun j n => b (H j n)) := by
  intro v nv l
  obtain ⟨y,w,m,s⟩ := dense v nv
  have pos : y ⊓ i (project a w) ≠ ⊥ := by
    intro e
    apply m
    rw [inf_comm,← project_inf_eq_bot,correct,inf_comm,← project_inf_eq_bot,
      inf_comm,project_inf_eq_bot,inf_comm]
    exact e
  obtain ⟨j,lj,z,nz,hz⟩ := h _ pos l
  have zw : z ≤ project a w := (hz 0).trans
    ((project_le i).mpr (inf_le_left.trans inf_le_right))
  refine ⟨j,lj,a z ⊓ w,?_,fun n => ?_⟩
  · rwa [ne_eq,← project_inf_eq_bot,inf_eq_left.mpr zw]
  have t : z ≤ project i (y ⊓ H j n) :=
    (hz n).trans ((Relative.proj_gc i).monotone_l (inf_le_inf inf_le_left le_rfl))
  apply (inf_le_inf (OrderHomClass.mono a t) (le_refl w)).trans
  rw [← correct,← project_cut,InfHomClass.map_inf,inf_right_comm]
  exact (Relative.proj_gc k).monotone_l (inf_le_inf s le_rfl)

variable {R W : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]
    {f : CompleteLatticeHom R M} {g : CompleteLatticeHom R W} {t : CompleteLatticeHom R N}

theorem Often.product (h : Often i H) (c : Columns f g) (d : Columns t g)
    (hi : Function.Injective i) (e : ∀ v, i (f v) = t v) :
    Often (carry c d i hi e) (fun j n => d.left (H j n)) :=
  h.rectangles (carry_project c d i hi e) (carry_dense c d i hi e)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
