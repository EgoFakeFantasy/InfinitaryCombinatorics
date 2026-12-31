import Formalizations.UniversalNull.TileProjection

/-! A stronger sufficient promise for the null cuts.
H j n will say that the j-th new clopen covers the n-th finite
approximation at level j of a listed open cover. The approximations
increase with n. We can keep one nonzero lower condition for all n,
without requiring a simultaneous upper witness. -/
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

def Often (i : CompleteLatticeHom M N) (H : ℕ → ℕ → N) : Prop :=
  ∀ v, v ≠ ⊥ → ∀ l : ℕ, ∃ j, l ≤ j ∧ ∃ z, z ≠ ⊥ ∧
    ∀ n, z ≤ project i (v ⊓ H j n)

theorem Often.test (h : Often i H) (x : M) (G : ℕ → ℕ → M)
    (g : ∀ j, x ≤ ⨆ n, G j n) (l : ℕ) :
    i x ≤ ⨆ j ≥ l, ⨆ n, i (G j n) ⊓ H j n := by
  let b := ⨆ j ≥ l, ⨆ n, i (G j n) ⊓ H j n
  change i x ≤ b
  rw [← disjoint_compl_right_iff,disjoint_iff]
  by_contra ne
  obtain ⟨j,lj,z,nz,t⟩ := h _ ne l
  have le : z ≤ x := (t 0).trans ((project_le i).mpr (inf_le_left.trans inf_le_left))
  apply nz
  have d : (⨆ n, G j n) ≤ zᶜ := by
    refine iSup_le fun n => ?_
    rw [le_compl_iff_disjoint_right,disjoint_iff]
    have k : i (G j n) ⊓ H j n ≤ b :=
      le_iSup₂_of_le j lj (le_iSup (fun m => i (G j m) ⊓ H j m) n)
    apply bot_unique
    apply (inf_le_inf_left _ (t n)).trans
    rw [le_bot_iff,project_inf_eq_bot]
    exact bot_unique ((le_inf
      (le_inf inf_le_left (inf_le_right.trans inf_le_right) |>.trans k)
      (inf_le_right.trans (inf_le_left.trans inf_le_right))).trans inf_compl_eq_bot.le)
  exact bot_unique ((le_inf le_rfl ((le.trans (g j)).trans d)).trans inf_compl_eq_bot.le)

theorem Often.hit (h : Often i H) (x : M) (G : ℕ → ℕ → M)
    (g : ∀ j, x ≤ ⨆ n, G j n) (b : ℕ → N)
    (k : ∀ j n, i (G j n) ⊓ H j n ≤ b j) :
    i x ≤ ⨅ l : ℕ, ⨆ j ≥ l, b j :=
  le_iInf fun l => (h.test x G g l).trans
    (iSup_mono fun j => iSup_mono fun _ => iSup_le (k j))

theorem project_cut (i : CompleteLatticeHom M N) (y : N) (x : M) :
    project i (y ⊓ i x) = project i y ⊓ x :=
  proj_cut i.toBoundedLatticeHom _ (Relative.proj_gc i) _ _

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
