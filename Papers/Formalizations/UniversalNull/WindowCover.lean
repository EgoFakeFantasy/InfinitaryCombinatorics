import Formalizations.UniversalNull.WindowCode

/-! Initialization uses the uniform projection on fresh digits. The
certificate attached to each listed hull can subsequently be moved by
all the null-cut operations. -/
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

variable {μ : Measure Bits}

theorem NullHull.cover_dec (p : NullHull μ M) (i : CompleteLatticeHom M N)
    (d : Digits N) (j) : Antitone (p.cover i d j) := by
  intro n k nk
  refine iSup_le fun V => iSup_le fun m => iSup_le fun (hv : V ≤ chooseWindow μ j m) => ?_
  let x := i (p.val j k V) ⊓ d.val j m
  have t : (⨆ W, i (p.val j n W)) = ⊤ := by
    rw [← _root_.map_iSup,p.total,TopHomClass.map_top]
  change x ≤ _
  rw [← inf_top_eq x,← t,inf_iSup_eq]
  refine iSup_le fun W => ?_
  by_cases h : p.val j n W ⊓ p.val j k V = ⊥
  · have l : x ⊓ i (p.val j n W) ≤ i (p.val j n W ⊓ p.val j k V) := by
      rw [InfHomClass.map_inf]
      exact le_inf inf_le_right (inf_le_left.trans inf_le_left)
    rw [h,BotHomClass.map_bot] at l
    exact l.trans bot_le
  exact le_trans (le_inf inf_le_right (inf_le_left.trans inf_le_right))
    (p.cover_term i d j n m W ((p.inc j n k nk W V h).trans hv))

theorem NullHull.birth (p : NullHull μ M) (d : Digits N)
    (h : Often i d.val) : Often i (p.cover i d) := by
  intro y ny l
  obtain ⟨j,lj,z,nz,hz⟩ := h y ny l
  refine ⟨j,lj,z,nz,fun n => ?_⟩
  rw [← inf_top_eq z,← p.total j n,inf_iSup_eq]
  refine iSup_le fun W => ?_
  by_cases e : p.val j n W = ⊥
  · rw [e,inf_bot_eq]; exact bot_le
  obtain ⟨m,r⟩ := chooseWindow_onto j _ (p.small j n _ e)
  apply (inf_le_inf (hz m) le_rfl).trans
  rw [← project_cut]
  exact (Relative.proj_gc i).monotone_l (le_inf (inf_le_left.trans inf_le_left)
    ((le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans
      (p.cover_term i d j n m _ r.ge)))

def Digits.above (d : Digits N) (j n : ℕ) := ⨆ m > n, d.val j m

theorem Digits.above_dec (d : Digits N) (j) : Antitone (d.above j) :=
  fun _ _ l => iSup_le fun m => iSup_le fun h => le_iSup₂_of_le m (l.trans_lt h) le_rfl

theorem Digits.above_often (d : Digits N) (h : Often i d.val) : Often i d.above := by
  intro y ny l
  obtain ⟨j,lj,z,nz,g⟩ := h y ny l
  exact ⟨j,lj,z,nz,fun n => (g (n+1)).trans ((Relative.proj_gc i).monotone_l
    (inf_le_inf le_rfl (le_iSup₂_of_le (n+1) (Nat.lt_succ_self n) le_rfl)))⟩

theorem Digits.unbounded (d : Digits N) (h : Often i d.above) (g : Digits M) (l : ℕ) :
    (⨆ j ≥ l, ⨆ n, i (g.val j n) ⊓ d.above j n) = ⊤ :=
  top_unique ((TopHomClass.map_top i).ge.trans (h.test ⊤ g.val (fun j => (g.total j).ge) l))

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
