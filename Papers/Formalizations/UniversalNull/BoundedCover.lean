import Formalizations.UniversalNull.WindowBound

/-! A digit only counts when the chosen clopen is small for the
current probability name. A candidate equal to the input window
is always available at birth. -/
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


theorem BoundedHull.cover_dec (p : BoundedHull M) (i : CompleteLatticeHom M N)
    (d : Digits N) (j) : Antitone (p.cover i d j) := by
  intro n k nk
  refine iSup_le fun V => iSup_le fun m => iSup_le fun (hv : V ≤ windowAt m) => ?_
  let x := i (p.shell.val j k V) ⊓ (d.val j m ⊓ i (p.bound.allow j (windowAt m)))
  have t : (⨆ W, i (p.shell.val j n W)) = ⊤ := by
    rw [← _root_.map_iSup,p.shell.total,TopHomClass.map_top]
  change x ≤ _
  rw [← inf_top_eq x,← t,inf_iSup_eq]
  refine iSup_le fun W => ?_
  by_cases h : p.shell.val j n W ⊓ p.shell.val j k V = ⊥
  · have l : x ⊓ i (p.shell.val j n W) ≤ i (p.shell.val j n W ⊓ p.shell.val j k V) := by
      rw [InfHomClass.map_inf]
      exact le_inf inf_le_right (inf_le_left.trans inf_le_left)
    rw [h,BotHomClass.map_bot] at l
    exact l.trans bot_le
  exact le_trans (le_inf inf_le_right (inf_le_left.trans inf_le_right))
    (p.term i d j n m W ((p.shell.inc j n k nk W V h).trans hv))

theorem BoundedHull.birth (p : BoundedHull M) (d : Digits N)
    (h : Often i d.val) : Often i (p.cover i d) := by
  intro y ny l
  obtain ⟨j,lj,z,nz,hz⟩ := h y ny l
  refine ⟨j,lj,z,nz,fun n => ?_⟩
  rw [← inf_top_eq z,← p.shell.total j n,inf_iSup_eq]
  refine iSup_le fun W => ?_
  by_cases e : p.shell.val j n W = ⊥
  · rw [e,inf_bot_eq]; exact bot_le
  obtain ⟨m,r⟩ := windowAt_surj W
  apply (inf_le_inf (hz m) le_rfl).trans
  rw [← project_cut]
  exact (Relative.proj_gc i).monotone_l (le_inf (inf_le_left.trans inf_le_left)
    ((le_inf inf_le_right (le_inf (inf_le_left.trans inf_le_right)
      (inf_le_right.trans (OrderHomClass.mono i (show p.shell.val j n W ≤ p.bound.allow j (windowAt m) by
        rw [r]; exact p.fits _ _ _))))).trans
      (p.term i d j n m _ r.ge)))

theorem BoundedHull.use_term (p : BoundedHull M) (i : CompleteLatticeHom M N)
    (d : Digits N) (x : ℕ → M) (j n : ℕ) :
    i (p.shell.approx x j n) ⊓ p.cover i d j n ≤ (p.bound.up i).hit d (i ∘ x) j := by
  rw [NullHull.approx,_root_.map_iSup,iSup_inf_eq]
  refine iSup_le fun W => ?_
  rw [InfHomClass.map_inf,inWindow_up,cover,inf_iSup_eq]
  refine iSup_le fun V => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun m => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun (e : V ≤ windowAt m) => ?_
  by_cases eq : W = V
  · subst W
    exact le_iSup_of_le m (le_inf (inf_le_right.trans inf_le_right)
      ((inf_le_left.trans inf_le_right).trans (inWindow_mono _ e)))
  have b : i (p.shell.val j n W) ⊓ i (p.shell.val j n V) = ⊥ := by
    rw [← InfHomClass.map_inf,p.shell.sep _ _ _ _ eq,BotHomClass.map_bot]
  exact ((inf_le_inf inf_le_left inf_le_left).trans_eq b).trans bot_le

theorem BoundedHull.covered (p : BoundedHull M) (i : CompleteLatticeHom M N)
    (d : Digits N) (h : Often i (p.cover i d)) (x : ℕ → M) :
    i (p.shell.belongs x) ≤ (p.bound.up i).limsup d (i ∘ x) :=
  h.hit (p.shell.belongs x) (p.shell.approx x) (fun j => iInf_le _ j)
    ((p.bound.up i).hit d (i ∘ x)) (p.use_term i d x)


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
