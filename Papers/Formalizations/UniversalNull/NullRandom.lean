import Formalizations.UniversalNull.RandomDescending

/-! For a full random extension first bound the mass of the arbitrary
upper condition below on a nonempty clopen. Every projected test then
has at least that mass above the same lower condition. -/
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
variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem random_lower (v : Extension μ N) (r : ℝ≥0∞) (y t : N) (x : Point M)
    (hx : x (project i (y ⊓ t)))
    (b : ∀ w : Point N, w y → r ≤ (fullProbability μ N).val w v) :
    r ≤ (fullProbability μ M).val x
      (project (rebase μ i) (v ⊓ extend μ N t)) := by
  have l : x ∈ traceSet (project i (y ⊓ t)) := hx
  rw [← trace_image i.toBoundedLatticeHom _ (Relative.proj_gc i)] at l
  obtain ⟨w,m,rfl⟩ := l
  have wt : w y ∧ w t := by simpa [traceSet] using m
  let P := distribution μ N
  let q := project (rebase μ i) (v ⊓ extend μ N t)
  have e : (fullProbability μ N).val w (rebase μ i q) =
      (fullProbability μ M).val (stonePull i.toBoundedLatticeHom w) q :=
    congrFun ((distribution μ M).natural P i (present μ M q)) w
  rw [← e]
  have kt : (fullProbability μ N).val w (extend μ N t) = 1 := by
    have k := congrFun (P.strict.pin P.cont (base μ N) P.adj t) w
    rw [indicator_of_mem (show w ∈ traceSet t from wt.2)] at k
    exact k
  have a := (fullProbability μ N).property.charge w
  exact ((b w wt.1).trans_eq (a.full_cut kt v).symm).trans
    (a.mono (le_map_project (rebase μ i) _))

theorem Often.random (h : Often i H) (dec : ∀ j, Antitone (H j)) :
    Often (rebase μ i) (fun j n => extend μ N (H j n)) := by
  intro v nv l
  let P := fullProbability μ N
  have cont : Continuous (fun x => P.val x v) := (distribution μ N).cont _
  have ne : project (extend μ N) v ≠ ⊥ := by
    rw [ne_eq,← le_bot_iff,project_le,BotHomClass.map_bot,le_bot_iff]
    exact nv
  obtain ⟨y,ny,_,r,hr,_,b⟩ := positive_piece cont (P.property.support v) _ ne le_rfl
  obtain ⟨j,lj,z,nz,k⟩ := h y ny l
  let g (n) := project (rebase μ i) (v ⊓ extend μ N (H j n))
  have a : Antitone g := fun n m e => (Relative.proj_gc _).monotone_l
    (inf_le_inf le_rfl (OrderHomClass.mono _ (dec j e)))
  refine ⟨j,lj,⨅ n, g n,random_inf_pos μ g a z nz r hr ?_,fun n => iInf_le g n⟩
  intro n x hx
  exact random_lower μ v r y _ x ((trace_le _ _).mpr (k n) hx) b

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
