import Formalizations.UniversalNull.JointReading
import Formalizations.UniversalNull.ReadPoints
import Formalizations.UniversalNull.CaptureCriterion
import Formalizations.UniversalNull.RenameFamilies

/-! Old tags determine global Boolean values. A sequence of these
values suffices locally to read any real name, even when the tag
sequence itself varies from one condition to another. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I : Type u} {s : CutLaw} {Ω : Type u} [LinearOrder Ω]
variable {p q : Prep s Ω} {v : p.Q} {B : Completion (Joint s Ω)}

def tagValue (s : CutLaw) {Ω : Type u} [LinearOrder Ω] (i : Ω) :
    Completion (Joint s Ω) :=
  ⨆ q : Prep s Ω, ⨆ _ : i ∈ q.tags.dom, q.cell (q.tags.val i)

theorem Prep.read_tag {i : Ω} (m : i ∈ p.tags.dom) :
    p.Read (tagValue s i) (p.tags.val i) := by
  refine le_antisymm ?_ (le_inf (p.cell_zone _) (le_iSup_of_le p (le_iSup_of_le m le_rfl)))
  unfold tagValue
  rw [inf_iSup_eq]
  refine iSup_le fun q => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun n => ?_
  by_cases h : q.tags.val i = ⊥
  · rw [h,q.cell_bot,inf_bot_eq]
    exact bot_le
  rw [q.cell_pos h]
  apply Joint.inf_le
  rintro z ⟨l,_⟩ ⟨k,v⟩
  change z.base ≤ p at l
  change z.base ≤ q at k
  change z.val ≤ (Prep.up k).map (q.tags.val i) at v
  rw [← (Prep.tags_up k i n).2,(Prep.tags_up l i m).2] at v
  exact z.cell_val.ge.trans (Prep.cell_le l v)

def ReadsEveryReal (M : Type*) [CompleteBooleanAlgebra M] (A : Type*) :=
  ∃ f : A → ℕ → M, ∀ y, (⨆ i, sameBits y (f i)) = ⊤

theorem tag_values_exhaust [WellFoundedLT Ω] [Nonempty Ω] [NoMaxOrder Ω] (s : CutLaw) (room : Room Ω) :
    ReadsEveryReal (Completion (Joint s Ω)) (ℕ → Ω) := by
  refine ⟨fun t => tagValue s ∘ t,fun y => top_unique (Prep.test_dense room ?_)⟩
  intro p v n w
  obtain ⟨q,h,a,k⟩ := Prep.read_countable room y p
  choose t m e using fun j => q.full (a j)
  refine ⟨q,h,le_iSup_of_le t (le_sameBits.mpr fun j => ?_)⟩
  rw [inf_top_eq]
  exact (k j).trans ((congrArg q.cell (e j).symm).trans (Prep.read_tag (m j)).symm)

theorem ReadsEveryReal.rename {M : Type*} {N : Type*} [CompleteBooleanAlgebra M]
    [CompleteBooleanAlgebra N] (h : ReadsEveryReal M I) (e : M ≃o N) :
    ReadsEveryReal N I := by
  obtain ⟨f,g⟩ := h
  refine ⟨fun i => e ∘ f i,fun y => ?_⟩
  apply e.symm.injective
  rw [e.symm.map_iSup,OrderIso.map_top]
  simp only [iso_sameBits,Function.comp_def,OrderIso.symm_apply_apply]
  exact g _

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
