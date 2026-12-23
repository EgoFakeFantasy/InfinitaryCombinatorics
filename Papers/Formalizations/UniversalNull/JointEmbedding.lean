import Formalizations.UniversalNull.JointCells

/-! The inclusion of each small top into its zone preserves arbitrary
joins. On an overlap it agrees with the specified transition. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I : Type u} {s : CutLaw} {Q Q' Q'' R W : Type u}
    [CompleteBooleanAlgebra Q] [CompleteBooleanAlgebra Q'] [CompleteBooleanAlgebra Q'']
    [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]

variable {G : Routes I} {D : Diagram s G Q} {D' : Diagram s G Q'} {D'' : Diagram s G Q''}

variable {Ω : Type u} [LinearOrder Ω]
variable {J : Type u} {F : Routes J}

variable {S T U : MarkSupport Ω}

variable {p q r : Prep s Ω}

variable {B C : Completion (Joint s Ω)}

theorem Prep.cell_step_inf (h : q ≤ p) (b : q.Q) (a : p.Q) :
    q.cell b ⊓ p.cell a = q.cell (b ⊓ (Prep.up h).map a) := by
  refine le_antisymm ?_ (le_inf (q.cell_mono inf_le_left) (Prep.cell_le h inf_le_right))
  by_cases n : b = ⊥
  · rw [n,Prep.cell_bot,bot_inf_eq]; exact bot_le
  by_cases m : a = ⊥
  · rw [m,Prep.cell_bot,inf_bot_eq]; exact bot_le
  rw [Prep.cell_pos n,Prep.cell_pos m]
  apply Joint.inf_le
  rintro z ⟨k,u⟩ ⟨l,v⟩
  change z.base ≤ q at k
  change z.val ≤ (Prep.up k).map b at u
  change z.val ≤ (Prep.up (k.trans h)).map a at v
  rw [← z.cell_val]
  apply Prep.cell_le k
  rw [InfHomClass.map_inf,Prep.up_apply]
  exact le_inf u v

theorem Prep.cell_inf (p : Prep s Ω) (a b : p.Q) :
    p.cell (a ⊓ b) = p.cell a ⊓ p.cell b := by
  rw [Prep.cell_step_inf (le_refl p),Prep.up_self]
  rfl

theorem Prep.cell_step (h : q ≤ p) (a : p.Q) :
    q.zone ⊓ p.cell a = q.cell ((Prep.up h).map a) := by
  rw [← q.cell_top,Prep.cell_step_inf h,top_inf_eq]

theorem Prep.cell_le_iff (a b : p.Q) : p.cell a ≤ p.cell b ↔ a ≤ b := by
  refine ⟨fun h => ?_,fun h => p.cell_mono h⟩
  rw [← disjoint_compl_right_iff,disjoint_iff,← Prep.cell_zero,Prep.cell_inf]
  exact bot_unique ((inf_le_inf_right _ h).trans_eq
    ((p.cell_inf b bᶜ).symm.trans (by rw [inf_compl_eq_bot,Prep.cell_bot])))

theorem Prep.cell_inj (p : Prep s Ω) : Function.Injective p.cell := fun x y h =>
  le_antisymm ((Prep.cell_le_iff x y).mp h.le) ((Prep.cell_le_iff y x).mp h.ge)

theorem Prep.cell_iSup {ι : Type*} (p : Prep s Ω) (f : ι → p.Q) :
    p.cell (⨆ i, f i) = ⨆ i, p.cell (f i) := by
  refine le_antisymm ?_ (iSup_le fun i => p.cell_mono (le_iSup f i))
  unfold cell at *
  refine iSup_le fun n => ?_
  apply cone_le_iSup_iff.mpr
  rintro z ⟨k,h⟩
  change z.base ≤ p at k
  change z.val ≤ (Prep.up k).map (⨆ i, f i) at h
  rw [_root_.map_iSup] at h
  obtain ⟨i,e⟩ := compatible_piece z.pos h
  let y : Joint s Ω := ⟨z.base,_,e⟩
  refine ⟨y,Joint.same inf_le_left,i,?_⟩
  rw [← y.cell_val]
  exact Prep.cell_le k inf_le_right


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
