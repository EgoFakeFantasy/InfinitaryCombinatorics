import Formalizations.CHBracket.HalfProjection
import Formalizations.CHBracket.SegmentReading

/-!
# Address reading between a perfect real and the collapse

The chart of the prefix including the current real sees all inputs
through that real. Forgetting the last payments commutes with cuts
and with restriction to a finite cell.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}
  {H : Type} [Preorder H] {Y : Type}
open Plan

namespace Half
variable {i : Λ} {p q : Plan D t} {a b : Half D i t}

theorem erase_cut (i : Λ) (p : Plan D s) (t : WithTop Λ) :
    (erase i p).val.cut t = (erase i (p.cut t)).val := by
  refine Plan.ext rfl rfl ?_ ?_
  · ext a
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  funext j ν x
  by_cases h : j = i <;> simp [erase,cut,h]

theorem erase_cell (i : Λ) (p : Full D) (U : Finset Λ) (n) (x) :
    (erase i (cell p U n x)).val = cell (erase i p).val U n x := by
  refine Plan.ext rfl rfl rfl ?_
  funext j ν z
  by_cases h : j = i <;> simp [erase,cell,face,part,Plan.refine,h]

def segment (D : Λ → Type) [∀ j, Inhabited (D j)] (lt : (i : WithTop Λ) < t) :
    Segment D t (Half D i t) where
  lift p := p.val.cut ⊤
  take p := erase i (p.cut t)
  proj := (erase_proj lt).comp (projection le_top)
  mono _ _ h := cut_mono h _
  section_id p := by rw [resume_cut,erase_val]
  earlier _ x j l := (cut_f _ (WithTop.coe_lt_top j) x).trans (cut_f _ l x)
  faces := by
    intro p U n x y e
    have m := cut_cell (erase i p).val ((erase i (p.cut t)).val.cut ⊤)
      ((erase_cut i p t).trans (resume_cut _).symm) U n e
    apply Subtype.ext
    rw [← erase_cut,erase_cell,m]
    apply Eq.symm
    rw [← erase_cut,erase_cell]
    exact cut_cell _ _ (by rw [erase_cut,resume_cut,erase_val]) _ _ (fun _ _ => rfl)

theorem back_eq (lt : (i : WithTop Λ) < t) (l : b ≤ a) (x) :
    (segment D lt).back l x = pull (show b.val ≤ a.val from l) x := by
  apply a.val.chart.inj
  rw [apply_pull]
  funext j
  have e := congrFun (apply_pull ((segment D lt).mono l) x) j
  change (a.val.cut ⊤).f _ j = (b.val.cut ⊤).f x j at e
  rwa [cut_f _ (WithTop.coe_lt_top j),cut_f _ (WithTop.coe_lt_top j)] at e

theorem prefix_eq (i : Λ) (p : Plan D t) : (erase i p).val.cut i = p.cut i := by
  refine cut_eq (fun _ _ => Iff.rfl) (fun _ _ _ => rfl)
    (fun j l ν => ⟨And.left,fun a => ⟨a,(WithTop.coe_lt_coe.mp l).ne⟩⟩) ?_
  intro j l ν x
  exact congrFun (ite_eq_right (WithTop.coe_lt_coe.mp l).ne) x

end Half

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
