import InfinitaryCombinatorics.PCF.CoupledSchedule

/-!
# One family of genuine local labels for the entire requested list
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E S T : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {J Y : Type u} {r : Point δ → ℕ} {H : J → Point δ → ℕ}
  {D : Ideal Y} {e : Y → CutFiber P} {ν : J → Cardinal.{u}}

theorem CutRowData.sample_labels (h : CutRowData k μ G C)
    (w : ClubPressure E P) (hY : #Y ≤ δ) (hD : D.IsUltrafilterDual)
    (ht : ∀ j, HasTrueCofinality (frame (scheduledEntry k (H j))
      (D.fubini fun y => (e y).law)) (length (ν j))) :
    ∃ z : J → Y → Cardinal.{u},
      ∀ j, (∀ y, HasTrueCofinality (frame (scheduledEntry k (H j))
        (e y).law) (length (z j y))) ∧
        HasTrueCofinality (frame (z j) D) (length (ν j)) := by
  have hw (y : Y) := ((e y).cut w).ultra
  have hz (j : J) (y : Y) := (h.scheduled (H j)).realize (hw y)
  choose z _ hu using hz
  refine ⟨z,fun j => ⟨hu j,?_⟩⟩
  exact labels_of_fubini_value (h.scheduled (H j)).regular
    (fun i => hY.trans_lt ((h.large i).trans (base_lt_horizontalRow k (H j i) i)))
    hw (hu j) hD (ht j)

end InfinitaryCombinatorics.PCF
