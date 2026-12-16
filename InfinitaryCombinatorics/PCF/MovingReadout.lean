import InfinitaryCombinatorics.PCF.FixedMarginalSample

/-!
# Arbitrary original-coordinate schedules on a prescribed club law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E S T : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {J Y : Type u} {r : Point δ → ℕ} {H : J → Point δ → ℕ}
  {D : Ideal Y} {e : Y → CutFiber P} {ν : J → Cardinal.{u}}

noncomputable section

def scheduledEntry (k : Point δ → Cardinal.{u}) (r : Point δ → ℕ) (j : Point δ) :=
  rowArray k (j,r j)

end

theorem CutRowData.scheduled (h : CutRowData k μ G C) (r : Point δ → ℕ) :
    ClubReading (scheduledEntry k r) :=
  ⟨fun j => rowArray_regular h.aleph (j,r j),
    fun j => (h.size j).trans (base_lt_horizontalRow k (r j) j)⟩

theorem TracePlateau.small_entry (q : TracePlateau k μ G E d)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (x : Point δ × ℕ) : rowArray k x < μ := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  obtain ⟨j,l⟩ := x
  cases l with
  | zero =>
    obtain ⟨t,hjt⟩ := exists_gt j
    obtain ⟨y,hy,hty⟩ := stationary_isCofinal q.stationary t
    exact h.singular.isSuccLimit.succ_lt
      ((omegaStep_le (h.strict (hjt.trans_le hty)) (q.singular y hy)).trans_lt (h.below y))
  | succ n => exact finStep_lt (h.below j) h.singular (n+1)

end InfinitaryCombinatorics.PCF
