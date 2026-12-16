import InfinitaryCombinatorics.PCF.LocalRowBounds

/-!
# One exact realization in each reflected row trace
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
noncomputable section

def cutRowHeight : ℕ → Cardinal.{u} → Cardinal.{u}
  | 0 => fun x => Order.succ (omegaStep x)
  | n+1 => fun x => finStep x (n+1)

end

theorem cutRowHeight_normal (n : ℕ) : NormalHeight (cutRowHeight.{u} n) := by
  cases n with
  | zero => exact NormalHeight.base.block.succ
  | succ n => exact NormalHeight.base.finite (n+1)

theorem cutRowHeight_eq (k : Point δ → Cardinal.{u}) (n : ℕ) (j : Point δ) :
    cutRowHeight n (k j) = horizontalRow k n j := by cases n <;> rfl

theorem CutRowData.realize (h : CutRowData k μ G C) (hi : ℵ₀ < Order.cof (Iio i))
    (hs : S ⊆ C) (href : ReflectsAt S i) (n : ℕ) :
    ∃ U, CutLaw S i U ∧ HasTrueCofinality (frame (horizontalRow k n) U)
      (length (horizontalRow k n i)) := by
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ S)
      (initial_acc (one_lt_aleph0.trans hi) (stationary_isCofinal href)))
  obtain ⟨U,hU,ν,hv,ht⟩ := (cutRowHeight_normal n).at_reflection h.uncountable h.size
    h.strict h.continuous hi href (b := horizontalRow k n)
    (fun j => ⟨rowArray_regular h.aleph (j,n),PeakReadings.point_size h.aleph h.size (j,n)⟩)
    (fun j hj => ⟨base_lt_horizontalRow k n j,h.below_cut hi hl n hj,(cutRowHeight_eq k n j).ge⟩)
  rw [cutRowHeight_eq] at hv
  exact ⟨U,hU,le_antisymm hv (h.lower hi (hU.enlarge hs) n ht) ▸ ht⟩

end InfinitaryCombinatorics.PCF
