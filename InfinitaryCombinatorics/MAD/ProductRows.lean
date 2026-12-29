import InfinitaryCombinatorics.MAD.SimultaneousProducts
import InfinitaryCombinatorics.MAD.UniformIntervals
import InfinitaryCombinatorics.MAD.WideRows

/-!
# Uniform row lengths for families of small products

For each weight function choose the lengths before the factors and the
rows. If no choice worked, one counterexample for each of 𝔟 interval
systems would fit in a single product. Its convergent subsequence both
selects the successful interval system and supplies the limit.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants

variable {P : ∀ X : Type, TopologicalSpace X → Prop} {κ : Cardinal.{0}}

/-- Entries beyond the prescribed length in each row are ignored. -/
def SmallProductsWideRows (P : ∀ X : Type, TopologicalSpace X → Prop)
    (κ : Cardinal.{0}) (h l : ℕ → ℕ) : Prop :=
  ∀ (ι : Type) (X : ι → Type) [t : ∀ i, TopologicalSpace (X i)],
    #ι < κ → (∀ i, P (X i) (t i)) → ∀ u : ℕ → ℕ → ∀ i, X i, WideRowLimit h l u

theorem SmallProductsSeqCompact.uniform_rows (prod : SmallProductsSeqCompact P κ)
    (gap : boundingNumber < κ.ord.cof) (h : ℕ → ℕ) (pos : ∀ n, 0 < h n) :
    ∃ l : ℕ → ℕ, (∀ n, (n+1)^2 * h n ≤ l n) ∧ SmallProductsWideRows P κ h l := by
  obtain ⟨q,good,wide⟩ := uniform_unbounded_intervals h pos
  let B := boundingNumber.ord.ToType
  let L (b : B) (n : ℕ) := q b (n+1) - q b n
  suffices ∃ b, SmallProductsWideRows P κ h (L b) by
    obtain ⟨b,hb⟩ := this
    exact ⟨L b,(good b).2.2,hb⟩
  unfold SmallProductsWideRows
  by_contra! counter
  choose ι X t size valid u fail using counter
  let : ∀ b, ∀ i, TopologicalSpace (X b i) := t
  choose v flat using fun b => flatten_rows (good b).2.1 (good b).1 (u b)
  have small : #B < κ.ord.cof := (mk_ord_toType _).trans_lt gap
  obtain ⟨Y,inf,conv⟩ := prod.simultaneous small ι X size valid v
  obtain ⟨b,hits⟩ := wide Y inf
  obtain ⟨x,hx⟩ := conv b
  exact fail b (wideRowLimit_of_intervals (good b).2.1 hits (flat b) hx)

theorem SmallProductsWideRows.seqCompact {l : ℕ → ℕ}
    (rows : SmallProductsWideRows P κ (fun _ => 1) l) :
    SmallProductsSeqCompact P κ :=
  fun ι X _ lt good => seqCompactSpace_of_wideRows (rows ι X lt good)

/-- Even the unit weight already characterizes ordinary sequential compactness. -/
theorem small_products_seqCompact_iff_wide (gap : boundingNumber < κ.ord.cof) :
    SmallProductsSeqCompact P κ ↔
      ∃ l : ℕ → ℕ, SmallProductsWideRows P κ (fun _ => 1) l := by
  constructor
  · intro prod
    obtain ⟨l,_,rows⟩ := prod.uniform_rows gap (fun _ => 1) (fun _ => Nat.zero_lt_one)
    exact ⟨l,rows⟩
  rintro ⟨l,rows⟩
  exact rows.seqCompact

end InfinitaryCombinatorics.MADTheory
