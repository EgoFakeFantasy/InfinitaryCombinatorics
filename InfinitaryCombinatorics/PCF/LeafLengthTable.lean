import InfinitaryCombinatorics.PCF.SignedRowLadder

/-!
# The real inner lengths and signs over one countable leaf pool
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}

theorem leaf_length_table (h : CutRowData k μ G C)
    (ht : T ⊆ StrictLimitPoints X) (hn : T.Nonempty)
    (hc : ∀ i ∈ T, Order.cof (Iio i) = ℵ₀)
    (P : ℕ × ℕ → Point δ → Prop) :
    ∃ (x : Point δ → ℕ → Point δ) (L : ℕ → Point δ → Cardinal.{u})
      (s : ℕ × ℕ → Point δ → Prop),
      (∀ n j, (L n j).IsRegular ∧ δ < L n j) ∧
      ∀ j ∈ T, StationRowLadder k X j (fun _ _ => True)
        (fun n _ => n) (x j) (fun n => L n j) ∧
        ∀ t, (innerCutLaw x j).Eventually fun l => (P t l ↔ s t j) := by
  classical
  letI : Nonempty (Point δ) := ⟨hn.choose⟩
  choose! y b v hv hz using fun j (hj : j ∈ T) => signed_row_ladder h (ht hj) (hc j hj) P
  let L (n : ℕ) j := if j ∈ T then b j n else horizontalRow k n j
  refine ⟨y,L,fun t j => v j t,?_,fun j hj => ?_⟩
  · intro n j
    by_cases hj : j ∈ T
    · rw [show L n j = b j n from if_pos hj]
      exact (hv j hj).all_size h n
    rw [show L n j = horizontalRow k n j from if_neg hj]
    exact ⟨rowArray_regular h.aleph (j,n),(h.large j).trans (base_lt_horizontalRow _ _ _)⟩
  have he : (fun n => L n j) = b j := funext fun _ => if_pos hj
  rw [he]
  exact ⟨hv j hj,hz j hj⟩

end InfinitaryCombinatorics.PCF
