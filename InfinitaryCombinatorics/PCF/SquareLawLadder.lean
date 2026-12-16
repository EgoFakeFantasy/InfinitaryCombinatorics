import InfinitaryCombinatorics.PCF.SquareReadings

/-!
# Preserve a countable family of true readings through the square boundary
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {A : Set (Point δ)}

theorem CutLaw.square_rows (hU : CutLaw X i U) (h : CutRowData k μ G C)
    (hi : Order.cof (Iio i) = ℵ₀) (hM : ∀ n, U.Eventually (M n))
    (ht : ∀ n, HasTrueCofinality (frame (fun l => horizontalRow k (v n l) l) U)
      (length (β n))) :
    ∃ e c, StationRowLadder k X i M v e c ∧ SquareReadings (k i) β c := by
  let B (n : ℕ) := {ν ∈ range (squareCode (k i)) | ν < β n}
  have hc (n : ℕ) : (B n).Countable :=
    (countable_range _).mono (fun _ hz => hz.1)
  obtain ⟨e,c,p,hle,hout⟩ := hU.station_cap h hi hM ht hc (fun _ _ h' => h'.2)
  refine ⟨e,c,p,fun n => ⟨hle n,?_⟩⟩
  rcases (hle n).eq_or_lt with he|he
  · exact Or.inl he
  obtain ⟨hr,hgt⟩ := p.regular_over h n
  exact Or.inr (lt_of_not_ge fun hl =>
    hout n ⟨(squareCode_of_regular (h.aleph i) hr hgt hl).imp (fun _ hx => hx.symm),he⟩)

theorem CutLaw.square_representations (hU : CutLaw X i U) (h : CutRowData k μ G C)
    (hi : Order.cof (Iio i) = ℵ₀) (hM : ∀ n, U.Eventually (M n))
    (ht : ∀ n, HasTrueCofinality (frame (fun l => horizontalRow k (v n l) l) U)
      (length (β n))) (hgap : ∀ j < i, omegaStep (k j) < k i) :
    ∃ e c, StationRowLadder k X i M v e c ∧ SquareReadings (k i) β c ∧
      ∀ n, Represented (k i) (k i).ord.cof (c n) ∧ c n ≤ pseudopower (k i) := by
  obtain ⟨e,c,p,hr⟩ := hU.square_rows h hi hM ht
  exact ⟨e,c,p,hr,p.represented h hi hgap⟩

end InfinitaryCombinatorics.PCF
