import InfinitaryCombinatorics.PCF.FrechetSynchronization
import InfinitaryCombinatorics.PCF.StrictGraphClub

/-!
# All lower labels on a countable initial segment

The first missing terminal label is taken on the chosen club.
The hypotheses bound only the spectra *below* the ambient singular
cardinal: a fixed row with larger true cofinality is not tacitly
dropped from the argument.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {δ μ τ ρ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {E : Set (Point δ)}

/-- The terminal row is indexed by zero here, as in rowArray. -/
noncomputable def horizontalRow (k : Point δ → Cardinal.{u}) (n : ℕ) (i : Point δ) :=
  rowArray k (i,n)

theorem base_lt_horizontalRow (k : Point δ → Cardinal.{u}) (n : ℕ) (i : Point δ) :
    k i < horizontalRow k n i := by
  cases n with
  | zero => exact (lt_omegaStep _).trans (Order.lt_succ _)
  | succ n => exact lt_finStep_succ _ n

/-- Cap only cofinalities at or above the ambient cutoff.
The fallback value ρ can be chosen arbitrarily below μ. -/
noncomputable def horizontalFloor (μ ρ b : Cardinal.{u}) : Cardinal.{u} :=
  if b < μ then b else ρ

theorem horizontal_countable (hd : δ = Order.succ ℵ₀)
    (hg : StrictMono k) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (ht : τ < μ) (hl : ∀ ν < τ, OnSupport (horizontalRow k 0) E ν →
      ν ∈ range (horizontalRow k 0))
    (hf : ∀ n : ℕ, ∀ ν < μ, OnSupport (horizontalRow k (n+1)) E ν →
      ν ∈ range (horizontalRow k (n+1)))
    (hρ : ρ < μ) {b : ℕ → Cardinal.{u}} (hb : b 0 = τ) (n : ℕ) :
    {ν | ν < horizontalFloor μ ρ (b n) ∧ OnSupport (horizontalRow k n) E ν}.Countable := by
  have hlt : horizontalFloor μ ρ (b n) < μ := by
    unfold horizontalFloor
    split
    · assumption
    exact hρ
  obtain ⟨t,ht'⟩ := he _ hlt
  have htc : (Iio t).Countable := le_aleph0_iff_set_countable.mp
    (Order.le_of_lt_succ ((initial_small t).trans_eq hd))
  apply (htc.image (horizontalRow k n)).mono
  rintro ν ⟨hν,h⟩
  have hin : ν ∈ range (horizontalRow k n) := by
    cases n with
    | zero =>
      rw [hb,horizontalFloor,if_pos ht] at hν
      exact hl ν hν h
    | succ n => exact hf n ν (hν.trans hlt) h
  obtain ⟨i,rfl⟩ := hin
  exact ⟨i,hg.lt_iff_lt.mp ((base_lt_horizontalRow k n i).trans (hν.trans ht')),rfl⟩

end InfinitaryCombinatorics.PCF
