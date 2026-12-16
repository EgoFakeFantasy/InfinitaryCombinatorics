import InfinitaryCombinatorics.PCF.StationReadingCap

/-!
# Failure to retain the original reading requires uncountable actual width
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

universe u₀
variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {J : Type u₀}

/-- The alternative values must be witnessed on ladders realizing
every other requested test and capped coordinate at the same time. -/
def stationLows (k : Point δ → Cardinal.{u}) (X : Set (Point δ)) (i : Point δ)
    (M : ℕ → Point δ → Prop) (v : ℕ → Point δ → ℕ)
    (β : ℕ → Cardinal.{u}) (n : ℕ) : Set Cardinal.{u} :=
  {ν | ν < β n ∧ ∃ e c, StationRowLadder k X i M v e c ∧ c ≤ β ∧ c n = ν}

theorem CutLaw.station_width (hU : CutLaw X i U) (h : CutRowData k μ G C)
    (hi : Order.cof (Iio i) = ℵ₀) (hM : ∀ n, U.Eventually (M n))
    (ht : ∀ n, HasTrueCofinality (frame (fun l => horizontalRow k (v n l) l) U)
      (length (β n))) (L : Set ℕ) :
    (∃ e c, StationRowLadder k X i M v e c ∧ c ≤ β ∧ ∀ n ∈ L, c n = β n) ∨
      ∃ n ∈ L, ¬ (stationLows k X i M v β n).Countable := by
  classical
  by_cases hx : ∀ n ∈ L, (stationLows k X i M v β n).Countable
  · let B (n : ℕ) := {ν | n ∈ L ∧ ν ∈ stationLows k X i M v β n}
    have hc (n : ℕ) : (B n).Countable := by
      by_cases hn : n ∈ L
      · exact (hx _ hn).mono fun _ hp => hp.2
      exact countable_empty.mono fun _ hp => (hn hp.1).elim
    obtain ⟨e,c,p,hle,ha⟩ := hU.station_cap h hi hM ht (B := B) hc (fun _ _ hz => hz.2.1)
    exact Or.inl ⟨e,c,p,hle,fun n hn => (hle n).eq_or_lt.resolve_right fun hl =>
      ha n ⟨hn,hl,e,c,p,hle,rfl⟩⟩
  push Not at hx
  exact Or.inr hx

end InfinitaryCombinatorics.PCF
