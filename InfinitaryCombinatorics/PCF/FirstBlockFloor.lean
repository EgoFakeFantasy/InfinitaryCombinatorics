import InfinitaryCombinatorics.PCF.FirstBlockLadder

/-!
# A common finite cutoff for the entire first block
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}

/-- The finitely many early rows can consume only finitely many
first-block cofinalities. Late rows all read beyond the block. -/
theorem FirstGapLadder.first_floor (p : FirstGapLadder k μ S i t a e c)
    (hb : ∀ n, b (a+n) = c (n+1)) :
    ∃ R : ℕ, ∀ r ≥ R, ∀ n, b n ≠ finStep (k i) (r+1) := by
  classical
  have h (l : ℕ) : ∃ d : ℕ, ∀ r ≥ d, b l ≠ finStep (k i) (r+1) := by
    by_cases hl : b l < omegaStep (k i)
    · obtain ⟨d,hd⟩ := below_omegaStep hl
      exact ⟨d,fun r hr => (hd.trans_le ((finStep_strictMono _).monotone
        (Nat.succ_le_succ hr))).ne⟩
    exact ⟨0,fun r _ => ((finStep_lt_omegaStep _ _).trans_le (le_of_not_gt hl)).ne'⟩
  choose d hd using h
  refine ⟨(Finset.range a).sup d,?_⟩
  intro r hr l
  rcases lt_or_ge l a with hl | hl
  · exact hd l r ((Finset.le_sup (f := d) (Finset.mem_range.mpr hl)).trans hr)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [hb]
  exact ((finStep_lt_omegaStep _ _).trans ((lt_finStep_succ _ _).trans_le (p.late n).1)).ne'

end InfinitaryCombinatorics.PCF
