import InfinitaryCombinatorics.PCF.EscapeRows

/-!
# Exact recovery at the height of the terminal on every escaping extension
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
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}

/-- Positive slots above all owner bounds have the actual terminal
value, on both sides of the strict descent. -/
theorem LowCutAssembly.escape_value {T : Set (Point δ)}
    (z : LowCutAssembly k S i R e x v H q) (p : FirstGapLadder k μ T i t a e c)
    (hr : CutRowData k μ G C) (hj : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hu : U.IsProper) (hle : (K.fubini (innerCutLaw x)).Le U)
    (hz : U.Eventually fun l => g l ≤ H (q l) l)
    (hg : ∀ M : Point δ → ℕ, U.Eventually fun l => M (q l) < g l) :
    HasTrueCofinality (frame (fun l => horizontalRow k (R + g l + 1) (q l)) U)
      (length (c 0)) ∧
    HasTrueCofinality (frame (fun l => v (q l) (g l) l) U) (length (c 0)) := by
  have ht : HasTrueCofinality (frame (horizontalRow k 0) (U.pushforward q))
      (length (c 0)) :=
    p.toStationRowLadder.slot_extension hr.aleph (hu.pushforward q)
      (fun A hA => (z.split hj he).project_le hle A (he A hA)) 0
  exact ⟨(hr.escape_rows hu hg).mpr ht, (z.escape_low hr.aleph hj he hu hle hz hg).mp ht⟩

end InfinitaryCombinatorics.PCF
