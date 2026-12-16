import InfinitaryCombinatorics.PCF.ThresholdTransfer
import InfinitaryCombinatorics.PCF.SlabPseudopower
import InfinitaryCombinatorics.PCF.HeightTraceOrder

/-!
# The actual height trace, including all its cofinal subsets
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {Z Y : Set ℕ} {χ : Cardinal.{u}} {s q : Point δ}

/-- A true single reading modulo the finite-height ideal, with the
pointwise upper bound on all the chosen heights. -/
structure ReachableHeights (c : ℕ → Cardinal.{u}) (σ : Cardinal.{u}) (Z : Set ℕ) : Prop where
  cofinal : IsCofinal Z
  cap : ∀ n ∈ Z, c (n+1) ≤ σ
  spectrum : SpectralTrace (fun n : ULift.{u} ℕ => c (n.down+1)) (heightFr Z) σ σ

theorem RowThreshold.reachable (z : RowThreshold k t c σ)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C) :
    ReachableHeights c σ (thresholdHeights e a (G σ)) := by
  refine ⟨z.cofinal p h,?_,z.spectrum p h⟩
  intro n hn
  obtain ⟨W,hw,he⟩ := exists_ultrafilterDual_ideal_extending _
    (Ideal.finiteSet_isProper.pushforward e)
  exact h.system.tcf_le_of_mem (hw.pushforward _)
    ((raw_height_iff h.aleph h.size hw (fun _ => a+n) _).mpr
      (p.stable W hw he (n+1))) (he _ hn)

theorem ReachableHeights.restrict (r : ReachableHeights c σ Z)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (hy : Y ⊆ Z) (hc : IsCofinal Y) : ReachableHeights c σ Y :=
  ⟨hc,fun n hn => r.cap n (hy hn),heightTrace_of_unique (p.late_regular h)
    (p.late_width h) hc fun _ hh => (hh.sub hy).eq_of_trace r.spectrum⟩

end InfinitaryCombinatorics.PCF
