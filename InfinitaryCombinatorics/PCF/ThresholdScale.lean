import InfinitaryCombinatorics.PCF.ThresholdScreen

/-!
# A full cofinal set of original heights attains the threshold modulo finite
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}

theorem RowThreshold.spectrum (z : RowThreshold k t c σ)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C) :
    SpectralTrace (fun n : ULift.{u} ℕ => c (n.down+1))
      (heightFr (thresholdHeights e a (G σ))) σ σ := by
  let Z := thresholdHeights e a (G σ)
  have hj := Ideal.finiteSet_isProper.pushforward e
  obtain ⟨W,hw,he⟩ := exists_ultrafilterDual_ideal_extending _ hj
  let V (_ : ULift.{u} ℕ) := W
  have hv (n) : (V n).IsUltrafilterDual := hw
  have hz (D : Ideal (ULift.{u} ℕ)) (hd : D.IsUltrafilterDual) (hl : (heightFr Z).Le D)
      (ξ) (ht : HasTrueCofinality (frame (fun n : ULift.{u} ℕ => c (n.down+1)) D)
        (length ξ)) : σ ≤ ξ ∧ ξ ≤ σ := by
    have hf := freeHeights_of_extends hd hl
    have hm : D.Eventually fun m => m.down ∈ Z := hl _ ⟨0,fun _ _ hy hn => hn hy⟩
    have hmem : (D.fubini (switchedRows a V)).Eventually (G σ) :=
      D.eventually_mono (Q := fun y => (switchedRows a V y).Eventually (G σ)) hm
        fun _ hy => he _ hy
    exact ⟨z.least.2 ⟨D,hf,ht⟩,h.system.tcf_le_of_mem
      (hd.fubini _ (switchedRows.ultra hv a)) (p.switched_read h hf ht hv (fun _ => he)) hmem⟩
  refine ⟨hz,fun _ => ?_⟩
  apply tcf_of_all_extensions (p.late_regular h) (p.late_width h) (heightFr_proper (z.cofinal p h))
  intro D hd hl
  obtain ⟨ξ,_,ht⟩ := ultra_tcf_indexed (p.late_regular h) hd
  obtain ⟨hl',hu'⟩ := hz D hd hl ξ ht
  exact (le_antisymm hu' hl') ▸ ht

/-- Independence from the particular system of generators is built
into the least reading. Only the witnessing set of heights can vary. -/
theorem RowThreshold.frechet (z : RowThreshold k t c σ)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C) :
    ∃ Z : Set ℕ, IsCofinal Z ∧
      HasTrueCofinality (frame (fun n : ULift.{u} ℕ => c (n.down+1)) (heightFr Z)) (length σ) :=
  ⟨_,z.cofinal p h,(z.spectrum p h).2 rfl⟩

end InfinitaryCombinatorics.PCF
