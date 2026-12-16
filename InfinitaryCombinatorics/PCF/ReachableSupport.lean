import InfinitaryCombinatorics.PCF.ReachableHeights

/-!
# Low actual row values support an ordinary countable computation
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

/-- A fixed global label below μ cannot survive at unbounded finite
successor depths. This also treats a possible equality with σ. -/
theorem FirstGapLadder.avoid_label (p : FirstGapLadder k μ S i t a e c)
    (ξ : Cardinal.{u}) : ∃ b, ∀ n ≥ b, c (n+1) < μ → c (n+1) ≠ ξ := by
  obtain ⟨b,hb⟩ := uniform_finStep_cross ξ
  refine ⟨b,fun n hn hμ he => ?_⟩
  obtain ⟨s,_,hs⟩ := p.address n hμ
  exact (hb (a+n) (hn.trans (Nat.le_add_left _ _)) (k s)
    (he.symm.trans_lt (hs.trans_lt (finStep_lt_omegaStep _ _)))).ne (he.symm.trans hs)

theorem ReachableHeights.small (r : ReachableHeights c σ Z)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (hl : IsCofinal {n ∈ Z | c (n+1) < μ}) :
    SmallOn (fun n : ULift.{u} ℕ => c (n.down+1)) ℵ₀
      {n | n.down ∈ Z ∧ c (n.down+1) < min μ σ} σ := by
  obtain ⟨b,hb⟩ := p.avoid_label σ
  let T := {n ∈ Z | c (n+1) < min μ σ}
  have hc : IsCofinal T := by
    intro m
    obtain ⟨n,⟨hn,hl'⟩,hm⟩ := hl (max m b)
    exact ⟨n,⟨hn,lt_min hl' ((r.cap n hn).lt_of_ne (hb n (le_of_max_le_right hm) hl'))⟩,
      le_of_max_le_left hm⟩
  have hr := r.restrict p h (fun _ hn => hn.1) hc
  obtain ⟨D,hd,he⟩ := exists_ultrafilterDual_ideal_extending _ (heightFr_proper.{u} hc)
  obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed (p.late_regular h) hd
  have heq : ν = σ := HeightHit.eq_of_trace ⟨D,hd,he,ht⟩ hr.spectrum
  refine ⟨_,Subset.rfl,?_,D,hd,?_,heq ▸ ht⟩
  · exact (mk_set_le _).trans (by simp)
  exact fun hs => (hd.small_iff_not_eventually _).mp hs
    (he _ ⟨0,fun _ _ hn hn' => hn' hn⟩)

end InfinitaryCombinatorics.PCF
