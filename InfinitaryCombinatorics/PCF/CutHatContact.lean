import InfinitaryCombinatorics.PCF.CutHatDuality

/-!
# Reconstruct the complete high contact, not only a row-by-row enlargement
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
theorem CutRowData.full_iff (h : CutRowData k μ G C)
    (q : TracePlateau k μ G E d) (hd : δ.IsRegular)
    (ha : d ≤ a) (hp : 0 < a) (w : CutLaw E i U) :
    (∃ τ, FullRowsOn k U i a τ) ↔
      ∀ n ≥ a, U.Eventually (fun j => (j,n+1) ∉ cutHats k G i) := by
  constructor
  · rintro ⟨τ,_,_,hh⟩ n hn
    obtain ⟨ν,_,ht,hl⟩ := hh n hn
    exact (h.jump_hat_iff q hd w (hp.trans_le hn) ht).mp hl
  intro hu
  obtain ⟨τ,hτ,ht⟩ := (h.reading 0).realize w.ultra
  have hall (n : ℕ) (hn : a ≤ n) : ∃ ν ≤ τ,
      HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν) ∧
        finStep (omegaStep (k i)) (n+1) ≤ ν := by
    obtain ⟨ν,_,hv⟩ := (h.reading (n+1)).realize w.ultra
    exact ⟨ν,q.pure_le_terminal h.aleph h.size h.system w ht (ha.trans hn) hv,hv,
      (h.jump_hat_iff q hd w (hp.trans_le hn) hv).mpr (hu n hn)⟩
  refine ⟨τ,ht,lt_of_le_of_ne (le_of_not_gt ?_) ?_,hall⟩
  · intro hl
    obtain ⟨n,hn⟩ := below_omegaStep hl
    obtain ⟨ν,hv,_,hν⟩ := hall (max a n) (le_max_left _ _)
    exact hn.not_ge ((((finStep_strictMono _).monotone
      (Nat.succ_le_succ (le_max_right a n))).trans hν).trans hv)
  exact fun he =>
    (omegaStep_singular ((h.aleph i).trans (lt_omegaStep _).le)).not_isRegular (he.symm ▸ hτ)

end InfinitaryCombinatorics.PCF
