import InfinitaryCombinatorics.PCF.ColorNestedTrace

/-!
# Every tail law on the same sequence captures the full initial maximum, at an arbitrary cut
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
theorem NestedTrace.capture (w : NestedTrace k μ G E d)
    (h : CutRowData k μ G C) (u : CutLaw E i U)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    ∀ j ∈ E, j < i → (j,0) ∈ G τ := by
  intro j hj hji
  by_contra hn
  apply u.ultra.1.not_eventually_false
  apply U.eventually_mono (U.eventually_and (U.eventually_and u.sites
    (u.finalSeg j hji)) (h.row_hat u.ultra ht))
  intro l hl
  exact hn (h.system.transitive _ _ hl.2 (w.nested l hl.1.1.1 j hj hl.1.2))

theorem NestedTrace.maximum (w : NestedTrace k μ G E d)
    (h : CutRowData k μ G C) (u : CutLaw E i U)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    PrefixTop k E i τ :=
  u.prefix_top h.aleph h.size h.system ht (w.capture h u ht)

theorem NestedTrace.nominal (w : NestedTrace k μ G E d)
    (h : CutRowData k μ G C) (hi : i ∈ E) (u : CutLaw E i U)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    τ = horizontalRow k 0 i := by
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) u.strict_limit)
  exact le_antisymm (terminal_le_of_mem h.aleph h.size h.system u.ultra ht
    (U.eventually_mono u.sites fun _ hj => w.nested _ hi _ hj.1 hj.2))
    (w.toTracePlateau.lower h.singular h.uncountable h.large h.below h.strict
      h.continuous h.system hl u ht)

end InfinitaryCombinatorics.PCF
