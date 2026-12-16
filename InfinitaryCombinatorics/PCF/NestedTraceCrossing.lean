import InfinitaryCombinatorics.PCF.NestedTraceSeparation

/-!
# Off its own label a nested trace has a real all-late high witness at each countable common cut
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
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}
theorem TraceColumn.off_front (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C)
    (hd : δ.IsRegular) :
    ∃ D : Set (Point δ), IsClub D ∧
      ∀ i ∈ D, Order.cof (Iio i) = ℵ₀ → p i ≠ horizontalRow k 0 i →
        i ∈ lateFront k E := by
  letI := point_nonempty hd
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd h.uncountable
  obtain ⟨D,hD,ho⟩ := h.omission_front hd w.toTracePlateau
  have hF := strictLimitPoints_isClub hco
    (stationary_isCofinal (stationary_inter_isClub hco w.stationary hD))
  refine ⟨_,hD.inter hco hF,fun i hi hω hne => ?_⟩
  by_contra hn
  obtain ⟨U,u⟩ := prefix_cut_exists hi.2
  have he : CutLaw E i U := u.enlarge inter_subset_left
  have ht := z.read w h he
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) he.strict_limit)
  exact hne (le_antisymm (terminal_le_of_mem h.aleph h.size h.system he.ultra ht
    (U.eventually_mono u.sites fun _ hj => ho i hi.1 hω hn _ hj.1 hj.2))
    (w.toTracePlateau.lower h.singular h.uncountable h.large h.below h.strict
      h.continuous h.system hl he ht))

end InfinitaryCombinatorics.PCF
