import InfinitaryCombinatorics.PCF.ReversalForkAlternatives

/-!
# A fixed trace whose earlier terminal labels occur in each later terminal generator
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
structure NestedTrace (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E : Set (Point δ))
    (d : ℕ) : Prop extends TracePlateau k μ G E d where
  countable : ∀ i ∈ E, Order.cof (Iio i) = ℵ₀
  nested : ∀ i ∈ E, ∀ j ∈ E, j < i → (j,0) ∈ G (horizontalRow k 0 i)

theorem CutRowData.omission_front (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (q : TracePlateau k μ G E d) :
    ∃ D : Set (Point δ), IsClub D ∧
      ∀ i ∈ D, Order.cof (Iio i) = ℵ₀ → i ∉ lateFront k E →
        ∀ j ∈ E ∩ D, j < i → (j,0) ∈ G (horizontalRow k 0 i) := by
  obtain ⟨D,hD,hw⟩ := row_anchor_club hd h.uncountable h.large h.system q.stationary q.rows
  refine ⟨D,hD,fun i hi hω hn j hj hji => ?_⟩
  by_contra ho
  obtain ⟨a,ha,w⟩ := q.common_floor h hd hω ho (hw _ hi _ hj hji) hji
  obtain ⟨U,hu,hc⟩ := w.cross h
  exact hn (lateFront.mem_iff.mpr ⟨U,a,hu,hω,w.values h q ha Subset.rfl hu (hc i w)⟩)

end InfinitaryCombinatorics.PCF
