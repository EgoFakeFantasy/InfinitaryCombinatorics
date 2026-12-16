import InfinitaryCombinatorics.PCF.RawGapRows

/-!
# The very same input stripe is cofinal at a club of earlier cuts
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
  {d : ℕ} {X Y : Set (Point δ)} {l : Point δ} {r : I → Point δ × ℕ}
/-- No stationarity of X is assumed. Its accumulation points are
taken in the original order, and then restricted to the cut. -/
theorem RawCutStripe.local_acc (p : RawCutStripe k G i X d)
    (hi : ℵ₀ < Order.cof (Iio i)) :
    IsClub {j : Iio i | j.val ∈ StrictLimitPoints X} := by
  obtain ⟨hne,hmax⟩ := initial_limit (one_lt_aleph0.trans hi)
  letI := hne
  letI := hmax
  have hco : IsCofinal {j : Iio i | j.val ∈ X} := by
    intro j
    obtain ⟨z,hz,hj,hl⟩ := p.accumulates.2 _ j.property
    exact ⟨⟨z,hl⟩,hz,hj.le⟩
  have he : StrictLimitPoints {j : Iio i | j.val ∈ X} =
      {j : Iio i | j.val ∈ StrictLimitPoints X} := by
    ext j
    constructor
    · rintro ⟨⟨x,hx⟩,h⟩
      refine ⟨⟨x.val,hx⟩,fun t ht => ?_⟩
      obtain ⟨z,hz,hl,hu⟩ := h ⟨t,ht.trans j.property⟩ ht
      exact ⟨z.val,hz,hl,hu⟩
    rintro ⟨⟨x,hx⟩,h⟩
    refine ⟨⟨⟨x,hx.trans j.property⟩,hx⟩,fun t ht => ?_⟩
    obtain ⟨z,hz,hl,hu⟩ := h t.val ht
    exact ⟨⟨z,hu.trans j.property⟩,hz,hl,hu⟩
  exact he ▸ strictLimitPoints_isClub hi.ne' hco

end InfinitaryCombinatorics.PCF
