import InfinitaryCombinatorics.PCF.OmegaSquareCut

/-!
# At all remaining low cuts the original law has a stable support

The least illegal value is needed only to keep a large set
for the original law, not for the cofinality conclusion.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)}

theorem CutLaw.small_value (h : CutLaw C i U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hx : i ∈ StrictLimitPoints C) (hs : (k i).IsSingular)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hr : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
      ρ ∈ range (fun j => finStep (k j) (n+1)))
    (hlt : τ < μ)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hn : τ ∉ range (horizontalRow k 0))
    (ha : TerminalAlternative k C i U τ) (hle : τ ≤ omegaSquareStep (k i)) :
    Order.cof (Iio i) = ℵ₀ ∧ ∃ Y ⊆ C, U.Eventually Y ∧ ExactTerminalAt k Y i τ := by
  refine ⟨Classical.byContradiction fun hcf =>
    hle.not_gt (h.omegaSquare_lt hk hp hc hg hx hs hw hr hcf hlt ht hn),?_⟩
  rcases ha with h'|⟨_,_,_,_,_,_,he,hg'⟩
  · exact h'
  exact (he.2.2.2.1.not_ge (hle.trans (ciSup_le fun n => (hg' n).le))).elim

end InfinitaryCombinatorics.PCF
