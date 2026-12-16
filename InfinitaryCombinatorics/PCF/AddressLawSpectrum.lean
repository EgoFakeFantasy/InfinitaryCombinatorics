import InfinitaryCombinatorics.PCF.MixedHeightEscape

/-!
# The address projection computes both the mixed spectrum and its true-value test
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

theorem AddressTable.source (q : AddressTable k μ D p) (hD : IsClub D)
    (w : ClubReservoir E P) (h : CutRowData k μ G C) (hd : δ.IsRegular) (n : ℕ) :
    ReadingSet (addressValue k μ)
      ((cutFiberIdeal P hd h.uncountable).pushforward fun x => p x n) =
      ReadingSet (horizontalRow k (n+1)) ((pointNS hd h.uncountable).localize E) := by
  rw [← (q.fixed hD w.toClubPressure h hd n).spectrum,w.law hd h.uncountable]

theorem AddressTable.mixed (q : AddressTable k μ D p) (hD : IsClub D)
    (w : ClubReservoir E P) (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (hc : ∀ ξ < μ, ∃ i, ξ < k i) (m : CutFiber P → ℕ) (τ : Cardinal.{u}) :
    let K₀ := cutFiberIdeal P hd h.uncountable
    let L := K₀.pushforward fun x => p x (m x)
    (τ ∈ ReadingSet (addressValue k μ) L ↔ OnSupport (topHeight μ) (hitHeights k μ K₀ m) τ) ∧
    (HasTrueCofinality (frame (addressValue k μ) L) (length τ) ↔
      ∀ r ∈ hitHeights k μ K₀ m, topHeight μ r = τ) := by
  have hq := q.moving hD w.toClubPressure h hd m
  dsimp only
  exact ⟨by rw [← hq.spectrum]; exact w.mixed_range h hd hc m τ,
    (hq.proper_iff (w.fiber_proper hd h.uncountable)).symm.trans (w.mixed_true h hd hc m τ)⟩

theorem AddressTable.escape (q : AddressTable k μ D p) (hD : IsClub D)
    (w : ClubReservoir E P) (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (hc : ∀ ξ < μ, ∃ i, ξ < k i) (m : CutFiber P → ℕ) :
    let K₀ := cutFiberIdeal P hd h.uncountable
    let L := K₀.pushforward fun x => p x (m x)
    (∃ τ, omegaStep μ < τ ∧ τ ∈ ReadingSet (addressValue k μ) L) ↔
      ∀ n : ℕ, ∃ r ∈ hitHeights k μ K₀ m, n ≤ r.down := by
  dsimp only
  rw [← topHeight.escape_iff h.singular.aleph0_le]
  exact exists_congr fun τ => and_congr_right fun _ => (q.mixed hD w h hd hc m τ).1

end InfinitaryCombinatorics.PCF
