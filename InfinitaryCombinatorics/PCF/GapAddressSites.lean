import InfinitaryCombinatorics.PCF.HighTowerSites

/-!
# Shifted addresses for the whole countable high set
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
structure GapAddresses (k b : Point δ → Cardinal.{u}) (T S : Set (Point δ))
    (g : Point δ → Point δ) : Prop extends TowerAddresses k b T S g where
  moved : ∀ j ∈ S, j < g j
  high : ∀ j ∈ S, Order.cof (Iio j) = ℵ₀ ∧ omegaSquareStep (k j) < b j

theorem GapAddresses.off (p : GapAddresses k b T S g) : Disjoint (g '' S) T :=
  p.toTowerAddresses.off_club p.moved

theorem RecurrentPrefixTower.gap_addresses (q : RecurrentPrefixTower k μ G E Q T V b)
    (h : CutRowData k μ G C) (hs : A ⊆ StrictLimitPoints T)
    (he : ∀ j ∈ A, Order.cof (Iio j) = ℵ₀ → b j ∈ range (horizontalRow k 0)) :
    ∃ g, GapAddresses k b T (highCountableSites k b A) g := by
  obtain ⟨g,p⟩ := q.addresses h.uncountable h.large h.strict h.continuous
    (S := highCountableSites k b A) (fun _ hj => hs hj.1) (fun _ hj => he _ hj.1 hj.2.1)
  refine ⟨g,p,fun j hj => (p.lower j hj).lt_of_ne ?_,fun _ hj => hj.2⟩
  intro hfix
  exact (highCountableSites.above hj).ne ((congrArg (horizontalRow k 0) hfix).trans (p.value j hj))

/-- All laws use the full original index type and the very same g. -/
theorem GapAddresses.push (p : GapAddresses k b T S g)
    (hi : i ∈ T) (hU : CutLaw S i U) : CutLaw (g '' S) i (U.pushforward g) := by
  refine ⟨hU.ultra.pushforward g,?_,?_⟩
  · exact U.eventually_mono hU.sites fun j hj =>
      ⟨mem_image_of_mem _ hj.1,p.upper _ hj.1 _ hi hj.2⟩
  intro t ht
  exact U.eventually_mono (U.eventually_and hU.sites (hU.finalSeg t ht))
    fun _ hj => hj.2.trans_le (p.lower _ hj.1.1)

end InfinitaryCombinatorics.PCF
