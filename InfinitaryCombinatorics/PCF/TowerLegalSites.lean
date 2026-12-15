import InfinitaryCombinatorics.PCF.TowerSpectrum

/-!
# Legal tower labels and the locations of their original addresses
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
/-- Only the original terminal row is used. At a tower limit the
address cannot precede its level. -/
theorem RecurrentPrefixTower.address_le (h : RecurrentPrefixTower k μ G E Q T V b)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : i ∈ StrictLimitPoints T) (he : horizontalRow k 0 j = b i) :
    i ≤ j := by
  have hi' := strictLimitPoints_subset_of_dirSupClosed h.club.dirSupClosed hi
  by_contra! hlt
  obtain ⟨l,hl,hjl,hli⟩ := hi.2 j hlt
  have hs := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) (h.accumulates hl))
  have hm := omegaStep_le (hg hjl) (hc.singular hg hs hu (hk l))
  have hle : horizontalRow k 0 j ≤ k i := Order.succ_le_of_lt (hm.trans_lt (hg hli))
  exact (h.over i hi').not_ge (he ▸ hle : b i ≤ k i)

theorem RecurrentPrefixTower.address_lt (h : RecurrentPrefixTower k μ G E Q T V b)
    (hg : StrictMono k) (hi : i ∈ T) (hj : j ∈ T) (hij : i < j)
    {l : Point δ} (he : horizontalRow k 0 l = b i) : l < j := by
  exact hg.lt_iff_lt.mp ((base_lt_horizontalRow k 0 l).trans
    (he.trans_lt (h.interleaved i hi j hj hij)))

/-- A faithful readout on a set S. The inequalities refer to the
original indices, not just to the cardinal values they encode. -/
structure TowerAddresses (k b : Point δ → Cardinal.{u})
    (T S : Set (Point δ)) (g : Point δ → Point δ) : Prop where
  sub : S ⊆ T
  value : ∀ j ∈ S, horizontalRow k 0 (g j) = b j
  lower : ∀ j ∈ S, j ≤ g j
  upper : ∀ j ∈ S, ∀ i ∈ T, j < i → g j < i

theorem TowerAddresses.strict (p : TowerAddresses k b T S g) :
    StrictMonoOn g S :=
  fun i hi j hj hij => (p.upper i hi j (p.sub hj) hij).trans_le (p.lower j hj)

theorem RecurrentPrefixTower.addresses (h : RecurrentPrefixTower k μ G E Q T V b)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hs : S ⊆ StrictLimitPoints T)
    (he : ∀ j ∈ S, b j ∈ range (horizontalRow k 0)) :
    ∃ g, TowerAddresses k b T S g := by
  have hx (j) : ∃ l, j ∈ S → horizontalRow k 0 l = b j := by
    by_cases hj : j ∈ S
    · obtain ⟨l,hl⟩ := he j hj
      exact ⟨l,fun _ => hl⟩
    exact ⟨j,fun h' => (hj h').elim⟩
  choose g hv using hx
  have hst := hs.trans (strictLimitPoints_subset_of_dirSupClosed h.club.dirSupClosed)
  exact ⟨g,hst,hv,fun j hj => h.address_le hu hk hg hc (hs hj) (hv _ hj),
    fun _ hj _ hi ht => h.address_lt hg (hst hj) hi ht (hv _ hj)⟩

end InfinitaryCombinatorics.PCF
