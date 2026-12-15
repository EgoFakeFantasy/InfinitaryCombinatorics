import InfinitaryCombinatorics.PCF.TowerTransport

/-!
# Unavoidable original terminal failures under every cofinal thinning of an address family
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
theorem TowerAddresses.spectrum (p : TowerAddresses k b T S g)
    (h : RecurrentPrefixTower k μ G E Q T V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (hq : Q ⊆ E)
    (hg : Monotone k) (he : ∀ ξ < μ, ∃ i, ξ < k i) (hl : τ < μ) :
    OnSupport (horizontalRow k 0) (g '' S) τ ↔ τ ∈ b '' (S ∪ StrictLimitPoints S) :=
  (p.support h hk hp).trans (h.spectrum hk hp hG hq hg he p.sub hl)

/-- Stationarily many failures of the original labels, all realised
modulo bounded sets and not just by a prescribed ultrafilter. -/
theorem TowerAddresses.unavoidable (p : TowerAddresses k b T S g)
    (h : RecurrentPrefixTower k μ G E Q T V b)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (hq : Q ⊆ E)
    (ha : A ⊆ S) (hac : IsCofinal A) :
    PcfProject.Stationary {i ∈ T | b i < μ ∧ b i ∉ range (horizontalRow k 0) ∧
      omegaSquareStep (k i) < b i ∧ i ∈ StrictLimitPoints (g '' A) ∧
      ∃ hi : ∃ j, j < i, HasTrueCofinality
        (frame (horizontalRow k 0) (cutWindow (g '' A ∩ Iio i) i hi)) (length (b i))} := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  refine stationary_mono ?_ (stationary_inter_isClub hcf h.missed
    (strictLimitPoints_isClub hcf hac))
  rintro i ⟨⟨hi,hb⟩,ha'⟩
  have p' := p.restrict ha
  exact ⟨hi,(h.table.active _ (h.active hi)).below,hb,h.sharp _ hi hb,
    (p'.limits h.club).symm ▸ ha',ha'.1,p'.bounded h hk hp hG hq ha'⟩

theorem TowerAddresses.off_club (p : TowerAddresses k b T S g)
    (hmove : ∀ j ∈ S, j < g j) : Disjoint (g '' S) T := by
  rw [Set.disjoint_left]
  rintro _ ⟨j,hj,rfl⟩ ht
  exact (lt_irrefl _ (p.upper j hj _ ht (hmove j hj)))

end InfinitaryCombinatorics.PCF
