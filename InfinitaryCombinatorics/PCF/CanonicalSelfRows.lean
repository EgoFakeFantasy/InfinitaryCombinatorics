import InfinitaryCombinatorics.PCF.TerminalSelfSites

/-!
# Genuine canonical finite rows with unbounded heights on the same stationary family
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
/-- Simultaneous exact products at self sites and genuine terminal
failure at stationary many external limits. The two sets of receiving
cuts are deliberately not identified. -/
theorem RecurrentPrefixTower.canonical_self_rows (h : RecurrentPrefixTower k μ G E Q T V b)
    {f r : ℕ → ℕ} (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hR : ReceiverData k μ C D G P r f) (hq : Q ⊆ E) (he : E ⊆ D)
    (hA : PcfProject.Stationary A) (ha : TowerAddresses k b T A id) :
    ∃ S ⊆ A, ∃ d p L, IsClub L ∧ SelfRowCap k μ G S d ∧ CommonPeakRows k S (S ∩ L) d p ∧
      ∀ X ⊆ S ∩ L, IsCofinal X →
      PcfProject.Stationary {i ∈ T | b i < μ ∧ b i ∉ range (horizontalRow k 0) ∧
        omegaSquareStep (k i) < b i ∧ i ∈ StrictLimitPoints X ∧
        ∃ hi : ∃ j, j < i, HasTrueCofinality
          (frame (horizontalRow k 0) (cutWindow (X ∩ Iio i) i hi)) (length (b i))} := by
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  obtain ⟨S,hS,d,hs⟩ := h.self_cap hd hu hR hq he hA ha
  obtain ⟨p,L,hL,hl⟩ := hs.common_peaks hd hu h0 hp hg hc
  refine ⟨S,hS,d,p,L,hL,hs,hl,?_⟩
  intro X hx hco
  simpa only [Set.image_id] using ha.unavoidable h hd hu h0 hp hR.system hq
    (hx.trans (inter_subset_left.trans hS)) hco

end InfinitaryCombinatorics.PCF
