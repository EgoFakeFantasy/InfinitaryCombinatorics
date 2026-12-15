import InfinitaryCombinatorics.PCF.PeakReceiverLocation

/-!
# A single stationary grid with commuting bounded-ideal products at external cuts
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
/-- Under the self-address alternative, thin once for all peaks. At
each external limit there is one tuple of genuine receiver addresses.
Both products are on the original rows: horizontal limits use every
cofinal thinning, and the height limit uses any cofinal set of heights.
No arbitrary interchange of two ultrafilters is postulated. -/
theorem RecurrentPrefixTower.peak_rectangle (h : RecurrentPrefixTower k μ G E Q T V b)
    {f r : ℕ → ℕ} (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hR : ReceiverData k μ C D G P r f) (hq : Q ⊆ E) (he : E ⊆ D)
    (hA : PcfProject.Stationary A) (ha : TowerAddresses k b T A id) :
    ∃ H ⊆ A, ∃ p, PeakGeneratorGrid k μ G H p ∧
      PcfProject.Stationary {i ∈ StrictLimitPoints H | b i ∉ range (horizontalRow k 0)} ∧
      ∀ i ∈ StrictLimitPoints H, ∃ x, PeakReadings k μ G H p i (b i) x ∧
        (∀ n, ∀ X ⊆ H, ∀ hi : i ∈ StrictLimitPoints X,
          HasTrueCofinality (frame (pairedRow k (fun _ => p n)) (cutWindow (X ∩ Iio i) i hi.1))
            (length (finStep (k (x n)) (p n+1)))) ∧
        (∀ Z, IsCofinal Z → HasTrueCofinality (frame (peakValues k p x) (heightFr Z))
          (length (b i))) ∧
        (b i ∉ range (horizontalRow k 0) →
          (∀ j, ∃ a, ∀ n ≥ a, omegaStep (k (x n)) ≠ omegaStep (k j)) ∧
          ∃ a, ∀ n ≥ a, omegaStep (k i) ≤ k (x n) ∧ ∀ j ∈ T, i < j → x n < j) := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  obtain ⟨S,hS,d,hs⟩ := h.self_cap hd hu hR hq he hA ha
  obtain ⟨p,L,_,hl⟩ := hs.common_peaks hd hu h0 hp hg hc
  obtain ⟨F,_,hF⟩ := hl.grid hs hd hu hk
  let H := S ∩ L ∩ F
  have hHA : H ⊆ A := inter_subset_left.trans (hl.sub.trans hS)
  refine ⟨H,hHA,p,hF,?_,?_⟩
  · exact stationary_mono (fun _ hj => ⟨hj.2,hj.1.2⟩) (stationary_inter_isClub hcf h.missed
      (strictLimitPoints_isClub hcf (stationary_isCofinal hF.stationary)))
  intro i hi
  have hi' := strictLimitPoints_subset_of_dirSupClosed h.club.dirSupClosed
    (strictLimitPoints_mono (hHA.trans ha.sub) hi)
  have hall (U) (hU : CutLaw H i U) :
      HasTrueCofinality (frame (horizontalRow k 0) U) (length (b i)) :=
    ha.terminal h h0 hp hR.system hq (hU.enlarge (by simpa only [Set.image_id] using hHA))
  obtain ⟨x,hx⟩ := hF.read h0 hp hi (h.table.active _ (h.active hi')).below hall
  refine ⟨x,hx,fun n _ hX hl' => hx.bounded h0 hp n hX hl',
    fun _ hz => hx.frechet h0 hp hw hz,?_⟩
  intro hn
  obtain ⟨a,ha'⟩ := hx.eventually_beyond hu hk hg hc hw hn
  exact ⟨hx.escape h0 hp hw hn,a,fun n hn' => ⟨ha' n hn',fun j hj hlt =>
    (hx.address_window hu hk hg hc n).2 j (h.interleaved _ hi' _ hj hlt)⟩⟩

end InfinitaryCombinatorics.PCF
