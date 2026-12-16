import InfinitaryCombinatorics.PCF.ObserverExternalEnvelope

/-!
# A tower of maxima of the original eligible prefixes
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
  {W : Ideal (Point δ × ℕ)} {y : Point δ × ℕ} {X : Set (Point δ)}
  {z : Point δ → ℕ → Point δ × ℕ}
  {l t : Point δ} {a : ℕ → Point δ} {r' : Point δ × ℕ}
  {I : Type u} {K : Ideal I} {e : I → Point δ} {d' : I → ℕ}
  {R : Set (Point δ × ℕ)}
  {J : Ideal I}
  {Y : Set (Point δ)} {F : Set ℕ} {s : ℕ → ℕ}
  {L' M : Set (Point δ)} {w : ℕ → Cardinal.{u}}
/-- In the unshifted branch, the full eligible prefix maxima are
themselves a Fréchet representation of the original tower value.
The maxima are chosen anew at each cut; no address shift is imposed. -/
theorem RecurrentPrefixTower.observer_envelopes (h : RecurrentPrefixTower k μ G E Q T V b)
    {f r : ℕ → ℕ} (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hR : ReceiverData k μ C D G P r f) (hq : Q ⊆ E) (he : E ⊆ D)
    (hA : PcfProject.Stationary A) (ha : TowerAddresses k b T A id) :
    ∃ S ⊆ A, ∃ d H M, IsClub M ∧ ObserverAtlas k μ G E S H d ∧
      (∀ i ∈ T ∩ M, ∃ p x, ObservedEnvelope k μ G E S H d i (b i) p x) ∧
      PcfProject.Stationary {i ∈ T ∩ M | b i ∉ range (horizontalRow k 0) ∧
        omegaSquareStep (k i) < b i ∧ ∃ p x, ObservedEnvelope k μ G E S H d i (b i) p x ∧
          (∃ a, ∀ n ≥ a, omegaStep (k i) ≤ k (x n)) ∧
          ∀ Z : Set ℕ, IsCofinal Z →
            HasTrueCofinality (frame (peakValues k p x) (heightFr Z)) (length (b i))} := by
  have h0 j := (hu.trans (hk j)).le
  have hp j := (mk_ord_toType δ).trans_lt (hk j)
  obtain ⟨S,hS,d,H,hg'⟩ := h.observer_atlas hd hu hk hg hc hR hq he hA ha
  obtain ⟨t,M,hM,hc'⟩ := hg'.cuts hd hu h0 hp h hq ha hS
  have hall (i) (hi : i ∈ T ∩ M) := (hc' i hi).envelope hu hk hg hc
  refine ⟨S,hS,d,H,M,hM,hg',hall,?_⟩
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  refine stationary_mono ?_ (stationary_inter_isClub hcf h.missed hM)
  rintro i ⟨⟨hi,hn⟩,hiM⟩
  obtain ⟨p,x,hx⟩ := hall i ⟨hi,hiM⟩
  exact ⟨⟨hi,hiM⟩,hn,h.sharp _ hi hn,p,x,hx,
    hx.readings.eventually_beyond hu hk hg hc hw hn,
    fun _ hz => hx.readings.frechet h0 hp hw hz⟩

end InfinitaryCombinatorics.PCF
