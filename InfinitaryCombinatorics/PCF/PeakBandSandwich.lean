import InfinitaryCombinatorics.PCF.PeakBandCoface

/-!
# Read a sandwich on any actual ideal without replacing the index domain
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
/-- All low generators are small on the original index domain.
The arbitrary selector may repeat the same actual coordinate. -/
theorem JechSystem.sandwich_readout {I A : Type u} {a : A → Cardinal.{u}}
    {K : Ideal I} {B : Cardinal.{u} → Set A} (h : JechSystem a B)
    (hr : ∀ t, (a t).IsRegular) (hp : ∀ t, #A < a t)
    (hi : ∀ t, #I < a t) (hK : K.IsProper)
    (r : I → A) (ht : K.Eventually fun l => r l ∈ B τ)
    (hl : ∀ ν < τ, K.Eventually fun l => r l ∉ B ν) :
    HasTrueCofinality (frame (a ∘ r) K) (length τ) := by
  apply tcf_of_all_extensions (fun l => hr (r l)) (fun l => hi (r l)) hK
  intro V hV he
  obtain ⟨ν,_,hv⟩ := ultra_tcf_indexed (a := a ∘ r) (fun l => hr (r l)) hV
  have hz := hV.pushforward r
  have hc := (readout_tcf_iff r hr hi hV ν).mpr hv
  have hu : ν ≤ τ := h.tcf_le_of_mem hz hc
    ((Ideal.pushforward_eventually_iff _ _ _).mpr (he _ ht))
  have hg : τ ≤ ν := by
    by_contra! hf
    exact ultra_generator hr hp (h.generates ν) hz hc
      (V.subset_small (he _ (hl ν hf)) fun _ hm hn => hn hm)
  exact le_antisymm hu hg ▸ hv

end InfinitaryCombinatorics.PCF
