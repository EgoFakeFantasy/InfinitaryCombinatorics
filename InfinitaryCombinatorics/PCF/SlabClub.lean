import InfinitaryCombinatorics.PCF.FrechetPacketClub
import InfinitaryCombinatorics.PCF.SlabGap

/-!
# Slabs or a large mixed spectrum at the same least terminal obstruction

The ladder is inside an arbitrary prescribed large set, and its
pure rows still satisfy the previous exact spectral traces. This
is a reduction of Sh:805 Theorem 2.7 at length ω₁, not a proof of
the desired club conclusion.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}

theorem FiniteRowClub.slab_of_failure (hf : FiniteRowClub k μ)
    (hδ : δ = Order.succ ℵ₀) (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ i, δ < k i)
    (hg : StrictMono k) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) {A : Set (Point δ)} (hA : IsClub A) :
    ∃ E ⊆ A, IsClub E ∧ ∃ τ < μ,
      OnSupport (horizontalRow k 0) E τ ∧ τ ∉ range (horizontalRow k 0) ∧
      (∀ ν < τ, OnSupport (horizontalRow k 0) E ν → ν ∈ range (horizontalRow k 0)) ∧
      ∃ B, JechSystem (rowArray k) B ∧
        ∀ U : Ideal (Point δ), U.IsUltrafilterDual → U.Eventually E →
          HasTrueCofinality (frame (horizontalRow k 0) U) (length τ) →
          ∃ b : ℕ → Cardinal.{u}, b 0 = τ ∧
            (∀ n, HasTrueCofinality (frame (horizontalRow k n) U) (length (b n))) ∧
            ∀ ρ < μ, ∀ Z : Set (Point δ), U.Eventually Z →
              ∃ e : ℕ → Point δ, StrictMono e ∧ (∀ m, e m ∈ E ∩ Z) ∧
                (∀ n, SpectralTrace (horizontalRow k n) ((Ideal.finiteSet ℕ).pushforward e)
                  (horizontalFloor μ ρ (b n)) (b n)) ∧
                RawSlabAlternative k e B τ := by
  obtain ⟨E,hs,hE,τ,ht,ha,hn,hmin,B,_,_,hB,_,h⟩ :=
    hf.synchronized_ladder_of_failure hδ hd hu hk hg he hw hbad hA
  refine ⟨E,hs,hE,τ,ht,ha,hn,hmin,B,hB,?_⟩
  intro U hu' hE' hτ
  obtain ⟨b,hb,hbt,hseq⟩ := h U hu' hE' hτ
  refine ⟨b,hb,hbt,?_⟩
  intro ρ hρ Z hZ
  obtain ⟨e,hx,hz,hs',_⟩ := hseq ρ hρ Z hZ
  have h0 := hs' 0
  rw [hb,horizontalFloor,if_pos ht] at h0
  exact ⟨e,hx,hz,hs',rawSlab_of_trace (fun i => (hu.trans (hk i)).le)
    (fun i => (mk_ord_toType δ).trans_lt (hk i)) hw hB hx.injective h0⟩

end InfinitaryCombinatorics.PCF
