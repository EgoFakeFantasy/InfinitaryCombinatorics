import InfinitaryCombinatorics.PCF.TerminalAlternative

/-!
# Forward realization at stationarily many genuine cuts

The original trace and its positive finite rows are preserved.
For the new, later sites we assert transfer of the terminal
spectrum only, not transfer of the pure finite-row bounds.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}

theorem FiniteRowClub.stationary_forward_of_failure (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) {A : Set (Point δ)} (hA : IsClub A) :
    ∃ E ⊆ A, IsClub E ∧
      (∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) E ρ →
        ρ ∈ range (fun j => finStep (k j) (n+1))) ∧
      PcfProject.Stationary {i | i ∈ StrictLimitPoints E ∧ (k i).IsSingular ∧
        ∃ S ⊆ E, IsClub S ∧ i ∈ StrictLimitPoints S ∧
        ∃ τ < μ, τ ∉ range (horizontalRow k 0) ∧ k i < τ ∧
        (∀ ν < τ, OnSupport (horizontalRow k 0) S ν → ν ∈ range (horizontalRow k 0)) ∧
        ∃ U, CutLaw S i U ∧
          HasTrueCofinality (frame (horizontalRow k 0) U) (length τ) ∧
          TerminalAlternative k S i U τ ∧
          (Order.succ (omegaStep (k i)) < τ ∨
            ∃ m, τ = finStep (k i) (m+1) ∧ TerminalStair k S i U m)} := by
  obtain ⟨E,heA,hE,hr,hstat⟩ :=
    hf.stationary_terminal_cuts hm hd hu hk hb hg hc he hw hbad hA
  refine ⟨E,heA,hE,hr,PcfProject.stationary_mono ?_ hstat⟩
  rintro i ⟨hi,hs,S,hsub,hS,hx,τ,ht,hn,hlt,hmin,U,hU,hτ,hcase⟩
  exact ⟨hi,hs,S,hsub,hS,hx,τ,ht,hn,hlt,hmin,U,hU,hτ,
    hU.terminal_alternative hu hk hc hg hx (he _ ht) hτ hn hmin,hcase⟩


end InfinitaryCombinatorics.PCF
