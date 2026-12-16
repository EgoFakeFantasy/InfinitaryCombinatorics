import InfinitaryCombinatorics.PCF.FirstGapStationary

/-!
# The tight endpoint pins every late address to the same omega block
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {A T C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {Y : Type u} {K : Ideal Y} {r : Y → ℕ}

theorem FirstGapLadder.tight (p : FirstGapLadder k μ S i t a e c)
    (hcap : pseudopower (k i) ≤ horizontalRow k 0 t) :
    c 0 = horizontalRow k 0 t := le_antisymm ((p.width 0).2.trans hcap) p.large

/-- Discard at most the first slot, so the height is at least two.
A second or later successor cannot be the successor of a singular
limit. No singularity hypothesis on the other base points is used. -/
theorem FirstGapLadder.same_block (p : FirstGapLadder k μ S i t a e c)
    (hk : ∀ j, ℵ₀ ≤ k j) (hg : StrictMono k) (ht : horizontalRow k 0 t < μ)
    (he : c 0 = horizontalRow k 0 t) (n : ℕ) :
    c (n+2) < omegaStep (k t) ∧
      ∃ s ≥ t, c (n+2) = finStep (k s) (a+n+2) ∧ horizontalRow k 0 s = c 0 := by
  have hb := (p.late (n+1)).2.trans_eq he
  obtain ⟨s,hst,hv⟩ := p.address (n+1) (hb.trans_lt ht)
  have hv' : c (n+2) = finStep (k s) (a+n+2) := hv
  have hsing := omegaStep_singular (hk t)
  have hlo : c (n+2) < omegaStep (k t) := by
    refine lt_of_le_of_ne (Order.lt_succ_iff.mp (lt_of_le_of_ne hb ?_)) ?_
    · intro htop
      have hh : Order.succ (finStep (k s) (a+n+1)) = Order.succ (omegaStep (k t)) :=
        (finStep_succ _ _).symm.trans (hv'.symm.trans htop)
      exact hsing.not_isRegular (Order.succ_injective hh ▸ finStep_regular (hk s) (a+n))
    intro hx
    exact hsing.not_isRegular (hv'.symm.trans hx ▸ finStep_regular (hk s) (a+n+1))
  have hst' : k s < omegaStep (k t) :=
    (lt_finStep_succ (k s) (a+n+1)).trans (hv'.symm.trans_lt hlo)
  exact ⟨hlo,s,hst,hv',(congrArg Order.succ (le_antisymm (omegaStep_le hst' hsing)
    (omegaStep_monotone (hg.monotone hst)))).trans he.symm⟩

end InfinitaryCombinatorics.PCF
