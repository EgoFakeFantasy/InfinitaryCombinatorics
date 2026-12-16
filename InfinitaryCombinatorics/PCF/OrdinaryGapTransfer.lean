import InfinitaryCombinatorics.PCF.FirstGapOrders

/-!
# Ordinary pp and the first available base in the original sequence
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {A T C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {Y : Type u} {K : Ideal Y} {r : Y → ℕ}

/-- At every cut in the stationary conclusion, either even the first
available terminal value is exceeded, or the actual ladder reads that
value and admits the two-order calculation. -/
theorem FiniteRowClub.ordinary_gap_alternative (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ a, PcfProject.Stationary {i ∈ StrictLimitPoints S | Order.cof (Iio i) = ℵ₀ ∧
      (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧
      ∃ t e c, horizontalRow k 0 t < μ ∧ FirstGapLadder k μ S i t a e c ∧
        omegaStep (k t) < pseudopower (k i) ∧
        (horizontalRow k 0 t < c 0 ∨ (c 0 = horizontalRow k 0 t ∧
          ∀ n, ∃ s ≥ t, c (n+2) = finStep (k s) (a+n+2) ∧ horizontalRow k 0 s = c 0))} := by
  obtain ⟨a,hA⟩ := hf.stationary_first_gap hm hd hu hk hb hg hc he hw hbad hS
  refine ⟨a,PcfProject.stationary_mono ?_ hA⟩
  rintro i ⟨hi,hco,hs,hco',t,e,c,ht,p⟩
  refine ⟨hi,hco,hs,hco',t,e,c,ht,p,p.strict_gap,?_⟩
  rcases p.large.eq_or_lt with heq|hlt
  · exact Or.inr ⟨heq.symm,fun n =>
      (p.same_block (fun j => (hu.trans (hk j)).le) hg ht heq.symm n).2⟩
  exact Or.inl hlt

/-- No test above countable cofinality; ordinary pp, not the
inclusive width of the source prefix. Equality is allowed. -/
theorem FiniteRowClub.omega_of_ordinary_gap (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hA : IsClub A)
    (hgap : ∀ i ∈ A, Order.cof (Iio i) = ℵ₀ → (k i).IsSingular → (k i).ord.cof = ℵ₀ →
      ∀ t, i < t → IsLeast {j | omegaStep (k i) ≤ k j} t →
      pseudopower (k i) ≤ omegaStep (k t)) : OmegaOneClub k μ := by
  by_contra hn
  have hS : PcfProject.Stationary (univ : Set (Point δ)) := by
    intro E hE
    obtain ⟨j,hj,_⟩ := hE.isCofinal (point_nonempty hd).some
    exact ⟨j,trivial,hj⟩
  obtain ⟨_,hs⟩ := hf.stationary_first_gap hm hd hu hk hb hg hc he hw hn hS
  obtain ⟨i,⟨_,hi,hsi,hcf,t,_,_,_,p⟩,ha⟩ := stationary_meets_club hs hA
  exact p.strict_gap.not_ge (hgap i ha hi hsi hcf t p.later p.first)

end InfinitaryCombinatorics.PCF
