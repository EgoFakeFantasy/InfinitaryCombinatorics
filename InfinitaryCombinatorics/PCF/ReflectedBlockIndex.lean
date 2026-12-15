import InfinitaryCombinatorics.PCF.AnchoredThresholdClub

/-!
# Reading the block index at just one original station

No common countable bound for the outer ultrafilter is used.
Only the finite positive row at its original input height is read.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Ideal (Point δ)} {σ : Cardinal.{u}}

theorem RowAnchor.screen_index (h : RowAnchor μ B j V)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k) (hs : (k i).IsSingular)
    (hB : JechSystem (rowArray k) B) (hT : TracePlateau k μ B T d)
    (hV : CutLaw T i V) (hτ : τ < μ)
    (hex : ∀ t, k i ≤ k t → finStep (k t) (n+1) ≤ τ →
      (j,n+1) ∈ B (finStep (k t) (n+1)) → omegaStep^[m] (k i) ≤ k t)
    (hv : HasTrueCofinality (frame (pairedRow k (fun _ => n)) V) (length ν))
    (hle : ν ≤ τ) :
    ∃ t, omegaStep^[m] (k i) ≤ k t ∧ finStep (k t) (n+1) = ν := by
  have hi := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) hV.strict_limit)
  have hν := hle.trans_lt hτ
  obtain ⟨t,ht⟩ := hT.rows n ν hν ⟨V,hV.ultra,fun hn =>
    (hV.ultra.small_iff_not_eventually _).mp hn
      (V.eventually_mono hV.sites fun _ hj => hj.1),hv⟩
  change finStep (k t) (n+1) = ν at ht
  have hlo := hV.lower hc hg hi hs (fun j => finStep_regular (hk j) n)
    (fun _ => lt_finStep_succ _ n) hv
  have hti : k i ≤ k t := le_of_not_gt fun hti =>
    (finStep_lt hti hs (n+1)).not_ge (hlo.le.trans_eq ht.symm)
  exact ⟨t,hex t hti (ht.trans_le hle) (ht.symm ▸ h.at_value hk hp hB hV.ultra hv hν),ht⟩

end InfinitaryCombinatorics.PCF
