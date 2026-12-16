import InfinitaryCombinatorics.PCF.PeakGraphLift

/-!
# Exact mixed spectrum of every subrelation on the peak grid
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
/-- Any support on the grid splits into a fixed-height case and a
terminal case. The latter uses one and the same site law at all thresholds. -/
theorem PeakGeneratorGrid.mixed_spectrum (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    {R : Set (Point δ × ℕ)} (hR : ∀ q ∈ R, q.1 ∈ H) :
    OnSupport (peakTable k p) R τ ↔
      (∃ n, OnSupport (pairedRow k (fun _ => p n)) {j | (j,n) ∈ R} τ) ∨
      ∃ U : Ideal (Point δ), U.IsUltrafilterDual ∧
        (∀ a : ℕ, U.Eventually fun j => ∃ n > a, (j,n) ∈ R) ∧
        HasTrueCofinality (frame (horizontalRow k 0) U) (length τ) := by
  constructor
  · rintro ⟨W,hW,hn,ht⟩
    have hr : W.Eventually R := (hW.small_or_compl_small _).resolve_left hn
    have hu := hW.pushforward Prod.fst
    by_cases hc : ∃ n, W.Eventually fun q => q.2 = n
    · obtain ⟨n,hc⟩ := hc
      left
      refine ⟨n,_,hu,fun hs => (hu.small_iff_not_eventually _).mp hs ?_,
        (h.fixed_column hk hp hW.1 hc).mp ht⟩
      exact W.eventually_mono (W.eventually_and hr hc) fun q hq => by
        change (q.1,n) ∈ R
        rw [← hq.2]
        exact hq.1
    have hd : HeightDiverges W Prod.snd :=
      (hW.pushforward Prod.snd).eventually_nat_lt_of_forall_ne_excludePoint
        fun n hn => hc ⟨n,(hW.pushforward_eq_excludePoint_iff_eventually_eq _ _).mp hn⟩
    have he : W.Eventually fun q => q.1 ∈ H := W.eventually_mono hr hR
    exact Or.inr ⟨_,hu,fun a => W.eventually_mono (W.eventually_and hr (hd a))
      (fun q hq => ⟨q.2,hq.2,hq.1⟩),
      (h.marginal hk hp hw (rowArray_progressive hk hp) hW.1 he hd).mp ht⟩
  rintro (⟨n,U,hu,hn,ht⟩ | ⟨U,hu,he,ht⟩)
  · let r : Point δ → Point δ × ℕ := fun j => (j,n)
    have hW := hu.pushforward r
    have hc : (U.pushforward r).Eventually fun q => q.2 = n :=
      U.eventually_of_forall fun _ => rfl
    refine ⟨_,hW,hn,(h.fixed_column hk hp hW.1 hc).mpr ?_⟩
    rw [Ideal.pushforward_comp]
    change HasTrueCofinality (frame (pairedRow k (fun _ => p n)) (U.pushforward (fun j => j)))
      (length τ)
    rwa [Ideal.pushforward_id]
  obtain ⟨W,hW,hc,heq,hd⟩ := lift_peak_support hu he
  have hj : W.Eventually fun q => q.1 ∈ H := W.eventually_mono hc hR
  refine ⟨W,hW,fun hs => (hW.small_iff_not_eventually _).mp hs hc,
    (h.marginal hk hp hw (rowArray_progressive hk hp) hW.1 hj hd).mpr ?_⟩
  rwa [heq]

end InfinitaryCombinatorics.PCF
