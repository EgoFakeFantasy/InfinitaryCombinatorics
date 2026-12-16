import InfinitaryCombinatorics.PCF.PeakMarginalLaw

/-!
# Refining an arbitrary site ultrafilter with a prescribed mixed support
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
theorem PeakGeneratorGrid.divergent_graph (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hu : U.IsProper) (he : U.Eventually H) {f : Point δ → ℕ}
    (hd : HeightDiverges U f) :
    HasTrueCofinality (frame (pairedRow k (p ∘ f)) U) (length τ) ↔
      HasTrueCofinality (frame (horizontalRow k 0) U) (length τ) := by
  simpa only [Ideal.pushforward_id] using
    h.marginal (e := id) (τ := τ) hk hp hw (PeakReadings.point_size hk hp) hu he hd

/-- The support need not contain a graph divergent modulo U. Use a joint
law above the uniform rectangular tail and recover the exact marginal. -/
theorem lift_peak_support {R : Set (Point δ × ℕ)} (hu : U.IsUltrafilterDual)
    (he : ∀ a : ℕ, U.Eventually fun j => ∃ n > a, (j,n) ∈ R) :
    ∃ W : Ideal (Point δ × ℕ), W.IsUltrafilterDual ∧ W.Eventually R ∧
      W.pushforward Prod.fst = U ∧ HeightDiverges W Prod.snd := by
  have hn : ¬ (rowRectangle U).Small R := by
    rintro ⟨a,ha⟩
    apply hu.1.not_eventually_of_forall_not _ (U.eventually_and (he a) ha)
    rintro j ⟨⟨n,hna,hjn⟩,hj⟩
    exact hj n hna hjn
  obtain ⟨W,hW,hle,hc⟩ := (SetIdeal.positive_iff_ultra (rowRectangle U) R).mp hn
  refine ⟨W,hW,hc,coupling_marginal (hW.1.pushforward Prod.fst) hu
    (rowRectangle.fst_le hle),fun a => ?_⟩
  exact hle _ ⟨a,U.eventually_of_forall fun _ _ h hn => hn h⟩

end InfinitaryCombinatorics.PCF
