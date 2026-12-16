import InfinitaryCombinatorics.PCF.PeakBoundarySupport

/-!
# Commuting all upper-height spectra with projection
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
/-- Exact boundary operation on spectra. Neither side requires a single
ultrafilter to have been specified for all the thresholds. No cutoff μ
on the value and no uniformity assumption on the support. -/
theorem PeakGeneratorGrid.boundary (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hr : ∀ q ∈ R, q.1 ∈ H) :
    (∀ a, OnSupport (peakTable k p) (peakTail R a) τ) ↔
      ∀ a, OnSupport (horizontalRow k 0) (peakProjection R a) τ := by
  rw [h.table_projection hk hp,h.terminal_projection hk hp]
  constructor
  · rintro ⟨W,hW,he,ht⟩
    have hj : W.Eventually fun q => q.1 ∈ H :=
      W.eventually_mono (he 0) fun _ hq => hr _ hq.1
    have hd : HeightDiverges W Prod.snd :=
      fun a => W.eventually_mono (he a) fun _ hq => hq.2
    exact ⟨_,hW.pushforward Prod.fst,fun a => W.eventually_mono (he a)
      (fun q hq => ⟨q.2,hq.2,hq.1⟩),
      (h.marginal hk hp hw (rowArray_progressive hk hp) hW.1 hj hd).mp ht⟩
  rintro ⟨U,hu,he,ht⟩
  obtain ⟨W,hW,hc,heq,hd⟩ := lift_peak_support hu (R := R) he
  have hj : W.Eventually fun q => q.1 ∈ H := W.eventually_mono hc hr
  refine ⟨W,hW,fun a => W.eventually_and hc (hd a),
    (h.marginal hk hp hw (rowArray_progressive hk hp) hW.1 hj hd).mpr ?_⟩
  rwa [heq]

theorem PeakGeneratorGrid.split_boundary (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hr : ∀ q ∈ R, q.1 ∈ H) :
    OnSupport (peakTable k p) R τ ↔
      (∃ n, OnSupport (pairedRow k (fun _ => p n)) {j | (j,n) ∈ R} τ) ∨
      ∀ a, OnSupport (peakTable k p) (peakTail R a) τ := by
  rw [h.boundary hk hp hw hr,h.terminal_projection hk hp]
  exact h.mixed_spectrum hk hp hw hr

end InfinitaryCombinatorics.PCF
