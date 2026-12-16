import InfinitaryCombinatorics.PCF.PeakMixedSpectra

/-!
# The exact spectrum of a cofinal peak rectangle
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
/-- Arbitrary subfamilies of stations and arbitrary cofinal peak sets.
No boundedness or cofinality assumption on the set of stations is needed. -/
theorem PeakGeneratorGrid.rectangle_spectrum (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hX : X ⊆ H) (hZ : IsCofinal Z) :
    OnSupport (peakTable k p) (X ×ˢ Z) τ ↔
      (∃ n ∈ Z, OnSupport (pairedRow k (fun _ => p n)) X τ) ∨
        OnSupport (horizontalRow k 0) X τ := by
  rw [h.mixed_spectrum hk hp hw (R := X ×ˢ Z) (fun _ hq => hX hq.1)]
  constructor
  · rintro (⟨n,U,hu,hn,ht⟩ | ⟨U,hu,he,ht⟩)
    · have hx : U.Eventually fun j => j ∈ X ∧ n ∈ Z :=
        (hu.small_or_compl_small _).resolve_left hn
      have hz : n ∈ Z := Classical.byContradiction fun hz =>
        hu.1.not_eventually_of_forall_not (fun _ h => hz h.2) hx
      exact Or.inl ⟨n,hz,U,hu,fun hs => hn (U.subset_small hs (fun _ h => h.1)),ht⟩
    right
    refine ⟨U,hu,fun hs => (hu.small_iff_not_eventually _).mp hs ?_,ht⟩
    exact U.eventually_mono (he 0) fun _ ⟨_,_,hx⟩ => hx.1
  rintro (⟨n,hz,U,hu,hn,ht⟩ | ⟨U,hu,hn,ht⟩)
  · exact Or.inl ⟨n,U,hu,fun hs => hn (U.subset_small hs fun _ hi => ⟨hi,hz⟩),ht⟩
  refine Or.inr ⟨U,hu,fun a => ?_,ht⟩
  obtain ⟨n,hz,ha⟩ := hZ (a+1)
  exact U.eventually_mono ((hu.small_or_compl_small _).resolve_left hn)
    fun _ hj => ⟨n,ha,hj,hz⟩

end InfinitaryCombinatorics.PCF
