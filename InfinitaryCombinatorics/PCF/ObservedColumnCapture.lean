import InfinitaryCombinatorics.PCF.ObservedPeakSchedule

/-!
# Coverage of the input by the finite response palette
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
  {Y : Set (Point δ)} {F : Set ℕ} {s : ℕ → ℕ}
/-- The capturing observer must lie *strictly after* the given source.
The height belongs to the finite set picked before testing any source. -/
def CapturedByPeak (k : Point δ → Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (H : Set (Point δ))
    (F : Set ℕ) (n : ℕ) (j : Point δ) :=
  ∃ m ∈ F, ∃ i ∈ H, j < i ∧ (j,n+1) ∈ G (finStep (k i) (m+1))

/-- This works even after *any* club restriction of the observers.
If cofinally many inputs avoid every allowed height, use those inputs
themselves to define another maximum. -/
theorem ObservedColumn.capture (h : ObservedColumn k μ G S X d n)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k) (he : IsClub E) :
    ∃ t, ∀ j ∈ X, t < j → CapturedByPeak k G (S ∩ E) (observedPalette k S X n) n j := by
  let Y := {j ∈ X | ¬ CapturedByPeak k G (S ∩ E) (observedPalette k S X n) n j}
  have hcf : Order.cof (Point δ) ≠ ℵ₀ :=
    ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
  have hn : ¬ IsCofinal Y := by
    intro hy
    have hs : Y ⊆ X := fun _ hj => hj.1
    obtain ⟨m,hmax⟩ := (h.restrict hs).peak hd hu hk hp hg hc hy
    have hm : m ∈ observedPalette k S X n := ⟨Y,hs,hy,hmax⟩
    obtain ⟨D,hD,hp'⟩ := hmax.2
    obtain ⟨i,hi,hiE,hiD⟩ := stationary_meets_club h.observer.plateau.stationary
      (he.inter hcf hD)
    obtain ⟨U,hU,ht⟩ := (hp' i ⟨hi,hiD⟩).1
    have ha := U.eventually_and hU.sites (pairedRow_generator hk hp h.observer.system hU.ultra ht)
    exact hU.ultra.1.not_eventually_of_forall_not
      (fun _ hj => hj.1.1.2 ⟨m,hm,i,⟨hi,hiE⟩,hj.1.2,hj.2⟩) ha
  obtain ⟨t,ht⟩ := BddAbove.of_not_isCofinal hn
  exact ⟨t,fun j hj htl => Classical.byContradiction
    fun hf => htl.not_ge (ht (show j ∈ Y from ⟨hj,hf⟩))⟩

end InfinitaryCombinatorics.PCF
