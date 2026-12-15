import InfinitaryCombinatorics.PCF.UniformPeakAvoidance

/-!
# Genuine joint cofinality on arbitrary dependent traversals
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
/-- Any joint law tending left-to-right to the cut and up the height
axis is enough. The selection need not factor through the pair of
projections. In particular the law need not be any iterated product. -/
theorem PeakReadings.traversal (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    {I : Type u} {K : Ideal I} (hK : K.IsProper)
    (hs : ∀ y, #I < rowArray k y)
    (s : I → Point δ) (d : I → ℕ) (w : I → Point δ × ℕ)
    (he : K.Eventually fun l => s l < i ∧ PeakBetween k G H p (s l) (d l) (w l))
    (hf : ∀ t, t < i → K.Eventually fun l => t < s l)
    (hg : ∀ a, K.Eventually fun l => a ≤ d l) :
    HasTrueCofinality (frame (rowArray k ∘ w) K) (length τ) := by
  apply h.grid.system.sandwich_readout (rowArray_regular hk)
    (rowArray_progressive hk hp) hs hK w
  · exact K.eventually_mono he (fun _ hl => h.terminal_cap hk hp hl.2 hl.1)
  intro ν hv
  obtain ⟨t,_,hti,a,ha⟩ := h.exclude_rectangle hk hp hw hv
  exact K.eventually_mono (K.eventually_and he (K.eventually_and (hf t hti) (hg a)))
    (fun l hl => ha _ hl.2.1 _ hl.2.2 _ hl.1.2)

theorem PeakReadings.point_size (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (q : Point δ × ℕ) : #(Point δ) < rowArray k q :=
  (mk_le_of_injective (f := fun j : Point δ => (j,(0 : ℕ)))
    (fun _ _ he => congrArg Prod.fst he)).trans_lt (rowArray_progressive hk hp q)

end InfinitaryCombinatorics.PCF
