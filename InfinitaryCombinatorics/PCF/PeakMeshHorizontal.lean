import InfinitaryCombinatorics.PCF.PeakMeshReadout

/-!
# Horizontal and divergent graph readouts, including all gaps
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
/-- On a fixed row, the exact horizontal value persists across every
admissible interpolation and every cofinal thinning of the ambient cut.
Here X is not required to lie in H. -/
theorem PeakReadings.mesh_column (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hz : PeakMesh k G H p z) (hX : i ∈ StrictLimitPoints X) (n : ℕ) :
    HasTrueCofinality (frame (fun j => rowArray k (z j n))
      (cutWindow (X ∩ Iio i) i hX.1)) (length (finStep (k (x n)) (p n+1))) := by
  obtain ⟨U,hU⟩ := prefix_cut_exists hX
  apply h.grid.system.sandwich_readout (rowArray_regular hk)
    (rowArray_progressive hk hp) (point_size hk hp)
    (cutWindow.positive hU hU.sites) (fun j => z j n)
  · exact ⟨hX.1.choose,hX.1.choose_spec,fun j hj _ hn => hn (h.cap hk hp (hz j n) hj.2)⟩
  intro ν hv
  obtain ⟨t,_,hti,ht⟩ := h.exclude_fixed hk hp hv
  exact ⟨t,hti,fun j _ htj hn => hn (ht j htj _ (hz j n))⟩

/-- The graph may use a site-dependent row and level. No separate
hypothesis ruling out a bad divergent graph is needed. -/
theorem PeakReadings.mesh_graph (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hz : PeakMesh k G H p z) (hX : i ∈ StrictLimitPoints X)
    (d : Point δ → ℕ)
    (hd : ∀ a, ∃ t < i, ∀ j ∈ X, t < j → j < i → a ≤ d j) :
    HasTrueCofinality (frame (fun j => rowArray k (z j (d j)))
      (cutWindow (X ∩ Iio i) i hX.1)) (length τ) := by
  obtain ⟨U,hU⟩ := prefix_cut_exists hX
  apply h.traversal hk hp hw (cutWindow.positive hU hU.sites)
    (point_size hk hp) id d (fun j => z j (d j))
  · exact ⟨hX.1.choose,hX.1.choose_spec,fun j hj _ hn => hn ⟨hj.2,hz j _⟩⟩
  · exact fun t ht => ⟨t,ht,fun j _ htj hn => hn htj⟩
  intro a
  obtain ⟨t,ht,ha⟩ := hd a
  exact ⟨t,ht,fun j hj htj hn => hn (ha j hj.1 htj hj.2)⟩

end InfinitaryCombinatorics.PCF
