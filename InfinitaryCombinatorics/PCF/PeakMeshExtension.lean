import InfinitaryCombinatorics.PCF.PeakMeshHorizontal

/-!
# One uniterated tail ideal for the entire interpolated mesh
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
/-- Independent tails suffice: one lower station and one fixed natural
height, not a height depending on the station. The product lives on
the actual array over X, not a two-stage surrogate for its spectrum. -/
theorem PeakReadings.mesh_rectangle (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hz : PeakMesh k G H p z) (hX : i ∈ StrictLimitPoints X) :
    HasTrueCofinality (frame (fun q : Point δ × ℕ => rowArray k (z q.1 q.2))
      (rowRectangle (cutWindow (X ∩ Iio i) i hX.1))) (length τ) := by
  obtain ⟨U,hU⟩ := prefix_cut_exists hX
  apply h.traversal hk hp hw (rowRectangle.proper (cutWindow.positive hU hU.sites))
    (rowArray_progressive hk hp) Prod.fst Prod.snd (fun q => z q.1 q.2)
  · refine ⟨0,hX.1.choose,hX.1.choose_spec,?_⟩
    exact fun j hj _ hn => hn (fun n _ hf => hf ⟨hj.2,hz j n⟩)
  · exact fun t ht => ⟨0,t,ht,fun _ _ htj hn => hn (fun _ _ hf => hf htj)⟩
  exact fun a => ⟨a,hX.1.choose,hX.1.choose_spec,
    fun _ _ _ hn => hn (fun _ hm hf => hf hm.le)⟩

end InfinitaryCombinatorics.PCF
