import InfinitaryCombinatorics.PCF.PeakOrderBands

/-!
# Interpolate a whole column by genuine receiver addresses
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
/-- An external address is itself in the same generator interval,
even when it lies strictly to the right of the index it reads. -/
theorem PeakReadings.between (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (n : ℕ) : PeakBetween k G H p i n (x n,p n+1) := by
  obtain ⟨U,hU⟩ := prefix_cut_exists h.limit
  refine ⟨fun _ ht hti => h.grid.cover hk hp hU n (h.row _ _ hU) ht hti,?_⟩
  intro t ht hit
  have hv := hU.ultra.pushforward (fun j => (j,p n+1))
  have ha : U.Eventually fun j => (j,p n+1) ∈ G (finStep (k t) (p n+1)) :=
    U.eventually_mono hU.sites (fun j hj =>
      h.grid.nested t ht j hj.1 (lt_trans hj.2 hit) n)
  apply ((h.grid.system.closed _).subset : pcfClosure (rowArray k)
    (G (finStep (k t) (p n+1))) ⊆ _)
  exact ⟨_,hv,fun hn => (hv.small_iff_not_eventually _).mp hn ha,
    (raw_height_iff hk hp hU.ultra (fun _ => p n) _).mpr (h.row n _ hU)⟩

def PeakMesh (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (H : Set (Point δ)) (p : ℕ → ℕ) (z : Point δ → ℕ → Point δ × ℕ) : Prop :=
  ∀ j n, PeakBetween k G H p j n (z j n)

/-- A mesh can retain each original station and independently insert
the actual chosen receiver sequence on every external limit. -/
theorem PeakGeneratorGrid.fill (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (a : Point δ → ℕ → Point δ)
    (ha : ∀ j ∈ StrictLimitPoints H, j ∉ H → ∃ ν, PeakReadings k μ G H p j ν (a j)) :
    ∃ z, PeakMesh k G H p z ∧
      (∀ j ∈ H, ∀ n, z j n = (j,p n+1)) ∧
      (∀ j ∈ StrictLimitPoints H, j ∉ H → ∀ n, z j n = (a j n,p n+1)) := by
  classical
  choose y hy using h.between_exists hk hp
  let z := fun j n => if j ∈ H then (j,p n+1) else
    if j ∈ StrictLimitPoints H then (a j n,p n+1) else y j n
  refine ⟨z,?_,fun j hj n => by simp only [z,if_pos hj],
    fun j hj hj' n => by simp only [z,if_neg hj',if_pos hj]⟩
  intro j n
  by_cases hj : j ∈ H
  · simpa only [z,if_pos hj] using h.raw_between hj n
  by_cases ht : j ∈ StrictLimitPoints H
  · obtain ⟨_,he⟩ := ha j ht hj
    simpa only [z,if_neg hj,if_pos ht] using he.between hk hp n
  simpa only [z,if_neg hj,if_neg ht] using hy j n

end InfinitaryCombinatorics.PCF
