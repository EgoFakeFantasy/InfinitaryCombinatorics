import InfinitaryCombinatorics.PCF.FixedRowRectangle
import InfinitaryCombinatorics.PCF.RowRectangle

/-!
# Order intervals for actual coordinates between the pure-row generators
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
/-- Both comparisons refer to the original smooth generators.
No inequality of bare regular cardinals is used as a substitute. -/
structure PeakBetween (k : Point δ → Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (H : Set (Point δ)) (p : ℕ → ℕ)
    (j : Point δ) (n : ℕ) (y : Point δ × ℕ) : Prop where
  lower : ∀ t ∈ H, t < j → (t,p n+1) ∈ G (rowArray k y)
  upper : ∀ t ∈ H, j < t → y ∈ G (finStep (k t) (p n+1))

theorem PeakGeneratorGrid.raw_between (h : PeakGeneratorGrid k μ G H p)
    (hj : j ∈ H) (n : ℕ) : PeakBetween k G H p j n (j,p n+1) :=
  ⟨fun t ht htj => h.nested j hj t ht htj n,
   fun t ht hjt => h.nested t ht j hj hjt n⟩

/-- There are no unfillable gaps. A ceiling gives one admissible
choice even at a point which is neither retained nor a limit. -/
theorem PeakGeneratorGrid.between_exists (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (j : Point δ) (n : ℕ) : ∃ y, PeakBetween k G H p j n y := by
  have hn : (H ∩ Ici j).Nonempty := stationary_isCofinal h.stationary j
  let s := wellFounded_lt.min (H ∩ Ici j) hn
  have hs : s ∈ H ∩ Ici j := wellFounded_lt.min_mem _ _
  refine ⟨(s,p n+1),fun t ht htj => h.nested _ hs.1 t ht (htj.trans_le hs.2) n,?_⟩
  intro t ht hjt
  have hst : s ≤ t := wellFounded_lt.min_le (show t ∈ H ∩ Ici j from ⟨ht,hjt.le⟩)
  rcases hst.eq_or_lt with he|hl
  · subst t
    exact (h.system.generates _).fiber (rowArray_regular hk) (rowArray_progressive hk hp) rfl
  exact h.nested t ht s hs.1 hl n

end InfinitaryCombinatorics.PCF
