import InfinitaryCombinatorics.PCF.ObserverCellMaximum

/-!
# Every cofinal refinement of a cell has the same response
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
  {L' M : Set (Point δ)} {w : ℕ → Cardinal.{u}}
  {q r₀ : ℕ} {B B' : Set (Point δ)}
/-- The club witnessing persistence may depend on the actual
refinement. Nothing is assumed about its cardinality of choices. -/
theorem ObserverAtlas.persistent (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hn : d < n) (hm : m ∈ observedHeights k G E S n)
    (hy : Y ⊆ observerCell k G E S H n m) (hY : IsCofinal Y) :
    ObservedPeak k S Y n m := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  obtain ⟨M,hM,hg'⟩ := gatesBelow_club k G H hd hu
  have hs : Y ⊆ terminalFloor k G E n := fun _ hj => (hy hj).1
  obtain ⟨q,hq⟩ := ((h.source n hn).restrict hs).peak hd hu hk hp hg hc hY
  have hmem : q ∈ observedHeights k G E S n := ⟨Y,hs,hY,hq⟩
  obtain ⟨L,hL,hpeak⟩ := hq.2
  obtain ⟨i,hi,hiM,hiL⟩ := stationary_meets_club h.stationary (hM.inter hcf hL)
  have he := h.detect hk hp hn hm hmem hi (hg' i hiM)
    ((hpeak i ⟨h.sub hi,hiL⟩).1.mono hy)
  exact he.symm ▸ hq

end InfinitaryCombinatorics.PCF
