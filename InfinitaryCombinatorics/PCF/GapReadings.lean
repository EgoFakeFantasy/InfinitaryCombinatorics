import InfinitaryCombinatorics.PCF.OrderedAnchor
import InfinitaryCombinatorics.PCF.ClubRepresentation
import InfinitaryCombinatorics.PCF.RowCut

/-!
# The actual inner cardinal table on the disjoint right gaps
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C S E : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}
  {V : Point δ → Ideal (Point δ)} {q y : Point δ → Point δ}
  {r : Point δ → ℕ} {i j : Point δ}
  {L : ℕ → Point δ → Cardinal.{u}} {g : ℕ → Point δ → Point δ}
  {T : Set (Point δ)} {e f : ℕ → Point δ}
  {n a R : ℕ} {c b z : ℕ → Cardinal.{u}} {t : Point δ}

/-- L n j is the true reading, on V j, of the original row n.
No modification is made above the ambient cutoff. -/
structure GapReadings (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E : Set (Point δ))
    (y : Point δ → Point δ) (V : Point δ → Ideal (Point δ))
    (L : ℕ → Point δ → Cardinal.{u}) : Prop where
  size : ∀ n j, (L n j).IsRegular ∧ #(Point δ) < L n j
  value : ∀ n j, HasTrueCofinality (frame (horizontalRow k n) (V j)) (length (L n j))
  above : ∀ n j, j ∈ E → k (y j) < L n j
  hit : ∀ n j, j ∈ E → L n j < μ → (j,n) ∈ G (L n j)

theorem OrderedGap.readings (w : OrderedGap k μ G C E d y q V)
    (ha : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hG : JechSystem (rowArray k) G) :
    ∃ L, GapReadings k μ G E y V L := by
  have hr (n j) : (horizontalRow k n j).IsRegular := rowArray_regular ha (j,n)
  choose L hL ht using fun n j => ultra_tcf_indexed (hr n) (w.ultra j)
  refine ⟨L,?_,ht,?_,?_⟩
  · intro n j
    have h : OnSupport (horizontalRow k n) univ (L n j) :=
      ⟨V j,w.ultra j,(w.ultra j).1,ht n j⟩
    obtain ⟨l,_,hl⟩ := h.lower (hr n)
    exact ⟨hL n j,((hp l).trans (base_lt_horizontalRow k n l)).trans_le hl⟩
  · intro n j hj
    have hu := (w.active _ hj).1
    have hi := isSuccLimit_of_mem_strictLimitPoints_univ
      (strictLimitPoints_mono (subset_univ C) hu.strict_limit)
    exact hu.lower hc hg hi (w.trace.singular _ (w.owners (w.next j).1))
      (hr n) (base_lt_horizontalRow _ _) (ht n j)
  intro n j hj hlow
  have hi (p : Point δ × ℕ) : #(Point δ) < rowArray k p :=
    (hp p.1).trans (base_lt_horizontalRow k p.2 p.1)
  exact w.lift_test ha hw hG hj hlow n
    ((hG.readout_iff (rowArray_regular ha) (rowArray_progressive ha hp)
      hi (w.ultra j).1 (fun l => (l,n))).mp (ht n j)).1

end InfinitaryCombinatorics.PCF
