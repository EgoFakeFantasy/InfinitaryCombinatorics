import InfinitaryCombinatorics.PCF.PeakTerminalSeparation

/-!
# Peak colours separate even when the two external cuts differ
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
theorem PeakReadings.onsupport (h : PeakReadings k μ G H p i τ x) (n : ℕ) :
    OnSupport (pairedRow k (fun _ => p n)) H (finStep (k (x n)) (p n+1)) := by
  obtain ⟨U,hU⟩ := prefix_cut_exists h.limit
  exact ⟨U,hU.ultra,fun hn => (hU.ultra.small_iff_not_eventually _).mp hn
    (U.eventually_mono hU.sites fun _ hj => hj.1),h.row n U hU⟩

/-- Distinct numerical levels give distinct labels globally, including
at different external reading cuts. The sequence p itself need not be
injective. The larger level has to be read beyond the one common bound. -/
theorem PeakSeparation.distinct_readings (hs : PeakSeparation k G C H p t)
    (hd : δ.IsRegular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hHC : H ⊆ C)
    (h : PeakReadings k μ G H p i τ x)
    (h' : PeakReadings k μ G H p j ν a)
    (hj : t < j) (hm : p n < p m) :
    finStep (k (x n)) (p n+1) ≠ finStep (k (a m)) (p m+1) := by
  obtain ⟨l,hl,he⟩ := h.grid.low_contained hd hk hp hg
    ((h.le hk hp n).trans_lt h.below) (h.onsupport n)
  obtain ⟨s,hS,hts,hsj⟩ := h'.limit.2 t hj
  obtain ⟨U,hU⟩ := prefix_cut_exists h'.limit
  intro hEq
  rw [hEq] at he
  exact hs s (hHC hS) hts l hl n _ hm (he (h'.grid.cover hk hp hU m (h'.row m U hU) hS hsj))

end InfinitaryCombinatorics.PCF
