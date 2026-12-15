import InfinitaryCombinatorics.PCF.PeakOrthogonalSlices

/-!
# No ambient terminal label or even mixed high input can realize the same low value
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
/-- Terminal membership at a late point would force all of its
sufficiently high finite entries back into this same cap. -/
theorem PeakSeparation.not_terminal (hs : PeakSeparation k G C H p t)
    (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hl : l ∈ H) (hj : j ∈ C) (ht : t < j) (n : ℕ) :
    (j,0) ∉ G (finStep (k l) (p n+1)) := by
  intro hmem
  obtain ⟨d,hd⟩ := omegaStep_tail (r := fun m => (j,m+1)) (hk j)
    (rowArray_regular hk) (rowArray_progressive hk hp) (hw j) (fun _ => rfl)
      (h.system.generates _)
  exact hs j hj ht l hl n (max d (p n+1)) ((Nat.lt_succ_self _).trans_le (le_max_right _ _))
    (h.system.transitive _ (j,0) hmem (hd _ (le_max_left _ _)))

theorem PeakSeparation.disjoint_terminal (hs : PeakSeparation k G C H p t)
    (h : PeakGeneratorGrid k μ G H p)
    (hd : δ.IsRegular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hg : StrictMono k) (hv : ν < μ)
    (ho : OnSupport (pairedRow k (fun _ => p n)) H ν) :
    ¬ OnSupport (horizontalRow k 0) (C ∩ Ioi t) ν := by
  obtain ⟨l,hl,he⟩ := h.low_contained hd hk hp hg hv ho
  rintro ⟨U,hu,hn,ht⟩
  have ha := U.eventually_and ((hu.small_or_compl_small _).resolve_left hn)
    (terminal_generator_large hk hp h.system hu ht)
  exact hu.1.not_eventually_of_forall_not
    (fun _ hj => hs.not_terminal h hk hp hw hl hj.1.1 hj.1.2 n (he hj.2)) ha

/-- The low spectrum of a peak excludes even a mixture of late
terminal *and* arbitrary higher finite inputs at once. -/
theorem PeakSeparation.mixed (hs : PeakSeparation k G C H p t)
    (h : PeakGeneratorGrid k μ G H p)
    (hd : δ.IsRegular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hg : StrictMono k) (hv : ν < μ)
    (ho : OnSupport (pairedRow k (fun _ => p n)) H ν) :
    ¬ OnSupport (rowArray k) {q | q.1 ∈ C ∧ t < q.1 ∧ (q.2 = 0 ∨ p n+1 < q.2)} ν := by
  obtain ⟨l,hl,he⟩ := h.low_contained hd hk hp hg hv ho
  rintro ⟨W,hw',hn,ht⟩
  apply ultra_generator (rowArray_regular hk) (rowArray_progressive hk hp)
    (h.system.generates _) hw' ht
  refine W.subset_small ((hw'.small_or_compl_small _).resolve_left hn) ?_
  rintro ⟨j,m⟩ hy ⟨hj,hjt,hm⟩
  rcases hm with hm|hm
  · change m = 0 at hm
    subst m
    exact hs.not_terminal h hk hp hw hl hj hjt n (he hy)
  exact hs.above (n := n) (y := (j,m)) hl ⟨hj,hjt,hm⟩ (he hy)

end InfinitaryCombinatorics.PCF
