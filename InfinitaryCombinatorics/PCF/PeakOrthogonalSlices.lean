import InfinitaryCombinatorics.PCF.PeakBandSeparation

/-!
# Exclude entire higher-row spectra, not just coordinates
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
/-- The upper test can mix arbitrarily many source stations and any
number of heights strictly above p(n). It need not be a graph. -/
def pureAbove (C : Set (Point δ)) (t : Point δ) (d : ℕ) : Set (Point δ × ℕ) :=
  {q | q.1 ∈ C ∧ t < q.1 ∧ d + 1 < q.2}

theorem PeakSeparation.above (hs : PeakSeparation k G C H p t)
    (hl : l ∈ H) (hy : y ∈ pureAbove C t (p n)) :
    y ∉ G (finStep (k l) (p n+1)) := by
  rcases y with ⟨j,_|m⟩
  · exact False.elim ((Nat.not_lt_zero _) hy.2.2)
  exact hs j hy.1 hy.2.1 l hl n m (Nat.lt_of_succ_lt_succ hy.2.2)

theorem PeakSeparation.disjoint_spectrum (hs : PeakSeparation k G C H p t)
    (h : PeakGeneratorGrid k μ G H p)
    (hd : δ.IsRegular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hv : ν < μ)
    (ho : OnSupport (pairedRow k (fun _ => p n)) H ν) :
    ¬ OnSupport (rowArray k) (pureAbove C t (p n)) ν := by
  obtain ⟨l,hl,he⟩ := h.low_contained hd hk hp hg hv ho
  rintro ⟨W,hw,hn,ht⟩
  apply ultra_generator (rowArray_regular hk) (rowArray_progressive hk hp)
    (h.system.generates _) hw ht
  exact W.subset_small ((hw.small_or_compl_small _).resolve_left hn)
    (fun _ hy hy' => hs.above hl hy' (he hy))

end InfinitaryCombinatorics.PCF
