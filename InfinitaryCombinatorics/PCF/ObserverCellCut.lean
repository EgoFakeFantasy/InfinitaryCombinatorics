import InfinitaryCombinatorics.PCF.ObserverCellPersistence

/-!
# At external cuts every individual response is a genuine maximum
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
/-- This is for each individual colour, not just the one maximizing
the external value. No monotonicity of external responses is used. -/
theorem ObserverCut.cell_maximum (h : ObserverCut k μ G E S H d t i τ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hn : d < n) (hm : m ∈ observedHeights k G E S n)
    (hM : ∀ l ∈ M, GatesBelow k G H l) (hi : i ∈ M)
    (hU : CutLaw (H ∩ M) i U)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => m)) U) (length ν)) :
    CellMaximum k (observerCell k G E S H n m) n i ν := by
  have he (l) (hl : l ∈ H ∩ M) := h.atlas.colour_at hk hp hn hm hl.1 (hM l hl.2)
  refine ⟨hU.substitute_height hk hp he ht,?_⟩
  rintro ξ ⟨J,hJ,hns,hξ⟩
  have hj : J.Eventually (observerCell k G E S H n m ∩ Iio i : Set (Point δ)) :=
    (hJ.small_or_compl_small _).resolve_left hns
  refine pairedRow_le_of_generator hk hp h.atlas.observer.system hJ hξ (J.eventually_mono hj ?_)
  intro j hj'
  obtain ⟨l,hl,hli,hmem⟩ := hM i hi n m j hj'.2 hj'.1.2.1
  exact h.absorb hk hp hn hm (hU.enlarge inter_subset_left) ht hl hli hmem

end InfinitaryCombinatorics.PCF
