import InfinitaryCombinatorics.PCF.ObserverCellCut

/-!
# A persistent finite partition independent of the external cut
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
/-- The cells themselves do not depend on a cut, a law, or a further
refinement. The persistence statement is for each cofinal subset,
not a common club for arbitrarily many subsets. -/
theorem ObserverAtlas.partition (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k) :
    ∃ t M, IsClub M ∧ PcfProject.Stationary (H ∩ M) ∧
      ∀ n > d, (observedHeights k G E S n).Finite ∧
        (∀ j ∈ terminalFloor k G E n, t < j →
          ∃! m, m ∈ observedHeights k G E S n ∧ j ∈ observerCell k G E S H n m) ∧
        ∀ m ∈ observedHeights k G E S n, IsCofinal (observerCell k G E S H n m) ∧
          (∀ Y ⊆ observerCell k G E S H n m, IsCofinal Y → ObservedPeak k S Y n m) ∧
          (∀ l ∈ H ∩ M, CellMaximum k (observerCell k G E S H n m) n l
            (finStep (k l) (m+1))) ∧
          ∀ t' i τ, ObserverCut k μ G E S H d t' i τ → i ∈ M →
            ∀ U, CutLaw (H ∩ M) i U → ∀ ν,
              HasTrueCofinality (frame (pairedRow k (fun _ => m)) U) (length ν) →
              CellMaximum k (observerCell k G E S H n m) n i ν := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  obtain ⟨M,hM,hm⟩ := gatesBelow_club k G H hd hu
  obtain ⟨t,ht⟩ := h.cover_cells
  refine ⟨t,M,hM,stationary_inter_isClub hcf h.stationary hM,?_⟩
  intro n hn
  refine ⟨h.finite n hn,?_,?_⟩
  · intro j hj htj
    obtain ⟨m,hp',hj'⟩ := ht n hn j hj htj
    exact ⟨m,⟨hp',hj'⟩,fun _ hh => observerCell_unique hh.1 hp' hh.2 hj'⟩
  intro m hm'
  exact ⟨h.cell_cofinal hd hu hk hp hn hm',
    fun _ hy hY => h.persistent hd hu hk hp hg hc hn hm' hy hY,
    fun l hl => h.cell_maximum hk hp hn hm' hl.1 (hm l hl.2),
    fun _ _ _ hx hi _ hU _ hv => hx.cell_maximum hk hp hn hm' hm hi hU hv⟩

end InfinitaryCombinatorics.PCF
