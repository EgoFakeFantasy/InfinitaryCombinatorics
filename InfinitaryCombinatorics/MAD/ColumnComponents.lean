import InfinitaryCombinatorics.MAD.ColumnLayers
import InfinitaryCombinatorics.MAD.TraceObstruction
import InfinitaryCombinatorics.MAD.TriangleIdeal
import InfinitaryCombinatorics.Filters.Constructions

/-!
# Components of the triangular ideal

The column components consist of sets almost contained in a single
column. A layer component is orthogonal to the complement of its bound
and to each earlier bound. This defines the ideals even for uncountable
initial segments. Countability enters only in the chain representation.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal

variable {X : Type} [LinearOrder X]

def columnComponents (f : X → ℕ → ℕ) : ℕ ⊕ X → SetIdeal ℕ
  | .inl j => chainPIdeal (fun _ => encodedColumn j)
  | .inr i => (generatedIdeal
      (insert (columnBound (f i))ᶜ ((fun j => columnBound (f j)) '' Iio i))).orthogonal

private theorem layer_iff (f : X → ℕ → ℕ) (i : X) (s : Set ℕ) :
    (columnComponents f (.inr i)).Small (· ∈ s) ↔
      FollowsLayer (fun j => columnBound (f j)) i s := by
  let D (j : X) := columnBound (f j)
  refine (orthogonal_generated_iff (A := insert (D i)ᶜ (D '' Iio i)) (t := s)).trans ?_
  constructor
  · intro h
    refine ⟨h _ (mem_insert _ _),fun j lt => ?_⟩
    exact h (D j) (mem_insert_of_mem _ (mem_image_of_mem D lt))
  · intro h a ma
    rcases mem_insert_iff.mp ma with rfl | ⟨j,lt,rfl⟩
    · exact h.1
    exact h.2 j lt

theorem columnComponents_small (f : X → ℕ → ℕ) (a : ℕ ⊕ X) (s : Set ℕ) :
    (columnComponents f a).Small (· ∈ s) ↔
      match a with
      | .inl j => AlmostSubset s (encodedColumn j)
      | .inr i => FollowsColumnLayer f i s := by
  cases a with
  | inl j =>
    change (∀ _ : ℕ, AlmostSubset s (encodedColumn j)) ↔ AlmostSubset s (encodedColumn j)
    exact ⟨fun h => h 0,fun h _ => h⟩
  | inr i =>
    refine (layer_iff f i s).trans ⟨fun h => ⟨?_,h⟩,fun h => h.2⟩
    refine (chainPIdeal_small _ _).mpr fun n => h.1.trans ?_
    exact (chainPIdeal_small _ _).mp (columnBound_small (f i)) n

private theorem column_out {x j : ℕ} (m : x ∈ encodedColumn j) :
    x ∉ Triangular.A (j+1) :=
  fun h => Nat.not_succ_le_self j ((show j+1 ≤ x.unpair.2 from h).trans_eq m)

private theorem column_inter_tail {j : ℕ} {s t : Set ℕ}
    (hs : AlmostSubset s (encodedColumn j))
    (ht : (chainPIdeal Triangular.A).Small (· ∈ t)) : (s ∩ t).Finite := by
  apply (hs.union ((chainPIdeal_small _ _).mp ht (j+1))).subset
  rintro x ⟨hx,hy⟩
  by_cases m : x ∈ encodedColumn j
  · exact Or.inr ⟨hy,column_out m⟩
  exact Or.inl ⟨hx,m⟩

theorem columnComponents_orthogonal (f : X → ℕ → ℕ) :
    OrthogonalIdeals (columnComponents f) := by
  intro a b ne s hs t ht
  cases a <;> cases b <;> rw [columnComponents_small] at hs ht
  · rename_i i j
    apply (hs.union ht).subset
    rintro x ⟨hx,hy⟩
    by_cases m : x ∈ encodedColumn i
    · refine Or.inr ⟨hy,fun m' => ne (congrArg Sum.inl ?_)⟩
      exact (show x.unpair.2 = i from m).symm.trans m'
    exact Or.inl ⟨hx,m⟩
  · exact column_inter_tail hs ht.1
  · rw [inter_comm]
    exact column_inter_tail ht hs.1
  · exact hs.2.inter_finite ht.2 (fun eq => ne (congrArg Sum.inr eq))

theorem columnComponents_chains (f : X → ℕ → ℕ) (count : ∀ i : X, (Iio i).Countable) :
    ∃ A : ℕ ⊕ X → ℕ → Set ℕ, (∀ i, Antitone (A i)) ∧
      ∀ i, columnComponents f i = chainPIdeal (A i) := by
  choose B dec test using fun i => followsLayer_chain (fun j => columnBound (f j)) i (count i)
  refine ⟨Sum.elim (fun j _ => encodedColumn j) B,?_,?_⟩
  · rintro (j | i)
    · exact fun _ _ _ => Subset.rfl
    exact dec i
  rintro (j | i)
  · rfl
  apply PcfProject.Ideal.ext
  intro p
  exact (layer_iff f i {x | p x}).trans (test i _)

theorem columnComponents_le_W (f : X → ℕ → ℕ) (i : ℕ ⊕ X) :
    PcfProject.Ideal.Le (columnComponents f i) Triangular.W := by
  intro q h
  let s := {x | q x}
  change Triangular.W.Small (· ∈ s)
  have hs := (columnComponents_small f i s).mp h
  cases i with
  | inl j =>
    have small : Triangular.W.Small (· ∈ (Triangular.A (j+1))ᶜ) :=
      le_generatedMod _ _ _ (Triangular.compl_small (j+1))
    apply Triangular.W.subset_small (Triangular.W.union_small small
      (Triangular.admissible_W.finite_small hs))
    intro x hx
    by_cases m : x ∈ encodedColumn j
    · exact Or.inl (column_out m)
    exact Or.inr ⟨hx,m⟩
  | inr i =>
    unfold Triangular.W
    apply generatedMod_mem
    exact hs.1

end InfinitaryCombinatorics.MADTheory
