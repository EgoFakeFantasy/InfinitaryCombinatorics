import InfinitaryCombinatorics.MAD.VietorisTrace
import InfinitaryCombinatorics.MAD.Extension

/-!
# Why exact upper containment does not test Vietoris accumulation

For the upper-set quantifier printed in Lemma 2.2(2) of arXiv:2004.08760v1,
p. 3, the distinction between ⊆ and ⊆* matters. The proof there takes the
trace of an arbitrary open neighbourhood, hence needs ⊆*. Here the block
at n is column n up to the diagonal. Every fixed row is eventually hit.
Deleting just its diagonal point from each row destroys all upper hits.
-/

namespace InfinitaryCombinatorics.TBE.PsiSpace
open Set Topology Filter

private def row (i : ℕ) : Set ℕ := range (Nat.pair i)

private theorem rows_ad : R0.AlmostDisjoint (range row) := by
  refine ⟨infinite_range_of_injective ?_,?_,?_⟩
  · intro i j h
    obtain ⟨k,hk⟩ := (h ▸ (mem_range_self 0 : Nat.pair i 0 ∈ row i) : Nat.pair i 0 ∈ row j)
    exact (Nat.pair_eq_pair.mp hk).1.symm
  · rintro _ ⟨i,rfl⟩
    exact infinite_range_of_injective fun _ _ h => (Nat.pair_eq_pair.mp h).2
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hij
    apply finite_empty.subset
    rintro _ ⟨⟨m,rfl⟩,⟨n,he⟩⟩
    exact (hij (congrArg row (Nat.pair_eq_pair.mp he).1.symm)).elim

private def triangles : FinSequence ℕ where
  block n := (fun i => Nat.pair i n) '' Iic n
  finite n := (finite_Iic n).image _
  nonempty n := ⟨Nat.pair n n,n,mem_Iic.mpr le_rfl,rfl⟩
  disjoint n m h := disjoint_left.2 <| by
    rintro _ ⟨i,_,rfl⟩ ⟨j,_,he⟩
    exact h (Nat.pair_eq_pair.mp he).2.symm

/-- Even inside a MAD family all literal-containment tests may hold
although the proposed set of branches is not a cluster point. This
does not assert failure of pseudocompactness. -/
theorem exact_tests_insufficient :
    ∃ A : Set (Set ℕ), MAD A ∧ ∃ (C : FinSequence ℕ) (L : Set A) (hL : L.Nonempty),
      (∀ P : Set ℕ, (∀ a ∈ L, a.val ⊆ P) → R0.Centered (tests C L P)) ∧
      ¬ MapClusterPt (branches L hL) atTop (blocks A C) := by
  obtain ⟨A,hA,hM⟩ := MADTheory.exists_mad_extension rows_ad
  let r := fun i => (⟨row i,hA (mem_range_self i)⟩ : A)
  let L := range r
  have hL : L.Nonempty := ⟨_,mem_range_self 0⟩
  refine ⟨A,hM,triangles,L,hL,?_,?_⟩
  · intro P hp
    apply centered_of_eventually (F := (atTop : Filter ℕ)) le_rfl
    rintro _ (rfl|⟨_,⟨i,rfl⟩,rfl⟩)
    · change ∀ᶠ n in atTop, triangles.block n ⊆ P
      apply Eventually.of_forall
      rintro n _ ⟨i,_,rfl⟩
      exact hp _ (mem_range_self i) (mem_range_self n)
    · change ∀ᶠ n in atTop, n ∈ R0.trace triangles (r i).val
      filter_upwards [eventually_ge_atTop i] with n hn
      exact ⟨Nat.pair i n,mem_range_self n,i,mem_Iic.mpr hn,rfl⟩
  · intro hc
    let P : Set ℕ := (range fun i => Nat.pair i i)ᶜ
    have hP : ∀ a ∈ L, (a.val \ P).Finite := by
      rintro _ ⟨i,rfl⟩
      apply (finite_singleton (Nat.pair i i)).subset
      rintro _ ⟨⟨j,rfl⟩,hh⟩
      obtain ⟨k,hk⟩ := not_not.mp hh
      obtain ⟨hi,hj⟩ := Nat.pair_eq_pair.mp hk
      exact congrArg (Nat.pair i) (hj.symm.trans hi)
    have hcen := (cluster_branches_iff hL).mp hc P hP
    let B := inside triangles P
    obtain ⟨n,hn⟩ := (hcen {B} (singleton_subset_iff.mpr (mem_insert _ _))
      (finite_singleton _) (singleton_nonempty _)).nonempty
    have hb : triangles.block n ⊆ P := mem_iInter₂.mp hn _ (mem_singleton B)
    exact hb (show Nat.pair n n ∈ triangles.block n from ⟨n,mem_Iic.mpr le_rfl,rfl⟩) (mem_range_self n)

end InfinitaryCombinatorics.TBE.PsiSpace
