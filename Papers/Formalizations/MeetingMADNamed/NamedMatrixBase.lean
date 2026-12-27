import Formalizations.MeetingMADNamed.TreeRank

/-!
# Fixed and diagonal countable-depth matrix ideals

The fixed-r carrier consists of n^r finite coordinate blocks.  In the
diagonal source the height of block n is n, and its rank uses an actual
prefix tree of both width and height k.
-/

namespace Formalizations.MeetingMAD

open Set InfinitaryCombinatorics
open InfinitaryCombinatorics.SetIdeal

def matrixDomain (r n : ℕ) : Set (List ℕ) :=
  {t | t.length = r ∧ ∀ x ∈ t, x < n}

abbrev MatrixPoint (r : ℕ) := Tagged (matrixDomain r)

def matrixIdeal (r : ℕ) : SetIdeal (MatrixPoint r) where
  Small S := ∃ K : ℕ, ∀ n, ¬RegularTree r (K+1) (trace _ {x | S x} n)
  empty_small := by
    change ∃ K : ℕ, ∀ n, ¬RegularTree r (K+1) (trace _ (∅ : Set (MatrixPoint r)) n)
    rw [trace_empty]
    exact ⟨0,fun _ h => Set.not_nonempty_empty (h.nonempty (by decide))⟩
  subset_small h hsub := by
    obtain ⟨K,hK⟩ := h
    exact ⟨K,fun n hN => hK n (hN.mono (trace_mono (fun _ hx => hsub _ hx) n))⟩
  union_small := by
    intro S T hS hT
    obtain ⟨K,hK⟩ := hS
    obtain ⟨L,hL⟩ := hT
    refine ⟨K+L,fun n h => ?_⟩
    change RegularTree r (K+L+1) (trace _ ({x | S x} ∪ {x | T x}) n) at h
    rw [trace_union] at h
    rcases regularTree_union (a := K+1) (b := L+1) (by omega) (by omega) (by omega) h with h | h
    · exact hK n h
    · exact hL n h

theorem listsIn_replicate_iff (r : ℕ) (V : Finset ℕ) (t : List ℕ) :
    ListsIn t (List.replicate r V) ↔ t.length = r ∧ ∀ x ∈ t, x ∈ V := by
  induction r generalizing t with
  | zero => cases t <;> simp [ListsIn]
  | succ r ih =>
    cases t with
    | nil => simp [ListsIn]
    | cons x t =>
      simp only [List.replicate_succ,ListsIn,ih,List.length_cons,Nat.succ.injEq,
        List.mem_cons,forall_eq_or_imp]
      constructor
      · rintro ⟨hx,hlen,hall⟩
        exact ⟨hlen,hx,hall⟩
      · rintro ⟨hlen,hx,hall⟩
        exact ⟨hx,hlen,hall⟩

theorem matrixDomain_has_tree (r n : ℕ) :
    RegularTree r n (matrixDomain r n) := by
  let P := List.replicate r (Finset.range n)
  have hP : P.length = r := by simp [P]
  have htree : RegularTree P.length n (matrixDomain r n) := by
    apply regularTree_of_product P n
    · intro V hV
      have he := List.eq_of_mem_replicate hV
      simp [he]
    · intro t ht
      have h := (listsIn_replicate_iff _ _ _).1 ht
      exact ⟨h.1,fun x hx => Finset.mem_range.mp (h.2 x hx)⟩
  rwa [hP] at htree

theorem matrixIdeal_proper (r : ℕ) : (matrixIdeal r).IsProper := by
  intro h
  change ∃ K : ℕ, ∀ n, ¬RegularTree r (K+1) (trace _ Set.univ n) at h
  rw [trace_univ] at h
  obtain ⟨K,hK⟩ := h
  exact hK (K+1) (matrixDomain_has_tree _ _)

def matrixOmegaDomain (n : ℕ) : Set (List ℕ) := matrixDomain n n
abbrev MatrixOmegaPoint := Tagged matrixOmegaDomain

def matrixPrefixImage (n k : ℕ) (A : Set (List ℕ)) : Set (List ℕ) :=
  List.take k '' (A ∩ matrixOmegaDomain n)

def HasMatrixDepth (n k : ℕ) (A : Set (List ℕ)) : Prop :=
  k ≤ n ∧ RegularTree k k (matrixPrefixImage n k A)

theorem HasMatrixDepth.mono {n k : ℕ} {A B : Set (List ℕ)}
    (h : HasMatrixDepth n k A) (hAB : A ⊆ B) :
    HasMatrixDepth n k B :=
  ⟨h.1,h.2.mono (Set.image_mono (Set.inter_subset_inter_left _ hAB))⟩

theorem matrixPrefixImage_union (n k : ℕ) (A B : Set (List ℕ)) :
    matrixPrefixImage n k (A ∪ B) = matrixPrefixImage n k A ∪ matrixPrefixImage n k B := by
  unfold matrixPrefixImage
  rw [Set.union_inter_distrib_right,Set.image_union]

theorem matrixPrefixImage_prefix {n d k : ℕ} (A : Set (List ℕ)) (hdk : d ≤ k) :
    List.take d '' matrixPrefixImage n k A = matrixPrefixImage n d A := by
  unfold matrixPrefixImage
  rw [Set.image_image]
  have he : (fun x : List ℕ => List.take d (List.take k x)) = List.take d := by
    funext t
    simp [Function.comp_def,List.take_take,min_eq_left hdk]
  rw [he]

/-- The diagonal source has its own exact union closure.  First project
a high tree to the first forbidden depth; then use the finite-color
tree lemma at that fixed depth. -/
theorem matrixDepth_union_bound {A B : Bank (List ℕ)} {K L : ℕ}
    (hA : ∀ n k, K < k → ¬HasMatrixDepth n k (A n))
    (hB : ∀ n k, L < k → ¬HasMatrixDepth n k (B n)) :
    ∀ n k, 2*(max K L + 1) ≤ k → ¬HasMatrixDepth n k (A n ∪ B n) := by
  intro n k hk h
  let d := max K L + 1
  have hd : 0 < d := by dsimp [d]; omega
  have hdk : d ≤ k := by dsimp [d] at *; omega
  have hp := h.2.prefix (show 0 < k by omega) hdk
  rw [matrixPrefixImage_prefix _ hdk,matrixPrefixImage_union] at hp
  rcases regularTree_union (a := d) (b := d) hd hd (by dsimp [d] at *; omega) hp with hp | hp
  · exact hA n d (by dsimp [d]; omega) ⟨hdk.trans h.1,hp⟩
  · exact hB n d (by dsimp [d]; omega) ⟨hdk.trans h.1,hp⟩

def matrixOmegaIdeal : SetIdeal MatrixOmegaPoint where
  Small S := ∃ K : ℕ, ∀ n k, K < k → ¬HasMatrixDepth n k (trace matrixOmegaDomain {x | S x} n)
  empty_small := by
    change ∃ K : ℕ, ∀ n k, K < k → ¬HasMatrixDepth n k (trace _ (∅ : Set MatrixOmegaPoint) n)
    rw [trace_empty]
    refine ⟨0,fun n k hk h => ?_⟩
    have h' := h.2.nonempty hk
    simp [matrixPrefixImage] at h'
  subset_small h hsub := by
    obtain ⟨K,hK⟩ := h
    exact ⟨K,fun n k hk hh => hK n k hk (hh.mono (trace_mono (fun _ hx => hsub _ hx) n))⟩
  union_small := by
    intro S T hS hT
    obtain ⟨K,hK⟩ := hS
    obtain ⟨L,hL⟩ := hT
    refine ⟨2*(max K L+1),fun n k hk hh => ?_⟩
    change HasMatrixDepth n k (trace _ ({x | S x} ∪ {x | T x}) n) at hh
    rw [trace_union] at hh
    exact matrixDepth_union_bound hK hL n k hk.le hh

theorem matrixOmegaDomain_has_depth (n : ℕ) : HasMatrixDepth n n (matrixOmegaDomain n) := by
  refine ⟨le_rfl,?_⟩
  apply (matrixDomain_has_tree n n).mono
  intro t ht
  exact ⟨t,⟨ht,ht⟩,by rw [← ht.1]; exact List.take_length⟩

theorem matrixOmegaIdeal_proper : matrixOmegaIdeal.IsProper := by
  intro h
  change ∃ K : ℕ, ∀ n k, K < k → ¬HasMatrixDepth n k (trace _ Set.univ n) at h
  rw [trace_univ] at h
  obtain ⟨K,hK⟩ := h
  exact hK (K+1) (K+1) (by omega) (matrixOmegaDomain_has_depth _)

end Formalizations.MeetingMAD


