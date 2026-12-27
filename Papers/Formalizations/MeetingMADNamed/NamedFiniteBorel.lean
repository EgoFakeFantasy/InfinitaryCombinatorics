import Formalizations.MeetingMADNamed.NamedMatrixBase
import Formalizations.MeetingMADNamed.NamedEDFin
import Formalizations.MeetingMAD.SquareBorel

/-!
# Literal finite-block closed exhaustions

For a monotone local predicate on a finite row, failure of the cap has
a finite physical witness.  This gives closed cap levels for the finite
clique, ED_fin, fixed matrix, and diagonal matrix ideals.
-/

namespace Formalizations.MeetingMAD

open Set InfinitaryCombinatorics

universe u

def decodeCode {X : Type u} (χ : X → Bool) : Set X := {p | χ p = true}

def finiteCylinder {X : Type u} (W : Finset X) : Set (X → Bool) :=
  ⋂ p ∈ W, {χ | χ p = true}

theorem finiteCylinder_isOpen {X : Type u} (W : Finset X) :
    IsOpen (finiteCylinder W) := by
  unfold finiteCylinder
  apply isOpen_biInter_finset
  intro p hp
  change IsOpen ((fun χ : X → Bool => χ p) ⁻¹' ({true} : Set Bool))
  exact (isOpen_discrete _).preimage (show Continuous (fun χ : X → Bool => χ p) from continuous_apply p)

theorem mem_finiteCylinder {X : Type u} {W : Finset X} {χ : X → Bool} :
    χ ∈ finiteCylinder W ↔ (↑W : Set X) ⊆ decodeCode χ := by
  simp [finiteCylinder,decodeCode,Set.subset_def]

/-- Uniform finite-row receiver for the topological definition of F_sigma. -/
theorem finiteRow_bad_isOpen {α : Type u} {D : Bank α}
    (hD : ∀ n, (D n).Finite) (n : ℕ) (P : Set α → Prop)
    (hmon : ∀ A B : Set α, A ⊆ B → P A → P B) :
    IsOpen {χ : Tagged D → Bool | P (trace D (decodeCode χ) n)} := by
  classical
  let Witness := {W : Finset (Tagged D) // P (trace D (↑W : Set (Tagged D)) n)}
  have he : {χ : Tagged D → Bool | P (trace D (decodeCode χ) n)} =
      ⋃ W : Witness, finiteCylinder W.val := by
    ext χ
    constructor
    · intro hχ
      let B := {p : Tagged D | p.val.1 = n ∧ p ∈ decodeCode χ}
      have hB : B.Finite := (finite_tag_prefix hD (n+1)).subset
        (fun p hp => by change p.val.1 < n+1; rw [hp.1]; omega)
      let W := hB.toFinset
      have hW : (↑W : Set (Tagged D)) = B := hB.coe_toFinset
      have hEq : trace D (↑W : Set (Tagged D)) n = trace D (decodeCode χ) n := by
        rw [hW]
        ext a
        constructor
        · rintro ⟨hd,ha⟩
          exact ⟨hd,ha.2⟩
        · rintro ⟨hd,ha⟩
          exact ⟨hd,rfl,ha⟩
      refine Set.mem_iUnion.mpr ⟨⟨W,by rw [hEq]; exact hχ⟩,?_⟩
      exact mem_finiteCylinder.mpr (by rw [hW]; exact fun _ h => h.2)
    · intro h
      obtain ⟨W,hW⟩ := Set.mem_iUnion.mp h
      exact hmon _ _ (trace_mono (mem_finiteCylinder.mp hW) n) W.property
  rw [he]
  exact isOpen_iUnion (fun W => finiteCylinder_isOpen W.val)

theorem krIdeal_uniform_iff (r : ℕ) (S : Set (KrPoint r)) :
    (krIdeal r).Small (· ∈ S) ↔ ∃ K, ∀ n, krRank r n (trace _ S n) ≤ K := by
  constructor
  · rintro ⟨K,N,hN⟩
    refine ⟨max K N,fun n => ?_⟩
    by_cases hn : N ≤ n
    · exact (hN n hn).trans (le_max_left _ _)
    · have hr : krRank r n (trace _ S n) ≤ n := by
        apply cliqueRank_le_iff.mpr
        intro V hV _
        simpa only [Finset.card_range] using Finset.card_le_card hV
      omega
  · rintro ⟨K,hK⟩
    exact ⟨K,0,fun n _ => hK n⟩

def krCapCode (r K : ℕ) : Set (KrPoint r → Bool) :=
  {χ | ∀ n, krRank r n (trace _ (decodeCode χ) n) ≤ K}

theorem krCapCode_closed (r K : ℕ) : IsClosed (krCapCode r K) := by
  rw [← isOpen_compl_iff]
  have he : (krCapCode r K)ᶜ =
      ⋃ n : ℕ, {χ : KrPoint r → Bool | K < krRank r n (trace _ (decodeCode χ) n)} := by
    ext χ
    simp only [krCapCode,Set.mem_compl_iff,Set.mem_setOf_eq,Set.mem_iUnion]
    push Not
    rfl
  rw [he]
  exact isOpen_iUnion (fun n =>
    finiteRow_bad_isOpen (krDomain_finite r) n (fun X => K < krRank r n X)
      (fun _ _ h hK => hK.trans_le (krRank_mono r n h)))

theorem krIdeal_Fsigma (r : ℕ) :
    ∃ C : ℕ → Set (KrPoint r → Bool), (∀ K, IsClosed (C K)) ∧
      {χ | (krIdeal r).Small (fun p => χ p = true)} = ⋃ K, C K := by
  refine ⟨krCapCode r,krCapCode_closed r,?_⟩
  ext χ
  exact (krIdeal_uniform_iff r (decodeCode χ)).trans
    ⟨fun ⟨K,hK⟩ => Set.mem_iUnion.mpr ⟨K,hK⟩,
      fun h => by obtain ⟨K,hK⟩ := Set.mem_iUnion.mp h; exact ⟨K,hK⟩⟩

theorem matrixDomain_finite (r n : ℕ) : (matrixDomain r n).Finite := by
  induction r with
  | zero =>
    apply (Set.finite_singleton ([] : List ℕ)).subset
    intro t ht
    exact List.length_eq_zero_iff.mp ht.1
  | succ r ih =>
    let E := ⋃ i ∈ (↑(Finset.range n) : Set ℕ), List.cons i '' matrixDomain r n
    have hE : E.Finite := (Finset.range n).finite_toSet.biUnion (fun i _ => ih.image _)
    apply hE.subset
    intro t ht
    cases t with
    | nil => simp [matrixDomain] at ht
    | cons i t =>
      refine Set.mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (ht.2 i (by simp)),
        t,⟨?_,fun x hx => ht.2 x (by simp [hx])⟩,rfl⟩
      simpa using ht.1

def matrixCapCode (r K : ℕ) : Set (MatrixPoint r → Bool) :=
  {χ | ∀ n, ¬RegularTree r (K+1) (trace _ (decodeCode χ) n)}

theorem matrixCapCode_closed (r K : ℕ) : IsClosed (matrixCapCode r K) := by
  rw [← isOpen_compl_iff]
  have he : (matrixCapCode r K)ᶜ =
      ⋃ n : ℕ, {χ : MatrixPoint r → Bool | RegularTree r (K+1) (trace _ (decodeCode χ) n)} := by
    ext χ
    simp only [matrixCapCode,Set.mem_compl_iff,Set.mem_setOf_eq,Set.mem_iUnion]
    push Not
    rfl
  rw [he]
  exact isOpen_iUnion (fun n =>
    finiteRow_bad_isOpen (matrixDomain_finite r) n (RegularTree r (K+1))
      (fun _ _ h hK => hK.mono h))

theorem matrixIdeal_Fsigma (r : ℕ) :
    ∃ C : ℕ → Set (MatrixPoint r → Bool), (∀ K, IsClosed (C K)) ∧
      {χ | (matrixIdeal r).Small (fun p => χ p = true)} = ⋃ K, C K := by
  refine ⟨matrixCapCode r,matrixCapCode_closed r,?_⟩
  ext χ
  change (∃ K, ∀ n, ¬RegularTree r (K+1) (trace _ (decodeCode χ) n)) ↔ _
  exact ⟨fun ⟨K,hK⟩ => Set.mem_iUnion.mpr ⟨K,hK⟩,
    fun h => by obtain ⟨K,hK⟩ := Set.mem_iUnion.mp h; exact ⟨K,hK⟩⟩

def matrixOmegaCapCode (K : ℕ) : Set (MatrixOmegaPoint → Bool) :=
  {χ | ∀ n k, K < k → ¬HasMatrixDepth n k (trace _ (decodeCode χ) n)}

theorem matrixOmegaCapCode_closed (K : ℕ) : IsClosed (matrixOmegaCapCode K) := by
  rw [← isOpen_compl_iff]
  let Q := {p : ℕ × ℕ // K < p.2}
  have he : (matrixOmegaCapCode K)ᶜ =
      ⋃ p : Q, {χ : MatrixOmegaPoint → Bool |
        HasMatrixDepth p.val.1 p.val.2 (trace _ (decodeCode χ) p.val.1)} := by
    ext χ
    constructor
    · intro h
      change ¬∀ n k, K < k → ¬HasMatrixDepth n k (trace _ (decodeCode χ) n) at h
      push Not at h
      obtain ⟨n,k,hk,h⟩ := h
      exact Set.mem_iUnion.mpr ⟨⟨(n,k),hk⟩,h⟩
    · intro h hc
      obtain ⟨p,hp⟩ := Set.mem_iUnion.mp h
      exact hc p.val.1 p.val.2 p.property hp
  rw [he]
  exact isOpen_iUnion (fun p =>
    finiteRow_bad_isOpen (fun n => matrixDomain_finite n n) p.val.1
      (HasMatrixDepth p.val.1 p.val.2) (fun _ _ h hK => hK.mono h))

theorem matrixOmegaIdeal_Fsigma :
    ∃ C : ℕ → Set (MatrixOmegaPoint → Bool), (∀ K, IsClosed (C K)) ∧
      {χ | matrixOmegaIdeal.Small (fun p => χ p = true)} = ⋃ K, C K := by
  refine ⟨matrixOmegaCapCode,matrixOmegaCapCode_closed,?_⟩
  ext χ
  change (∃ K, ∀ n k, K < k → ¬HasMatrixDepth n k (trace _ (decodeCode χ) n)) ↔ _
  exact ⟨fun ⟨K,hK⟩ => Set.mem_iUnion.mpr ⟨K,hK⟩,
    fun h => by obtain ⟨K,hK⟩ := Set.mem_iUnion.mp h; exact ⟨K,hK⟩⟩

end Formalizations.MeetingMAD

