import Formalizations.MeetingMADNamed.TreeEmbedding

/-!
# Exact K-uniformity of the fixed and diagonal matrix sources

Maps have range in the actual held positive set and finite preimages of
finite sets, so the directed-family receiver can later be transported.
-/

namespace Formalizations.MeetingMAD

open Set InfinitaryCombinatorics
open InfinitaryCombinatorics.SetIdeal

universe u

def FinitePullbacks {X Y : Type*} (f : X → Y) : Prop :=
  ∀ S : Set Y, S.Finite → (f ⁻¹' S).Finite

theorem FinitePullbacks.comp {X Y Z : Type*} {f : X → Y} {g : Y → Z}
    (hf : FinitePullbacks f) (hg : FinitePullbacks g) :
    FinitePullbacks (g ∘ f) :=
  fun S hS => hf _ (hg S hS)

theorem finitePullbacks_of_tag_le {α β : Type*} {D : Bank α} {E : Bank β}
    (hD : ∀ n, (D n).Finite) (f : Tagged D → Tagged E)
    (hf : ∀ p, p.val.1 ≤ (f p).val.1) : FinitePullbacks f := by
  intro S hS
  obtain ⟨N,hN⟩ := (hS.image (fun p : Tagged E => p.val.1)).bddAbove
  apply (finite_tag_prefix hD (N+1)).subset
  intro p hp
  have hn := hN (mem_image_of_mem (fun p : Tagged E => p.val.1) hp)
  change p.val.1 < N+1
  have := hf p
  omega

theorem take_image_self_of_length {A : Set (List ℕ)} {r : ℕ}
    (h : ∀ t ∈ A, t.length = r) : List.take r '' A = A := by
  ext t
  constructor
  · rintro ⟨u,hu,rfl⟩
    rwa [← h u hu,List.take_length]
  · intro ht
    exact ⟨t,ht,by rw [← h t ht,List.take_length]⟩

theorem matrix_positive_late_tree {r : ℕ} (hr : 0 < r)
    (R : Set (MatrixPoint r)) (hR : (matrixIdeal r).Positive R) :
    ∀ k N : ℕ, ∃ n ≥ N, RegularTree r k (trace (matrixDomain r) R n) := by
  intro k N
  have hex : ∃ n, RegularTree r (max k N+1) (trace (matrixDomain r) R n) := by
    by_contra! h
    exact hR ⟨max k N,h⟩
  obtain ⟨n,h⟩ := hex
  have hb := h.width_le_domain hr (by omega) (trace_admissible _ _ _)
  exact ⟨n,by omega,h.shrink (by omega)⟩

theorem choose_growing_rows {P : ℕ → ℕ → Prop}
    (h : ∀ k N : ℕ, ∃ n ≥ N, P k n) :
    ∃ row : ℕ → ℕ, StrictMono row ∧ ∀ k, P k (row k) := by
  classical
  choose next hnext hP using h
  let row : ℕ → ℕ := Nat.rec (next 0 0) (fun k v => next (k+1) (v+1))
  refine ⟨row,strictMono_nat_of_lt_succ (fun k => lt_of_lt_of_le
      (Nat.lt_succ_self _) (hnext _ _)),?_⟩
  intro k
  cases k <;> exact hP _ _

/-- Every actual positive fixed-matrix restriction admits a finite-to-one
self-source Katětov map. -/
theorem matrix_Kuniform {r : ℕ} (hr : 0 < r)
    (R : Set (MatrixPoint r)) (hR : (matrixIdeal r).Positive R) :
    ∃ f : MatrixPoint r → MatrixPoint r, (∀ p, f p ∈ R) ∧ FinitePullbacks f ∧
      ∀ S : Set (MatrixPoint r), (matrixIdeal r).Small (· ∈ S) →
        (matrixIdeal r).Small (· ∈ f ⁻¹' S) := by
  classical
  obtain ⟨row,hrow,hTree⟩ := choose_growing_rows (matrix_positive_late_tree hr R hR)
  let data : (n : ℕ) → TreeMapData r n (trace (matrixDomain r) R (row n)) :=
    fun n => Classical.choice (exists_treeMapData (hTree n))
  let f : MatrixPoint r → MatrixPoint r := fun p =>
    ⟨(row p.val.1,(data p.val.1).map p.val.2),
      ((data p.val.1).leaves p.val.2 p.property).choose⟩
  have hf : ∀ p, f p ∈ R := fun p =>
    ((data p.val.1).leaves p.val.2 p.property).choose_spec
  have hfin : FinitePullbacks f := finitePullbacks_of_tag_le (matrixDomain_finite r) f
    (fun p => hrow.id_le p.val.1)
  refine ⟨f,hf,hfin,?_⟩
  intro S hS
  obtain ⟨K,hK⟩ := hS
  refine ⟨K,?_⟩
  intro n hn
  let B := trace (matrixDomain r) (f ⁻¹' S) n
  have hB := trace_admissible (matrixDomain r) (f ⁻¹' S) n
  change RegularTree r (K+1) B at hn
  have htake : List.take r '' B = B := take_image_self_of_length
    (fun t ht => (hB ht).1)
  have hpres := (data n).preserve B hB r (K+1) le_rfl (by omega) (by rwa [htake])
  have htgt : List.take r '' ((data n).map '' B) = (data n).map '' B :=
    take_image_self_of_length (by
      rintro _ ⟨t,ht,rfl⟩
      exact (data n).lengths t (hB ht))
  rw [htgt] at hpres
  apply hK (row n)
  apply hpres.mono
  rintro _ ⟨t,⟨htD,htS⟩,rfl⟩
  exact ⟨(f ⟨(n,t),htD⟩).property,htS⟩

theorem matrixOmega_positive_late_tree
    (R : Set MatrixOmegaPoint) (hR : matrixOmegaIdeal.Positive R) :
    ∀ k N : ℕ, ∃ n ≥ N, k ≤ n ∧ RegularTree k k (matrixPrefixImage n k (trace _ R n)) := by
  intro k N
  have hex : ∃ n m, max k N < m ∧ HasMatrixDepth n m (trace _ R n) := by
    by_contra! h
    exact hR ⟨max k N,h⟩
  obtain ⟨n,m,hm,h⟩ := hex
  have hkn : k ≤ n := by have := h.1; omega
  have hp := h.2.prefix (show 0 < m by omega) (show k ≤ m by omega)
  rw [matrixPrefixImage_prefix _ (show k ≤ m by omega)] at hp
  exact ⟨n,by have := h.1; omega,hkn,hp.shrink (by omega)⟩

/-- At source block n, choose a real n-prefix tree in an increasing
target block and then extend its selected prefix by an actual old leaf. -/
theorem matrixOmega_Kuniform (R : Set MatrixOmegaPoint) (hR : matrixOmegaIdeal.Positive R) :
    ∃ f : MatrixOmegaPoint → MatrixOmegaPoint, (∀ p, f p ∈ R) ∧ FinitePullbacks f ∧
      ∀ S : Set MatrixOmegaPoint, matrixOmegaIdeal.Small (· ∈ S) →
        matrixOmegaIdeal.Small (· ∈ f ⁻¹' S) := by
  classical
  obtain ⟨row,hrow,hTree⟩ := choose_growing_rows (matrixOmega_positive_late_tree R hR)
  let data : (n : ℕ) → TreeMapData n n
      (matrixPrefixImage (row n) n (trace matrixOmegaDomain R (row n))) :=
    fun n => Classical.choice (exists_treeMapData (hTree n).2)
  have hleaf (p : MatrixOmegaPoint) :
      ∃ v ∈ trace matrixOmegaDomain R (row p.val.1),
        v.take p.val.1 = (data p.val.1).map p.val.2 := by
    obtain ⟨v,hv,he⟩ := (data p.val.1).leaves p.val.2 p.property
    exact ⟨v,hv.1,he⟩
  choose v hv hveq using hleaf
  let f : MatrixOmegaPoint → MatrixOmegaPoint := fun p => ⟨(row p.val.1,v p),(hv p).choose⟩
  have hf : ∀ p, f p ∈ R := fun p => (hv p).choose_spec
  have hfin : FinitePullbacks f := finitePullbacks_of_tag_le
    (fun n => matrixDomain_finite n n) f (fun p => hrow.id_le p.val.1)
  refine ⟨f,hf,hfin,?_⟩
  intro S hS
  obtain ⟨K,hK⟩ := hS
  refine ⟨K,fun n k hk h => ?_⟩
  let B := trace matrixOmegaDomain (f ⁻¹' S) n
  have hB := trace_admissible matrixOmegaDomain (f ⁻¹' S) n
  change HasMatrixDepth n k B at h
  have hBinter : B ∩ matrixOmegaDomain n = B := Set.inter_eq_left.mpr hB
  have hreg := h.2
  unfold matrixPrefixImage at hreg
  rw [hBinter] at hreg
  have hp := (data n).preserve B hB k k h.1 (by omega) hreg
  apply hK (row n) k hk
  refine ⟨h.1.trans (hTree n).1,?_⟩
  apply hp.mono
  rintro _ ⟨u,⟨t,⟨htD,htS⟩,rfl⟩,rfl⟩
  let p : MatrixOmegaPoint := ⟨(n,t),htD⟩
  have hfp : f p ∈ S := htS
  have hlegal : v p ∈ matrixOmegaDomain (row n) := (hv p).choose
  have he : (v p).take k = ((data n).map t).take k := by
    have hpn : p.val.1 = n := rfl
    -- The actual extension equation is at the full source depth.
    have htake : (v p).take n = (data n).map t := hveq p
    rw [← htake,List.take_take,min_eq_left h.1]
  refine ⟨v p,⟨⟨hlegal,hfp⟩,hlegal⟩,he⟩

end Formalizations.MeetingMAD


