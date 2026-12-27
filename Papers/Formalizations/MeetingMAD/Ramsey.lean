import Formalizations.MeetingMAD.Clique
import InfinitaryCombinatorics.Bridges.Atlas.Ramsey
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Finset.Sort

namespace Formalizations.MeetingMAD

open Set
open InfinitaryCombinatorics.Atlas

/-- An infinite set of natural numbers contains an element larger than
any specified bound. -/
theorem exists_nat_gt_of_infinite {A : Set ℕ} (hA : A.Infinite) (K : ℕ) :
    ∃ n ∈ A, K < n := by
  by_contra! h
  exact hA (Set.Finite.subset (Finset.range (K+1)).finite_toSet
    (fun n hn => Finset.mem_range.mpr (by have := h n hn; omega)))

/-- Countable compactness for finite colorings, reduced to the existing
infinite Ramsey theorem and a nested infinite-fiber diagonal. -/
theorem finite_ramsey_nat {γ : Type*} [Finite γ] [Nonempty γ] (r k : ℕ) :
    ∃ N, ∀ col : Finset ℕ → γ,
      ∃ X ⊆ Finset.range N, X.card = k ∧
        ∃ a, ∀ e ⊆ X, e.card = r → col e = a := by
  classical
  by_contra! h
  choose col hcol using h
  let decode (m : ℕ) : Finset ℕ := (Encodable.decode (α := Finset ℕ) m).getD ∅
  have hdecode (e : Finset ℕ) : decode (Encodable.encode e) = e := by
    simp [decode]
  let S := {A : Set ℕ // A.Infinite}
  have step (m : ℕ) (A : S) :
      ∃ B : S, B.val ⊆ A.val ∧ ∃ a : γ, ∀ n ∈ B.val, col n (decode m) = a := by
    letI : Infinite ↥A.val := Set.infinite_coe_iff.mpr A.property
    obtain ⟨a,ha⟩ := Finite.exists_infinite_fiber (fun n : A.val => col n.val (decode m))
    let F : Set A.val := (fun n : A.val => col n.val (decode m)) ⁻¹' {a}
    have hF : F.Infinite := Set.infinite_coe_iff.mp ha
    let B : Set ℕ := Subtype.val '' F
    refine ⟨⟨B,hF.image Subtype.val_injective.injOn⟩,?_,a,?_⟩
    · rintro _ ⟨n,_,rfl⟩
      exact n.property
    · rintro _ ⟨n,hn,rfl⟩
      exact hn
  choose next hsub value hval using step
  let chain : ℕ → S := Nat.rec ⟨Set.univ,Set.infinite_univ⟩
    (fun m A => next m A)
  let A : ℕ → Set ℕ := fun m => (chain m).val
  have hA : Antitone A := antitone_nat_of_succ_le (fun m => hsub m (chain m))
  let limit (e : Finset ℕ) := value (Encodable.encode e) (chain (Encodable.encode e))
  obtain ⟨Y,_,hY,a,ha⟩ := infinite_ramsey (X := (Set.univ : Set ℕ))
    Set.infinite_univ r limit
  obtain ⟨X,hXY,hX⟩ := hY.exists_subset_card_eq k
  let M := X.powerset.sup (fun e => Encodable.encode e + 1)
  let L := X.sup id
  obtain ⟨N,hN,hBig⟩ := exists_nat_gt_of_infinite (chain M).property L
  have hXR : X ⊆ Finset.range N := by
    intro x hx
    exact Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hx) hBig)
  obtain ⟨e,he,hr,hne⟩ := hcol N X hXR hX a
  apply hne
  have hcode : Encodable.encode e + 1 ≤ M :=
    Finset.le_sup (f := fun e => Encodable.encode e + 1) (Finset.mem_powerset.mpr he)
  have hn : N ∈ A (Encodable.encode e + 1) := hA hcode hN
  have hst := hval (Encodable.encode e) (chain (Encodable.encode e)) N hn
  rw [hdecode] at hst
  exact hst.trans (ha e hr (fun x hx => hXY (he hx)))

/-- Finite Ramsey on an arbitrary finite natural vertex pool. -/
theorem finite_ramsey {γ : Type*} [Finite γ] [Nonempty γ] (r k : ℕ) :
    ∃ N, ∀ V : Finset ℕ, N ≤ V.card → ∀ col : Finset ℕ → γ,
      ∃ X ⊆ V, X.card = k ∧
        ∃ a, ∀ e ⊆ X, e.card = r → col e = a := by
  classical
  obtain ⟨N,hN⟩ := finite_ramsey_nat (γ := γ) r k
  refine ⟨N,?_⟩
  intro V hV col
  obtain ⟨U,hUV,hU⟩ := Finset.exists_subset_card_eq hV
  let e : Fin N ≃ ↥U := (U.equivFinOfCardEq hU).symm
  -- Extend the map between the two finite pools to a total embedding of
  -- natural numbers using the ordered enumeration of the infinite complement.
  -- Only the restriction to [0,N) is needed, and an injective total extension
  -- is obtained by assigning larger inputs outside U.
  let M := U.sup id + 1
  let f : ℕ → ℕ := fun n => if hn : n < N then (e ⟨n,hn⟩).val else M+n
  have hf : Function.Injective f := by
    intro x y hxy
    by_cases hx : x < N <;> by_cases hy : y < N
    · simp only [f,dif_pos hx,dif_pos hy] at hxy
      exact congrArg Fin.val (e.injective (Subtype.ext hxy))
    · simp only [f,dif_pos hx,dif_neg hy] at hxy
      have hle := Finset.le_sup (f := id) (e ⟨x,hx⟩).property
      simp only [id_eq] at hle
      dsimp [M] at hxy
      omega
    · simp only [f,dif_neg hx,dif_pos hy] at hxy
      have hle := Finset.le_sup (f := id) (e ⟨y,hy⟩).property
      simp only [id_eq] at hle
      dsimp [M] at hxy
      omega
    · simp only [f,dif_neg hx,dif_neg hy] at hxy
      omega
  let emb : ℕ ↪ ℕ := ⟨f,hf⟩
  obtain ⟨X,hXR,hX,a,ha⟩ := hN (fun s => col (s.map emb))
  refine ⟨X.map emb,?_,by simpa using hX,a,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    have hxN := Finset.mem_range.mp (hXR hx)
    apply hUV
    change f x ∈ U
    simpa [f,hxN] using (e ⟨x,hxN⟩).property
  · intro s hs hsr
    let t := X.filter (fun x => f x ∈ s)
    have htm : t.map emb = s := by
      ext y
      constructor
      · intro hy
        obtain ⟨x,hxt,rfl⟩ := Finset.mem_map.mp hy
        exact (Finset.mem_filter.mp hxt).2
      · intro hy
        obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp (hs hy)
        exact Finset.mem_map.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hy⟩,rfl⟩
    have htcard : t.card = r := by simpa [← htm] using hsr
    have h := ha t (Finset.filter_subset _ _) htcard
    rw [htm] at h
    exact h

end Formalizations.MeetingMAD