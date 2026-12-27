import Formalizations.MeetingMADArithmetic.DissociatedState
import Formalizations.MeetingMADArithmetic.Patterns
import Mathlib.Data.Finset.Card

namespace Formalizations.MeetingMADArithmetic

open Set
open scoped BigOperators
open Formalizations.MeetingMAD

/-- All rows lie in the nonnegative integers, and later rows start beyond
twice every earlier integer. -/
def Separated (D : ℕ → Finset ℤ) : Prop :=
  (∀ n x, x ∈ D n → 0 ≤ x) ∧
  ∀ i j x y, i < j → x ∈ D i → y ∈ D j → 2*x < y

def global (A : ℕ → Finset ℤ) : Set ℤ :=
  {x | ∃ n, x ∈ A n}

def CubeSmall (A : Set ℤ) : Prop := ∃ K : ℕ, ∀ d, Cube d A → d ≤ K

theorem cubeSmall_mono {A B : Set ℤ} (h : A ⊆ B) :
    CubeSmall B → CubeSmall A := by
  rintro ⟨K,hK⟩
  exact ⟨K,fun d hd => hK d (cube_mono h hd)⟩

theorem separated_disjoint {D : ℕ → Finset ℤ} (hD : Separated D)
    {i j : ℕ} {x : ℤ} (hix : x ∈ D i) (hjx : x ∈ D j) : i = j := by
  have hn := hD.1 i x hix
  by_contra hh
  rcases lt_or_gt_of_ne hh with h | h
  · have := hD.2 i j x x h hix hjx
    omega
  · have := hD.2 j i x x h hjx hix
    omega

theorem separated_top_row {D A : ℕ → Finset ℤ} (hD : Separated D)
    (hA : ∀ n, A n ⊆ D n) {n : ℕ} {M x : ℤ} (hM : M ∈ A n)
    (hx : x ∈ global A) (hlo : M ≤ 2*x) (hhi : x ≤ M) : x ∈ A n := by
  obtain ⟨j,hj⟩ := hx
  have hn : 0 ≤ M := hD.1 n M (hA _ hM)
  have he : j = n := by
    by_contra hh
    rcases lt_or_gt_of_ne hh with h | h
    · have := hD.2 j n x M h (hA _ hj) (hA _ hM)
      omega
    · have := hD.2 n j M x h (hA _ hM) (hA _ hj)
      omega
  simpa [he] using hj

/-- Among the steps of a cube, at least half can be selected with sum at
most half the total. Two disjoint equal-size candidates suffice. -/
theorem half_steps {d : ℕ} (u : Fin d → ℤ) (hu : ∀ i, 0 < u i) :
    ∃ S : Finset (Fin d), S.card = d/2 ∧
      2*(∑ i ∈ S,u i) ≤ ∑ i ∈ (Finset.univ : Finset (Fin d)),u i := by
  classical
  let k := d/2
  obtain ⟨S,hS,hSc⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin d))) (n := k) (by simp [k]; omega)
  have hc : ((Finset.univ : Finset (Fin d)) \ S).card = d-k := by
    rw [Finset.card_sdiff, Finset.inter_univ, hSc]
    simp
  obtain ⟨T,hT,hTc⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin d)) \ S) (n := k) (by rw [hc]; dsimp [k]; omega)
  have hdis : Disjoint S T := Finset.disjoint_left.mpr (fun i hi ht =>
    (Finset.mem_sdiff.mp (hT ht)).2 hi)
  have hsum : (∑ i ∈ S,u i) + (∑ i ∈ T,u i) ≤ ∑ i ∈ (Finset.univ : Finset (Fin d)),u i := by
    rw [← Finset.sum_union hdis]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => le_of_lt (hu i))
  by_cases h : 2*(∑ i ∈ S,u i) ≤ ∑ i ∈ (Finset.univ : Finset (Fin d)),u i
  · exact ⟨S,hSc,h⟩
  · exact ⟨T,hTc,by omega⟩

/-- The top half of a large affine cube is itself a half-dimensional
affine cube contained in a single actual separated row. -/
theorem cube_localize {D A : ℕ → Finset ℤ} (hD : Separated D)
    (hA : ∀ n, A n ⊆ D n) {d : ℕ} (h : Cube d (global A)) :
    ∃ n, Cube (d/2) (↑(A n) : Set ℤ) := by
  classical
  obtain ⟨b,u,hu,hcube⟩ := h
  let M := b + ∑ i ∈ (Finset.univ : Finset (Fin d)),u i
  obtain ⟨n,hn⟩ : M ∈ global A := hcube Finset.univ
  have hb : 0 ≤ b := by
    obtain ⟨j,hj⟩ : b ∈ global A := by simpa using hcube ∅
    exact hD.1 j b (hA j hj)
  obtain ⟨S,hSc,hsmall⟩ := half_steps u hu
  let e : Fin (d/2) ≃ S := Fintype.equivOfCardEq (by simp [hSc])
  let f : Fin (d/2) ↪ Fin d := e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have hf (i : Fin (d/2)) : f i ∈ S := (e i).property
  let T : Finset (Fin d) := Finset.univ \ S
  have hsum : (∑ i ∈ T,u i) + (∑ i ∈ S,u i) =
      ∑ i ∈ (Finset.univ : Finset (Fin d)),u i :=
    Finset.sum_sdiff (Finset.subset_univ _)
  refine ⟨n,b + ∑ i ∈ T,u i,fun i => u (f i),fun i => hu _,?_⟩
  intro J
  have hmap : J.map f ⊆ S := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact hf j
  have hdis : Disjoint T (J.map f) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_sdiff.mp hi).2 (hmap hj)
  have hmap_sum : (∑ i ∈ J.map f,u i) = ∑ i ∈ J,u (f i) := Finset.sum_map _ _ _
  have hx : b + (∑ i ∈ T,u i) + (∑ i ∈ J,u (f i)) ∈ global A := by
    have h := hcube (T ∪ J.map f)
    rw [Finset.sum_union hdis,hmap_sum] at h
    simpa only [add_assoc] using h
  have hnonneg : 0 ≤ ∑ i ∈ J,u (f i) := Finset.sum_nonneg (fun i _ => le_of_lt (hu _))
  have hle : (∑ i ∈ J,u (f i)) ≤ ∑ i ∈ S,u i := by
    rw [← hmap_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hmap (fun i _ _ => le_of_lt (hu i))
  apply separated_top_row hD hA hn hx
  · dsimp [M]
    omega
  · dsimp [M]
    omega

theorem global_cubeSmall_of_uniform {D A : ℕ → Finset ℤ}
    (hD : Separated D) (hA : ∀ n, A n ⊆ D n)
    (hcap : ∃ K : ℕ, ∀ n, cubeRank (D n) (↑(A n) : Set ℤ) ≤ K) :
    CubeSmall (global A) := by
  obtain ⟨K,hK⟩ := hcap
  refine ⟨2*K+1,fun d hd => ?_⟩
  obtain ⟨n,hc⟩ := cube_localize hD hA hd
  have hci : Cube (d/2) ((↑(A n) : Set ℤ) ∩ ↑(D n)) :=
    cube_mono (fun _ hx => ⟨hx,hA n hx⟩) hc
  have hh := (le_cubeRank hci).trans (hK n)
  omega

theorem cubeRank_le_card (D : Finset ℤ) (A : Set ℤ) :
    cubeRank D A ≤ D.card := by
  classical
  unfold cubeRank
  apply Finset.sup_le
  intro d hd
  have h := Finset.mem_range.mp (Finset.mem_filter.mp hd).1
  change d ≤ D.card
  omega

theorem State.global_small {D : ℕ → Finset ℤ} (hD : Separated D) (A : State D) :
    CubeSmall (global A.val) := by
  classical
  obtain ⟨K,N,hN⟩ := A.small
  apply global_cubeSmall_of_uniform hD A.property.1
  refine ⟨max K ((Finset.range N).sup (fun n => (D n).card)),fun n => ?_⟩
  by_cases hn : N ≤ n
  · exact (hN n hn).trans (le_max_left _ _)
  · exact (cubeRank_le_card _ _).trans ((Finset.le_sup (f := fun n => (D n).card)
      (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _))

end Formalizations.MeetingMADArithmetic

