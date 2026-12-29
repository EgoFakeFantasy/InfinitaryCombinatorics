import InfinitaryCombinatorics.Invariants.BoundingScale
import InfinitaryCombinatorics.MAD.CommonFiniteBlocks
import InfinitaryCombinatorics.MAD.FrechetFSigma

/-!
# Sharpness of the common projection bound

A single finite-to-one map that pushes every restriction of Fin on
a given list to Fin must bound the increasing enumerations of all
the supports. This is a stronger requirement than a common partition
into positive sets.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set Cardinal Invariants
open PcfProject.Ideal (finiteSet)

/-- A cofinite image suffices. No monotonicity of the map q is needed. -/
theorem FiniteToOne.bound_cofinite_images {q : ℕ → ℕ} (fin : FiniteToOne q) :
    ∃ g : ℕ → ℕ, ∀ x : ℕ → ℕ, StrictMono x → ((range (q ∘ x))ᶜ).Finite →
      EventuallyLE x g := by
  choose g upper using fun n : ℕ => (fin _ (finite_Iic (2*n))).bddAbove
  refine ⟨g,fun x inc many => ?_⟩
  obtain ⟨N,hN⟩ := many.bddAbove
  refine ⟨N+1,fun n hn => ?_⟩
  have reach (j : Fin (n+1)) : ∃ k, q (x k) = N + 1 + j.val := by
    by_contra out
    have le : N + 1 + j.val ≤ N := hN (show N + 1 + j.val ∈ (range (q ∘ x))ᶜ from out)
    omega
  choose k hk using reach
  by_contra large
  have short (j : Fin (n+1)) : k j < n := by
    by_contra ge
    apply large
    refine (inc.monotone (le_of_not_gt ge)).trans (upper n ?_)
    change q (x (k j)) ≤ 2*n
    rw [hk]
    omega
  let e (j : Fin (n+1)) : Fin n := ⟨k j,short j⟩
  have inj : Function.Injective e := by
    intro i j eq
    have same : k i = k j := congrArg Fin.val eq
    have a := hk i
    rw [same,hk] at a
    exact Fin.ext (Nat.add_left_cancel a.symm)
  have bad := Fintype.card_le_of_injective e inj
  simp only [Fintype.card_fin] at bad
  exact Nat.not_succ_le_self n bad

theorem no_common_projection_at_b :
    ∃ (I : Type) (J : I → SetIdeal ℕ), #I = boundingNumber ∧
      (∀ i, Admissible (J i) ∧ FSigma (J i) ∧ (J i).dual.IsCountablyGenerated) ∧
      ¬ ∃ q : ℕ → ℕ, FiniteToOne q ∧ ∀ i, (J i).pushforward q = finiteSet ℕ := by
  obtain ⟨f,mono,_,unb⟩ := increasing_unbounded_family
  let x (i : boundingNumber.ord.ToType) (n : ℕ) := f i n + n
  have inc (i) : StrictMono (x i) := fun m n lt =>
    add_lt_add_of_le_of_lt (mono i lt.le) lt
  let J (i) := (finiteSet ℕ).localize (· ∈ range (x i))
  refine ⟨boundingNumber.ord.ToType,J,mk_ord_toType _,fun i =>
    ⟨⟨?_,?_⟩,finiteSet_localize_fsigma _,finiteSet_localize_countablyGenerated _⟩,?_⟩
  · intro small
    exact infinite_range_of_injective (inc i).injective
      ((show {n : ℕ | True ∧ n ∈ range (x i)}.Finite from small).subset fun _ h => ⟨trivial,h⟩)
  · intro n
    exact (finite_singleton n).subset fun _ h => h.1
  rintro ⟨q,fin,eq⟩
  obtain ⟨g,bound⟩ := fin.bound_cofinite_images
  obtain ⟨i,large⟩ := unb g
  have cofin : ((range (q ∘ x i))ᶜ).Finite := by
    change (finiteSet ℕ).Small (· ∈ (range (q ∘ x i))ᶜ)
    rw [← eq i]
    change ((q ⁻¹' (range (q ∘ x i))ᶜ) ∩ range (x i)).Finite
    apply (finite_empty : (∅ : Set ℕ).Finite).subset
    rintro _ ⟨out,n,rfl⟩
    exact (out ⟨n,rfl⟩).elim
  obtain ⟨N,tail⟩ := bound _ (inc i) cofin
  obtain ⟨n,hn,lt⟩ := large.exists_gt N
  exact (show g n < f i n from hn).not_ge ((Nat.le_add_right _ _).trans (tail n lt.le))

theorem common_projection_threshold :
    IsLeast {κ : Cardinal.{0} | ∃ (I : Type) (J : I → SetIdeal ℕ), #I = κ ∧
      (∀ i, Admissible (J i) ∧ FSigma (J i)) ∧
      ¬ ∃ q : ℕ → ℕ, FiniteToOne q ∧ ∀ i, (J i).pushforward q = finiteSet ℕ}
      boundingNumber := by
  constructor
  · obtain ⟨I,J,card,good,fail⟩ := no_common_projection_at_b
    exact ⟨I,J,card,fun i => ⟨(good i).1,(good i).2.1⟩,fail⟩
  rintro κ ⟨I,J,rfl,good,fail⟩
  apply le_of_not_gt
  intro small
  obtain ⟨q,_,fin,eq⟩ := common_fin_rb_of_fsigma J small
    (fun i => (good i).1) (fun i => (good i).2)
  exact fail ⟨q,fin,eq⟩

end InfinitaryCombinatorics.SetIdeal
