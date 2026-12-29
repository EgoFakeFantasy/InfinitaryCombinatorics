import InfinitaryCombinatorics.MAD.CantorAvoidance
import InfinitaryCombinatorics.MAD.FiniteTraceCore
import InfinitaryCombinatorics.Invariants.Category
import InfinitaryCombinatorics.Invariants.Groupwise

/-!
# A common infinite set and injectivity on a Cantor copy

The map need only be injective on the finite supports. At each level
the finitely many zero extensions share a large positive coordinate.
Finitely many other coordinates distinguish them. A sufficiently long
zero gap makes all those tests persist, by continuity.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Invariants

namespace CantorCommon

private def gap (m r : ℕ) (x : ℕ → Bool) : Prop :=
  ∀ i, m ≤ i → i < r → x i = false

private theorem layer {q : (ℕ → Bool) → ℕ → Bool} (cont : Continuous q)
    (one : InjOn q FiniteOnes) {T : Set (Set ℕ)} (cen : R0.Centered T)
    (mem : ∀ x ∈ FiniteOnes, {n | q x n = true} ∈ T) (m : ℕ) :
    ∃ j r : ℕ, m ≤ j ∧ ∀ x, gap m r x → q x j = true ∧
      ∀ y, gap m r y → q x = q y → ∀ i < m, x i = y i := by
  classical
  let pad (u : Fin m → Bool) (i : ℕ) := if hi : i < m then u ⟨i,hi⟩ else false
  have fin (u) : pad u ∈ FiniteOnes := by
    apply (finite_Iio m).subset
    intro i hi
    change pad u i = true at hi
    by_contra h
    simp [pad,show ¬ i < m from h] at hi
  let row (u : Fin m → Bool) := {n | q (pad u) n = true}
  have common := cen (range row) (range_subset_iff.mpr fun u => mem _ (fin u))
    (finite_range _) ⟨_,mem_range_self (fun _ => false)⟩
  obtain ⟨j,hj,out⟩ := (common.sdiff (finite_Iio m)).nonempty
  have atj (u) : q (pad u) j = true := mem_iInter₂.mp hj _ (mem_range_self u)
  have distinguish (u v : Fin m → Bool) :
      ∃ k : ℕ, q (pad u) k = q (pad v) k → pad u = pad v := by
    by_contra! fail
    have eq : q (pad u) = q (pad v) := funext fun i => (fail i).1
    exact (fail 0).2 (one (fin u) (fin v) eq)
  choose k test using distinguish
  let L := insert j (range fun z : (Fin m → Bool) × (Fin m → Bool) => k z.1 z.2)
  have few : L.Finite := (finite_range _).insert j
  let := few.fintype
  have localTest (z : (Fin m → Bool) × L) :
      ∃ r : ℕ, PiNat.cylinder (pad z.1) r ⊆
        {x | q x z.2.val = q (pad z.1) z.2.val} := by
    have hc : Continuous (fun x => q x z.2.val) := (continuous_apply _).comp cont
    exact Cichon.cylinder_inside
      ((isOpen_discrete ({q (pad z.1) z.2.val} : Set Bool)).preimage hc) rfl
  choose radius valid using localTest
  obtain ⟨r,bound⟩ := (finite_range radius).bddAbove
  let cut (x : ℕ → Bool) (i : Fin m) := x i.val
  have read (x) (hx : gap m r x) (a : ℕ) (ha : a ∈ L) :
      q x a = q (pad (cut x)) a := by
    let z : (Fin m → Bool) × L := ⟨cut x,a,ha⟩
    refine valid z (show x ∈ PiNat.cylinder (pad z.1) (radius z) from ?_)
    intro i hi
    change x i = pad (cut x) i
    by_cases lt : i < m
    · simp [pad,cut,lt]
    simp only [pad,dite_eq_right lt]
    exact hx i (le_of_not_gt lt) (hi.trans_le (bound (mem_range_self z)))
  refine ⟨j,r,le_of_not_gt out,fun x hx =>
    ⟨(read x hx j (mem_insert _ _)).trans (atj _),?_⟩⟩
  intro y hy eq i hi
  have mark : k (cut x) (cut y) ∈ L := Or.inr ⟨⟨cut x,cut y⟩,rfl⟩
  have same := test (cut x) (cut y)
    ((read x hx _ mark).symm.trans ((congrFun eq _).trans (read y hy _ mark)))
  simpa only [pad,cut,dite_eq_left hi] using congrFun same i

end CantorCommon

/-- On a sparse coordinate copy the whole image is injective and has
an infinite common intersection. Finite supports are preserved exactly. -/
theorem cantor_common {q : (ℕ → Bool) → ℕ → Bool} (cont : Continuous q)
    (one : InjOn q FiniteOnes) {T : Set (Set ℕ)} (cen : R0.Centered T)
    (mem : ∀ x ∈ FiniteOnes, {n | q x n = true} ∈ T) :
    ∃ (D : Set ℕ) (d : (ℕ → Bool) → ℕ → Bool), D.Infinite ∧
      Continuous d ∧ Function.Injective (q ∘ d) ∧
      (∀ x, d x ∈ FiniteOnes ↔ x ∈ FiniteOnes) ∧
      ∀ x, D ⊆ {n | q (d x) n = true} := by
  choose j r large step using CantorCommon.layer cont one cen mem
  obtain ⟨p,hp,_,next⟩ := thin_gaps (infinite_univ : (univ : Set ℕ).Infinite)
    (fun i => r (i + 1))
  obtain ⟨d,hd,inj,supp,fin⟩ := cantor_copy_on hp.injective
  have gap (x : ℕ → Bool) (n : ℕ) :
      CantorCommon.gap (p n + 1) (r (p n + 1)) (d x) := by
    intro i lo hi
    cases bit : d x i with
    | false => rfl
    | true =>
      have hi' : i ∈ {k | d x k = true} := bit
      rw [supp] at hi'
      obtain ⟨m,_,rfl⟩ := hi'
      have lt : n < m := hp.lt_iff_lt.mp lo
      exact ((hi.trans (next n)).not_ge (hp.monotone (Nat.succ_le_of_lt lt))).elim
  let f (n : ℕ) := j (p n + 1)
  refine ⟨range f,d,?_,hd,?_,fin,?_⟩
  · intro hf
    obtain ⟨b,hb⟩ := hf.bddAbove
    exact (Nat.lt_succ_of_le (hp.id_le b)).not_ge
      ((large (p b + 1)).trans (hb (mem_range_self b)))
  · intro x y eq
    apply inj
    funext i
    exact (step _ _ (gap x i)).2 _ (gap y i) eq i (Nat.lt_succ_of_le (hp.id_le i))
  intro x k hk
  obtain ⟨n,rfl⟩ := hk
  exact (step _ _ (gap x n)).1

end InfinitaryCombinatorics.MADTheory
