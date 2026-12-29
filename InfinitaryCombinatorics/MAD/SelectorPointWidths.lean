import InfinitaryCombinatorics.MAD.SelectorExceptions
import InfinitaryCombinatorics.MAD.SelectorTree

/-!
# Width and exception counts at a fixed ultrafilter

A width bound on a large set of levels suffices for the same finite
exception count as a bound on every level.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Filter Cardinal

/-- On disjoint levels, discard the part of the target on levels where
its width bound fails. Every large hit set remains large. -/
theorem SelectorExceptions.hits_le_on_large {X : Type} {s : X → ℕ → ℕ} {P : ℕ → Set ℕ}
    {q : FreeUltra} (dis : Pairwise (fun i j => Disjoint (P i) (P j)))
    (mem : ∀ x k, s x k ∈ P k)
    (sep : ∀ x y, x ≠ y → ∀ᶠ k in atTop, s x k ≠ s y k)
    {b : Set ℕ} {r : ℕ} (bound : {k | (b ∩ P k).encard ≤ r} ∈ q.val) :
    {x | s x ⁻¹' b ∈ q.val}.encard ≤ r := by
  let L := {k | (b ∩ P k).encard ≤ r}
  let D := b ∩ ⋃ k ∈ L, P k
  have low (k) : (D ∩ P k).encard ≤ r := by
    by_cases good : k ∈ L
    · exact (encard_le_encard (inter_subset_inter (show D ⊆ b from inter_subset_left)
        (Subset.rfl : P k ⊆ P k))).trans good
    have empty : D ∩ P k = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro i ⟨⟨_,hi⟩,hk⟩
      obtain ⟨j,hj,hm⟩ := mem_iUnion₂.mp hi
      exact disjoint_left.mp (dis (show k ≠ j from fun e => good (e.symm ▸ hj))) hk hm
    simp [empty]
  refine (encard_le_encard ?_).trans (SelectorExceptions.hits_le q mem sep low)
  intro x hx
  exact mem_of_superset (f := (q.val : Filter ℕ))
    (inter_mem (show s x ⁻¹' b ∈ q.val from hx) bound)
    fun k hk => ⟨hk.1,mem_iUnion₂.mpr ⟨k,hk.2,mem x k⟩⟩

namespace SelectorTree

variable {C : FinSequence ℕ} {U A : Set (Set ℕ)} (T : SelectorTree C U)

theorem disjoint_points : Pairwise (fun i j => Disjoint (T.points i) (T.points j)) :=
  fun i j ne => (C.disjoint _ _ (T.mono.injective.ne ne)).mono
    (T.points_subset i) (T.points_subset j)

/-- Transport from the original block indices to the tree levels. -/
def levels (p : FreeUltra) (large : range T.n ∈ p.val) : FreeUltra :=
  ⟨p.val.comap T.mono.injective large,by
    change Filter.comap T.n (p.val : Filter ℕ) ≤ atTop
    have eq : Filter.comap T.n atTop = atTop :=
      comap_embedding_atTop (fun _ _ => T.mono.le_iff_le) (fun n => ⟨n,T.mono.id_le n⟩)
    exact (comap_mono p.property).trans_eq eq⟩

theorem mem_levels {p : FreeUltra} (large : range T.n ∈ p.val) (S : Set ℕ) :
    S ∈ (T.levels p large).val ↔ T.n '' S ∈ p.val :=
  Ultrafilter.mem_comap p.val T.mono.injective large

/-- The width tends to infinity along this particular ultrafilter. -/
def unboundedAt (p : FreeUltra) (A : Set (Set ℕ)) : Set (Set ℕ) :=
  {b ∈ A | ∀ r : ℕ, T.n '' {k | (r : ENat) < (b ∩ T.points k).encard} ∈ p.val}

theorem bounded_at {p : FreeUltra} (large : range T.n ∈ p.val) {b : Set ℕ}
    (hb : b ∈ A) (out : b ∉ T.unboundedAt p A) :
    ∃ r : ℕ, {k | (b ∩ T.points k).encard ≤ r} ∈ (T.levels p large).val := by
  have fail : ¬ ∀ r : ℕ, T.n '' {k | (r : ENat) < (b ∩ T.points k).encard} ∈ p.val :=
    fun h => out ⟨hb,h⟩
  obtain ⟨r,miss⟩ := not_forall.mp fail
  have low : ∀ᶠ k in ((T.levels p large).val : Filter ℕ), ¬ (r : ENat) < (b ∩ T.points k).encard :=
    Ultrafilter.compl_mem_iff_notMem.mpr (fun hit => miss ((T.mem_levels large _).mp hit))
  exact ⟨r,low.mono fun _ h => le_of_not_gt h⟩

/-- A cardinal bound on active old members is enough for all the
bounded-width exceptions. The chosen copy d can depend on p. -/
theorem bounded_exceptions {p : FreeUltra} (large : range T.n ∈ p.val)
    (small : #{b ∈ A | R0.trace C b ∈ p.val} < 𝔠)
    {d : (ℕ → Bool) → ℕ → Bool} (inj : Function.Injective d) :
    #{x | ∃ b ∈ A, b ∉ T.unboundedAt p A ∧ T.n '' (T.select (d x) ⁻¹' b) ∈ p.val} < 𝔠 := by
  let B := {b ∈ A | R0.trace C b ∈ p.val}
  let E (b : Set ℕ) := {x | b ∉ T.unboundedAt p A ∧ T.n '' (T.select (d x) ⁻¹' b) ∈ p.val}
  have fin (b : B) : (E b.val).Finite := by
    by_cases high : b.val ∈ T.unboundedAt p A
    · exact finite_empty.subset fun _ hx => (hx.1 high).elim
    obtain ⟨r,bound⟩ := T.bounded_at large b.property.1 high
    have cap := SelectorExceptions.hits_le_on_large
      (s := fun x => T.select (d x)) (b := b.val) (r := r) (q := T.levels p large)
      T.disjoint_points (fun x => T.select_mem (d x))
      (fun _ _ ne => T.eventually_ne (inj.ne ne)) bound
    exact (finite_of_encard_le_coe cap).subset fun _ h => (T.mem_levels large _).mpr h.2
  have card : (⨆ b : B, #(E b.val)) ≤ ℵ₀ :=
    ciSup_le' fun b => le_aleph0_iff_set_countable.mpr (fin b).countable
  have few : #(⋃ b ∈ B, E b) < 𝔠 :=
    (mk_biUnion_le E B).trans_lt (mul_lt_of_lt aleph0_le_continuum small
      (card.trans_lt aleph0_lt_continuum))
  refine (mk_le_mk_of_subset ?_).trans_lt few
  rintro x ⟨b,hb,out,hit⟩
  have active : R0.trace C b ∈ p.val := by
    refine mem_of_superset (f := (p.val : Filter ℕ)) hit ?_
    rintro _ ⟨k,hk,rfl⟩
    exact ⟨_,hk,T.select_block (d x) k⟩
  exact mem_iUnion₂.mpr ⟨b,⟨hb,active⟩,out,hit⟩

end SelectorTree
end InfinitaryCombinatorics.MADTheory
