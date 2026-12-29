import InfinitaryCombinatorics.MAD.LowerPlate

/-!
# Combining local schedules with rows for dispersed tests

There may be many blocks, but any position belongs to at most 𝔟 of
them. A test of type ω₁ not already caught in one block is handled by
an extra list placed at an injectively assigned position.
-/

namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal Invariants PCF
open scoped Ordinal
variable {I M : Type} {Y : Set SIndex}

theorem few_blocks {W : I → Set SIndex}
    (uniq : ∀ i j x, x ∈ W i → x ∈ W j → i = j)
    (x : SIndex) : #{i | x ∈ W i} ≤ boundingNumber :=
  (mk_le_one_iff_set_subsingleton.mpr (fun _ a _ c => uniq _ _ x a c)).trans
    (one_lt_aleph0.trans aleph0_lt_boundingNumber).le

theorem assemble_plate (b : boundingNumber = ℵ₁) (W : I → Set SIndex)
    (sub : ∀ i, W i ⊆ Y) (few : ∀ x, #{i | x ∈ W i} ≤ boundingNumber)
    (blocks : ∀ i, Parallel (W i))
    (seat : M → SIndex) (inj : Function.Injective seat) (Q : M → Set (Set SIndex))
    (num : ∀ m, #(Q m) ≤ boundingNumber)
    (shape : ∀ m, ∀ Z ∈ Q m, Z ⊆ Iio (seat m) ∧ OT Z = ω)
    (spread : ∀ X ⊆ Y, OT X = (ℵ₁ : Cardinal.{0}).ord →
      (∀ i, #(X ∩ W i : Set SIndex) < boundingNumber) →
      ∃ m, seat m ∈ Y ∧ (∃ t ∈ X, seat m < t) ∧ ∃ Z ∈ Q m, (Z ∩ X).Infinite) :
    Parallel Y := by
  classical
  choose L size row hit using blocks
  let R := Function.extend seat Q (fun _ => ∅)
  have at_seat (m) : R (seat m) = Q m := inj.extend_apply _ _ m
  let T (x : SIndex) := ⋃ i : {i | x ∈ W i}, L i.val x
  refine ⟨fun x => T x ∪ R x,?_,?_,?_⟩
  · intro x _
    have localSize : #(T x) ≤ boundingNumber :=
      union_bound aleph0_lt_boundingNumber.le (few x) _ (fun i => size i.val x i.property)
    have extra : #(R x) ≤ boundingNumber := by
      by_cases hx : x ∈ range seat
      · obtain ⟨m,rfl⟩ := hx
        rw [at_seat]
        exact num m
      simp [show R x = ∅ from Function.extend_apply' _ _ _ hx]
    exact (mk_union_le _ _).trans ((add_le_add localSize extra).trans_eq
      (add_eq_self aleph0_lt_boundingNumber.le))
  · rintro x _ Z (hZ | hZ)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hZ
      exact row i.val x i.property Z hi
    by_cases hx : x ∈ range seat
    · obtain ⟨m,rfl⟩ := hx
      rw [at_seat] at hZ
      exact shape m Z hZ
    simp [show R x = ∅ from Function.extend_apply' _ _ _ hx] at hZ
  intro A inc many
  obtain ⟨X,into,ot⟩ := sample_aleph_one (b.ge.trans many)
  by_cases concentrated : ∃ i, boundingNumber ≤ #(X ∩ W i : Set SIndex)
  · obtain ⟨i,large⟩ := concentrated
    obtain ⟨x,hx,⟨t,ht,lt⟩,Z,hZ,inf⟩ := hit i _ inter_subset_right large
    exact ⟨x,sub i hx,⟨t,into ht.1,lt⟩,Z,Or.inl (mem_iUnion.mpr ⟨⟨i,hx⟩,hZ⟩),
      inf.mono (inter_subset_inter_right _ (inter_subset_left.trans into))⟩
  push Not at concentrated
  obtain ⟨m,hm,⟨t,ht,lt⟩,Z,hZ,inf⟩ := spread X (into.trans inc) ot concentrated
  refine ⟨seat m,hm,⟨t,into ht,lt⟩,Z,Or.inr ?_,
    inf.mono (inter_subset_inter_right _ into)⟩
  rw [at_seat]
  exact hZ

/-- A row of order type ω that hits a test of type ω₁ infinitely is
entirely below a single point of the test. -/
theorem row_below_test {X Z : Set SIndex} (ot : OT X = (ℵ₁ : Cardinal.{0}).ord)
    (row : OT Z = ω) (inf : (Z ∩ X).Infinite) : ∃ x ∈ X, Z ⊆ Iio x := by
  have co : IsCofinal ((Subtype.val : Z → SIndex) ⁻¹' X) := by
    intro z
    by_contra! bad
    have sub : Z ∩ X ⊆ Subtype.val '' Iio z := by
      intro y hy
      exact ⟨⟨y,hy.1⟩,bad ⟨y,hy.1⟩ hy.2,rfl⟩
    have small : #(Iio z) < ℵ₀ := by
      refine lt_ord.mp (show Ordinal.typein LT.lt z < (ℵ₀ : Cardinal.{0}).ord from ?_)
      rw [ord_aleph0]
      exact (Ordinal.typein_lt_type LT.lt z).trans_eq row
    exact (aleph0_le_mk_set.mpr inf).not_gt
      ((mk_le_mk_of_subset sub).trans_lt (mk_image_le.trans_lt small))
  let U := (Subtype.val : X → SIndex) ⁻¹' Z
  have few : #U ≤ ℵ₀ := (mk_preimage_of_injective _ _ Subtype.val_injective).trans_eq
    ((congrArg Ordinal.card row).trans Ordinal.card_omega0)
  have cf : Order.cof X = ℵ₁ :=
    (Ordinal.cof_type X).symm.trans ((congrArg Ordinal.cof ot).trans isRegular_aleph_one.cof_ord)
  obtain ⟨x,hx⟩ := not_isCofinal_iff.mp (show ¬ IsCofinal U from
    fun h => aleph0_lt_aleph_one.not_ge (cf.ge.trans ((Order.cof_le h).trans few)))
  refine ⟨x.val,x.property,fun z hz => ?_⟩
  obtain ⟨w,hw,le⟩ := co ⟨z,hz⟩
  exact (show z ≤ w.val from le).trans_lt (hx ⟨w.val,hw⟩ w.property)

end InfinitaryCombinatorics.MADTheory.ShelahPlate
