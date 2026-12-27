import Formalizations.CHBracket.Capacity

/-!
# Hereditary size below the successor of a measurable

The transitive class is described by small transitive covers. A set
of at most κ members of the class again belongs to the class.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Cardinal Filter
open scoped Classical

namespace Reflection
variable {κ : Cardinal.{0}} {x y : Z}

def Light (κ : Cardinal.{0}) (x : Z) : Prop :=
  ∃ s : Set Z, Fits κ s ∧ x ∈ s ∧ ∀ a ∈ s, ∀ b ∈ a, b ∈ s

theorem Light.down (h : Light κ x) (e : y ∈ x) : Light κ y := by
  obtain ⟨s,l,m,t⟩ := h
  exact ⟨s,l,t _ m _ e,t⟩

theorem Light.size (h : Light κ x) : Fits κ ↥x := by
  obtain ⟨s,l,m,t⟩ := h
  exact Fits.sub (s := x.toSet) l (t _ m)

theorem fits_iff : Fits κ ↥x ↔ x.card ≤ κ := by
  unfold Fits
  rw [ZFSet.cardinalMk_coe_sort,Cardinal.lift_le]

theorem Light.card (h : Light κ x) : x.card ≤ κ := fits_iff.mp h.size

variable (l : ℵ₀ ≤ κ)
include l

theorem members (size : Fits κ ↥x) (h : ∀ y ∈ x, Light κ y) : Light κ x := by
  choose s small mem closed using fun i : ↥x => h i.val i.property
  refine ⟨{x} ∪ ⋃ i, s i,Fits.plus l (Fits.single l _) (Fits.bunch l size s small),.inl rfl,?_⟩
  intro a ha b hb
  right
  rcases ha with e|ha
  · obtain rfl : a = x := e
    exact mem_iUnion.mpr ⟨⟨_,hb⟩,mem ⟨_,hb⟩⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp ha
  exact mem_iUnion.mpr ⟨i,closed i _ hi _ hb⟩

theorem Light.sub (h : Light κ x) (e : y ⊆ x) : Light κ y :=
  members l (fits_iff.mpr ((ZFSet.card_mono e).trans h.card)) (fun _ m => h.down (e m))

theorem light_ord {α : Ordinal.{0}} (a : α.card ≤ κ) : Light κ α.toZFSet := by
  have sz : Fits κ ↥α.toZFSet := fits_iff.mpr ((Ordinal.card_toZFSet _).trans_le a)
  refine ⟨{α.toZFSet} ∪ α.toZFSet.toSet,Fits.plus l (Fits.single l _) sz,.inl rfl,?_⟩
  rintro x (e|m) y h
  · obtain rfl : x = α.toZFSet := e
    exact .inr h
  exact .inr ((ZFSet.isOrdinal_toZFSet α).isTransitive.subset_of_mem m h)

theorem light_k : Light κ (K κ) := light_ord l (card_ord κ).le

theorem light_empty : Light κ ∅ := (light_k l).sub l (ZFSet.empty_subset _)

theorem Light.insert (h : Light κ x) (m : Light κ y) : Light κ (Insert.insert x y) := by
  refine members l (fits_iff.mpr (ZFSet.card_insert_le.trans
    ((add_le_add m.card (one_le_aleph0.trans l)).trans_eq (add_eq_self l)))) ?_
  intro z hz
  rcases ZFSet.mem_insert_iff.mp hz with rfl|a
  · exact h
  exact m.down a

theorem Light.pair (h : Light κ x) (m : Light κ y) : Light κ (ZFSet.pair x y) :=
  (h.insert l (light_empty l)).insert l
    ((h.insert l (m.insert l (light_empty l))).insert l (light_empty l))

theorem light_range {T : Type 1} [Small.{0} T] {f : T → Z} (b : Fits κ T)
    (h : ∀ i, Light κ (f i)) : Light κ (ZFSet.range f) := by
  refine members l ?_ ?_
  · unfold Fits
    rw [ZFSet.cardinalMk_coe_sort]
    simpa only [lift_id'] using (ZFSet.lift_card_range_le (f := f)).trans (by simpa using b)
  intro y hy
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hy
  exact h i

theorem light_sequence {T : Type} {f : T → Z} (b : #T ≤ κ)
    (h : ∀ i, Light κ (f i)) : Light κ (ZFSet.range f) := by
  refine members l (fits_iff.mpr ?_) ?_
  · simpa only [lift_id] using ZFSet.lift_card_range_le (f := f) |>.trans (by simpa using b)
  intro y hy
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hy
  exact h i

end Reflection

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
