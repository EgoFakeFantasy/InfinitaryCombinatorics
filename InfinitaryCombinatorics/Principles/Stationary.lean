import InfinitaryCombinatorics.Filters.Duality
import InfinitaryCombinatorics.Foundations.OrdinalLadders

/-! Normality and completeness of NS, and guessing on an arbitrary stationary
domain. Use κ.ord.ToType for the well-order of a cardinal κ. -/
namespace InfinitaryCombinatorics
open Set Cardinal
universe u
variable {X : Type u} [LinearOrder X]

namespace Stationary
variable [WellFoundedLT X]
variable (hc : Order.cof X ≠ ℵ₀)

theorem positive_iff (s : Set X) :
    SetIdeal.Positive (PcfProject.nonstationaryIdeal X hc) s ↔ Stationary s := by
  change (¬ PcfProject.Nonstationary s) ↔ PcfProject.Stationary s
  rw [PcfProject.nonstationary_iff_not_stationary, not_not]

theorem ns_complete :
    SetIdeal.CompleteBelow (PcfProject.nonstationaryIdeal X hc) (Order.cof X) := by
  intro ι hi f hf
  exact PcfProject.nonstationary_iUnion_of_small hc (by simpa using hi) (S := f) hf

theorem ns_normal (h : ∀ x : X, #(Iic x) < Order.cof X) :
    SetIdeal.Normal (PcfProject.nonstationaryIdeal X hc) := by
  intro f hf
  have hn (i : X) : PcfProject.Nonstationary (f i) := hf i
  choose C hC ha using hn
  have hs : PcfProject.SmallInitialSegments (alpha := X) := fun i => by simpa using h i
  refine ⟨_, PcfProject.diagonalClubHypothesis_of_small_initial_segments hc hs C hC, ?_⟩
  rintro x hx ⟨i, hix, hm⟩
  exact ha i x (hx i hix) hm

include hc in
theorem press_down (h : ∀ x : X, #(Iic x) < Order.cof X)
    {s : Set X} (hs : Stationary s) {f : X → X} (hf : ∀ x ∈ s, f x < x) :
    ∃ i, Stationary {x | x ∈ s ∧ f x = i} := by
  obtain ⟨i, hi⟩ := SetIdeal.pressing_down _ (ns_normal hc h) ((positive_iff hc s).mpr hs) hf
  exact ⟨i, (positive_iff hc _).mp hi⟩

include hc in
theorem stationary_fiber {s : Set X} (hs : Stationary s)
    {Y : Type u} (c : X → Y) (hy : #Y < Order.cof X) :
    ∃ y, Stationary {x | x ∈ s ∧ c x = y} := by
  obtain ⟨y, h⟩ := SetIdeal.positive_fiber _ (ns_complete hc) ((positive_iff hc s).mpr hs) c hy
  exact ⟨y, (positive_iff hc _).mp h⟩

end Stationary

def DiamondOn (s : Set X) : Prop :=
  ∃ d : X → Set X, (∀ x, d x ⊆ Iio x) ∧
    ∀ a : Set X, Stationary {x | x ∈ s ∧ d x = a ∩ Iio x}

theorem DiamondOn.stationary {s : Set X} (h : DiamondOn s) : Stationary s := by
  obtain ⟨_, _, hd⟩ := h
  exact (hd ∅).mono (fun _ hx => hx.1)

theorem DiamondOn.inter_club [WellFoundedLT X] {s C : Set X} (h : DiamondOn s) (hC : IsClub C)
    (hc : Order.cof X ≠ ℵ₀) : DiamondOn (s ∩ C) := by
  obtain ⟨d, hi, hd⟩ := h
  exact ⟨d, hi, fun a => ((hd a).inter_club hC hc).mono
    (fun _ hx => ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩)⟩

/-- Distinct targets have bounded common guessing points. -/
theorem guess_overlap_bounded {a b : Set X} (hab : a ≠ b) (d : X → Set X) :
    ∃ y, ∀ x, d x = a ∩ Iio x → d x = b ∩ Iio x → x ≤ y := by
  obtain ⟨y, hy⟩ : ∃ y, ¬ (y ∈ a ↔ y ∈ b) := by
    by_contra! h
    exact hab (Set.ext h)
  refine ⟨y, fun x ha hb => le_of_not_gt fun h => hy ?_⟩
  have he := Set.ext_iff.mp (ha.symm.trans hb) y
  simpa only [mem_inter_iff, mem_Iio, h, and_true] using he

/-- A diamond sequence can code every subset of each bounded initial segment. -/
theorem DiamondOn.power_bound [NoMaxOrder X] {s : Set X} (h : DiamondOn s) (y : X) :
    2 ^ #(Iic y) ≤ #X := by
  classical
  obtain ⟨d, _, hd⟩ := h
  obtain ⟨z, hz⟩ := exists_gt y
  have hex (a : Set (Iic y)) : ∃ x : X, (Subtype.val ⁻¹' d x : Set (Iic y)) = a := by
    obtain ⟨x, ⟨_, he⟩, hx⟩ := hd (Subtype.val '' a) (Ici z) (PcfProject.isClub_Ici z)
    refine ⟨x, ?_⟩
    ext i
    have hi : i.val < x := (i.property.trans_lt hz).trans_le hx
    rw [he]
    simp only [mem_preimage, mem_inter_iff, mem_Iio, hi, and_true,
      Subtype.val_injective.mem_set_image]
  choose f hf using hex
  rw [← mk_set]
  apply mk_le_of_injective (f := f)
  intro a b he
  rw [← hf a, he, hf b]

end InfinitaryCombinatorics
