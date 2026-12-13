/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
Modified for InfinitaryCombinatorics, Lean 4.30. See docs/TopologyByExample.md.
-/
import InfinitaryCombinatorics.Principles.Diamond

/-! Fleissner's system guessing principle, adapted from the definition in
CompactHausdorffBatch13WatsonFleissner. The height is a fixed well order. -/
namespace InfinitaryCombinatorics.TBE
open Set Cardinal
universe u
variable {X : Type u} [LinearOrder X]

structure IsStationarySystem (S : (X → X) → Set X) : Prop where
  stationary : ∀ f, Stationary (S f)
  coherent : ∀ f g α, (∀ β < α, f β = g β) → (α ∈ S f ↔ α ∈ S g)

def SystemDiamond (X : Type u) [LinearOrder X] : Prop :=
  ∀ S : (X → X) → Set X, IsStationarySystem S →
    ∃ g : (α : X) → Iio α → X,
      ∀ f : X → X, Stationary {α | α ∈ S f ∧ ∀ β : Iio α, f β.val = g α β}

abbrev DiamondForStationarySystemsAt (κ : Cardinal.{u}) := SystemDiamond κ.ord.ToType

/-- The two-valued special case for stationary systems of subsets. -/
theorem SystemDiamond.guess [Nontrivial X] (hd : SystemDiamond X)
    (S : Set X → Set X) (hs : ∀ A, Stationary (S A))
    (hc : ∀ A B : Set X, ∀ x, A ∩ Iio x = B ∩ Iio x → (x ∈ S A ↔ x ∈ S B)) :
    ∃ d : X → Set X, (∀ x, d x ⊆ Iio x) ∧
      ∀ A, Stationary {x | x ∈ S A ∧ d x = A ∩ Iio x} := by
  classical
  obtain ⟨a,b,hab⟩ := exists_pair_ne X
  let decode (f : X → X) := {i | f i = a}
  have hsys : IsStationarySystem (fun f => S (decode f)) := by
    refine ⟨fun _ => hs _, fun f g x h => hc _ _ _ ?_⟩
    ext i
    by_cases hi : i < x
    · simp [decode, hi, h i hi]
    · simp [hi]
  obtain ⟨g,hg⟩ := hd _ hsys
  refine ⟨fun x => {i | ∃ hi : i < x, g x ⟨i,hi⟩ = a},
    fun _ _ h => h.elim (fun hi _ => hi), fun A => ?_⟩
  let f : X → X := fun i => if i ∈ A then a else b
  have he : decode f = A := by ext i; simp [decode,f,hab.symm]
  apply (hg f).mono
  rintro x ⟨hx,hg'⟩
  refine ⟨by rwa [← he], ?_⟩
  ext i
  constructor
  · rintro ⟨hi,hi'⟩
    have hfi : f i = a := (hg' ⟨i,hi⟩).trans hi'
    exact ⟨by simpa [f,hab.symm] using hfi,hi⟩
  · intro h
    exact ⟨h.2,(hg' ⟨i,h.2⟩).symm.trans (if_pos h.1)⟩

theorem SystemDiamond.on_stationary [Nontrivial X] (hd : SystemDiamond X)
    {S : Set X} (hs : Stationary S) : DiamondOn S :=
  hd.guess (fun _ => S) (fun _ => hs) (fun _ _ _ _ => Iff.rfl)

/-- A club of correct lists (diamond star) suffices for diamond on
every stationary domain. The candidates are bounded subsets. -/
def DiamondStar (X : Type u) [LinearOrder X] : Prop :=
  ∃ L : X → Set (Set X), (∀ x, #(L x) ≤ #(Iio x)) ∧
    (∀ x, ∀ a ∈ L x, a ⊆ Iio x) ∧
    ∀ A : Set X, ∃ C, IsClub C ∧ ∀ x ∈ C, A ∩ Iio x ∈ L x

theorem DiamondStar.on_stationary [Infinite X] [WellFoundedLT X] [NoMaxOrder X]
    (hd : DiamondStar X) (hc : Order.cof X ≠ ℵ₀) (hi : ∀ x : X, #(Iic x) < Order.cof X)
    {S : Set X} (hs : Stationary S) : DiamondOn S := by
  obtain ⟨L,hsize,_,hg⟩ := hd
  apply diamond_of_small_lists hc hi L hsize
  intro A
  obtain ⟨C,hC,h⟩ := hg A
  exact (hs.inter_club hC hc).mono fun x hx => ⟨hx.1,h x hx.2⟩

end InfinitaryCombinatorics.TBE
