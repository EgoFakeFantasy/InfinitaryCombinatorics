import InfinitaryCombinatorics.MAD.ModuloSupport
import InfinitaryCombinatorics.MAD.BlockWidth
import InfinitaryCombinatorics.MAD.OmegaStar

/-!
# Counting ultrafilter exceptions for eventually different selectors

A simultaneous finite set of hits needs at least as many distinct
points on some level. The number of bounded-width exceptions is thus
controlled by the number of active members, even at a singular continuum.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Filter Cardinal

namespace SelectorExceptions

variable {p : FreeUltra}

/-- Positive images of all large sets are preserved upon adjoining
precisely those generators whose inverse images are small for p. -/
theorem positive_image_iff {Y : Type*} {J : SetIdeal Y} {A : Set (Set Y)} {s : ℕ → Y}
    (base : ∀ H ∈ p.val, Positive J (s '' H)) :
    (∀ H ∈ p.val, Positive (generatedMod J A) (s '' H)) ↔
      ∀ b ∈ A, s ⁻¹' b ∉ p.val := by
  constructor
  · intro pos b hb large
    exact pos _ large ((generatedMod J A).subset_small (generatedMod_mem J hb)
      fun _ m => image_preimage_subset _ _ m)
  intro miss H large small
  obtain ⟨F,fin,sub,exc⟩ := (generatedMod_small J A _).mp small
  have away : ∀ᶠ i in (p.val : Filter ℕ), ∀ b ∈ F, s i ∉ b :=
    fin.eventually_all.mpr fun b hb => Ultrafilter.compl_mem_iff_notMem.mpr (miss b (sub hb))
  apply base (H ∩ {i | ∀ b ∈ F, s i ∉ b}) (inter_mem large away)
  apply J.subset_small exc
  rintro _ ⟨i,⟨hi,out⟩,rfl⟩
  refine ⟨mem_image_of_mem _ hi,?_⟩
  rintro ⟨b,hb,mem⟩
  exact out b hb mem

theorem not_inIdeal_iff {Y : Type*} {A : Set (Set Y)} {s : ℕ → Y}
    (inj : Function.Injective s) :
    (∀ H ∈ p.val, ¬ InIdeal A (s '' H)) ↔ ∀ b ∈ A, s ⁻¹' b ∉ p.val := by
  have base (H) (h : H ∈ p.val) : Positive (PcfProject.Ideal.finiteSet Y) (s '' H) :=
    (FreeUltra.infinite (p := p) h).image inj.injOn
  have ht := positive_image_iff (A := A) (p := p) (s := s) base
  rw [generatedMod_fin] at ht
  exact ht

variable {X : Type} {s : X → ℕ → ℕ} {P : ℕ → Set ℕ} {A B : Set (Set ℕ)}

/-- A width bound r allows at most r distinct paths to hit b on large sets. -/
theorem hits_le (p : FreeUltra) (mem : ∀ x k, s x k ∈ P k)
    (sep : ∀ x y, x ≠ y → ∀ᶠ k in atTop, s x k ≠ s y k)
    {b : Set ℕ} {r : ℕ} (bound : ∀ k, (b ∩ P k).encard ≤ r) :
    {x | s x ⁻¹' b ∈ p.val}.encard ≤ r := by
  apply le_of_not_gt
  intro high
  rw [← ENat.natCast_add_one_le_iff,← Nat.cast_succ] at high
  obtain ⟨F,sub,card⟩ := exists_subset_encard_eq high
  have fin := finite_of_encard_eq_coe card
  have hit : ∀ᶠ k in (p.val : Filter ℕ), ∀ x ∈ F, s x k ∈ b :=
    fin.eventually_all.mpr fun _ hx => sub hx
  have inj : ∀ᶠ k in atTop, ∀ x ∈ F, ∀ y ∈ F, s x k = s y k → x = y := by
    refine fin.eventually_all.mpr fun x _ => fin.eventually_all.mpr fun y _ => ?_
    by_cases eq : x = y
    · exact Eventually.of_forall fun _ _ => eq
    exact (sep x y eq).mono fun _ ne h => (ne h).elim
  obtain ⟨k,hk,dist⟩ := (hit.and (inj.filter_mono p.property)).exists
  have maps : MapsTo (fun x => s x k) F (b ∩ P k) := fun x hx => ⟨hk x hx,mem x k⟩
  have le := (encard_le_encard_of_injOn maps (fun x hx y hy => dist x hx y hy)).trans (bound k)
  rw [card,Nat.cast_le] at le
  exact Nat.not_succ_le_self r le

/-- Only generators hit on a large set by some path need to belong to B. -/
theorem bounded_hits_lt (mem : ∀ x k, s x k ∈ P k)
    (sep : ∀ x y, x ≠ y → ∀ᶠ k in atTop, s x k ≠ s y k)
    (active : ∀ b ∈ A, ∀ x, s x ⁻¹' b ∈ p.val → b ∈ B) (small : #B < 𝔠) :
    #{x | ∃ b ∈ A, (blockWidth P).Small (· ∈ b) ∧ s x ⁻¹' b ∈ p.val} < 𝔠 := by
  let E (b : B) := {x | (blockWidth P).Small (· ∈ b.val) ∧ s x ⁻¹' b.val ∈ p.val}
  have fin (b : B) : (E b).Finite := by
    by_cases h : (blockWidth P).Small (· ∈ b.val)
    · obtain ⟨r,hr⟩ := h
      exact (finite_of_encard_le_coe (hits_le p mem sep (b := b.val) (r := r) hr)).subset
        fun _ hx => hx.2
    exact finite_empty.subset fun _ hx => (h hx.1).elim
  suffices bound : #(⋃ b, E b) < 𝔠 by
    refine (mk_le_mk_of_subset ?_).trans_lt bound
    rintro x ⟨b,hb,narrow,hit⟩
    exact mem_iUnion.mpr ⟨⟨b,active b hb x hit⟩,narrow,hit⟩
  refine mk_iUnion_le_sum_mk.trans_lt ((sum_le_sum _ (fun _ : B => ℵ₀) ?_).trans_lt ?_)
  · exact fun b => le_aleph0_iff_set_countable.mpr (fin b).countable
  exact (sum_const' _ _).trans_lt (mul_lt_of_lt aleph0_lt_continuum.le small aleph0_lt_continuum)

/-- Old traces are counted on the same ultrafilter as the selector hits. -/
theorem old_traces_lt {C : FinSequence ℕ} {I : Set ℕ} {t : X → Set ℕ}
    (inj : Function.Injective t) (large : ∀ x, t x ∈ p.val)
    (small : #{b ∈ A | R0.trace C b ∈ p.val} < 𝔠) :
    #{x | ∃ b ∈ A, t x = I ∩ R0.trace C b} < 𝔠 := by
  let S := {x | ∃ b ∈ A, t x = I ∩ R0.trace C b}
  have inc : t '' S ⊆ (fun b => I ∩ R0.trace C b) '' {b ∈ A | R0.trace C b ∈ p.val} := by
    rintro _ ⟨x,⟨b,hb,eq⟩,rfl⟩
    have sub : t x ⊆ R0.trace C b := by rw [eq]; exact inter_subset_right
    exact ⟨b,⟨hb,mem_of_superset (f := (p.val : Filter ℕ)) (large x) sub⟩,eq.symm⟩
  have bound := (mk_le_mk_of_subset inc).trans_lt (mk_image_le.trans_lt small)
  rwa [Cardinal.mk_image_eq inj] at bound

end SelectorExceptions
end InfinitaryCombinatorics.MADTheory
