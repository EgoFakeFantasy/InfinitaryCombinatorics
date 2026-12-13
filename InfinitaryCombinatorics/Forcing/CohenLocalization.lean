import InfinitaryCombinatorics.Forcing.CohenTail

/-! Boolean bounding and dominating numbers of eventual difference,
localization and anti-localization for Cohen products. These are
relational invariants. No maximal eventually different family is assumed. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

open Localization

abbrev NatSlot (h : ℕ → ℕ) := Slot (fun _ => ℕ) h

def different (_ a b : ℕ) := a ≠ b
def caught (h : ℕ → ℕ) (n a : ℕ) (b : NatSlot h n) := a ∈ b.val
def avoided (h : ℕ → ℕ) (n : ℕ) (a : NatSlot h n) (b : ℕ) := b ∉ a.val

theorem tail_ed : Tail different = MADTheory.ED := by
  rw [← byRows_ed]
  rfl

theorem tail_loc {h : ℕ → ℕ} (x : ℕ → ℕ) (s : ∀ n, NatSlot h n) :
    Tail (caught h) x s ↔ Catches x (slotsToSlalom s) := Iff.rfl

theorem tail_anti {h : ℕ → ℕ} (s : ∀ n, NatSlot h n) (x : ℕ → ℕ) :
    Tail (avoided h) s x ↔ Avoid (slotsToSlalom s) x :=
  (avoid_iff (s := slotsToSlalom s) (x := x)).symm

namespace Cohen
variable {I : Type}

private theorem next_digit {s : Finset ℕ} {a : ℕ} (ha : a ∈ s) : a ≠ s.sup id + 1 :=
  (lt_of_le_of_lt (Finset.le_sup (f := id) ha) (Nat.lt_succ_self _)).ne

private theorem values {D E : ℕ → Type} [∀ n, Countable (E n)]
    {R : ∀ n, D n → E n → Prop} {h : ℕ → ℕ}
    (fit : Fits R h) (grow : ∀ i, ∃ k, ∀ n ≥ k, i < h n)
    (code : ∀ n, ℕ → D n) (miss : ∀ n b, ∃ a, ¬ R n (code n a) b)
    (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    BoundingValue PartitionName PartitionName (tailValue (B := Algebra I) R) ℵ₁ ∧
    DominatingValue PartitionName PartitionName (tailValue (B := Algebra I) R) #I :=
  ⟨tail_bounding fit grow code miss big,tail_dominating fit grow code miss big pow⟩

theorem ed_values (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    BoundingValue PartitionName PartitionName (tailValue (B := Algebra I) different) ℵ₁ ∧
    DominatingValue PartitionName PartitionName (tailValue (B := Algebra I) different) #I := by
  refine values (h := id) ?_ (fun i => ⟨i+1,fun _ l => l⟩) (fun _ => id)
    (fun _ b => ⟨b,fun h => h rfl⟩) big pow
  exact fun _ F _ => ⟨F.sup id + 1,fun _ ha => next_digit ha⟩

theorem localization_values {h : ℕ → ℕ} (grow : ∀ i, ∃ k, ∀ n ≥ k, i < h n)
    (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    BoundingValue PartitionName PartitionName (tailValue (B := Algebra I) (caught h)) ℵ₁ ∧
    DominatingValue PartitionName PartitionName (tailValue (B := Algebra I) (caught h)) #I := by
  refine values (h := h) (fun _ F l => ⟨⟨F,l⟩,fun _ h => h⟩) grow
    (fun _ => id) (fun _ b => ⟨b.val.sup id + 1,fun e => next_digit e rfl⟩) big pow

theorem anti_localization_values {h : ℕ → ℕ} (pos : ∀ n, 0 < h n)
    (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    BoundingValue PartitionName PartitionName (tailValue (B := Algebra I) (avoided h)) ℵ₁ ∧
    DominatingValue PartitionName PartitionName (tailValue (B := Algebra I) (avoided h)) #I := by
  let single (n a : ℕ) : NatSlot h n := ⟨{a},by rw [Finset.card_singleton]; exact pos n⟩
  refine values (h := id) ?_ (fun i => ⟨i+1,fun _ l => l⟩) single
    (fun _ b => ⟨b,fun e => e (Finset.mem_singleton_self _)⟩) big pow
  intro n F _
  let s := F.biUnion Subtype.val
  refine ⟨s.sup id + 1,fun a ha hb => ?_⟩
  exact next_digit (s := s) (Finset.mem_biUnion.mpr ⟨a,ha,hb⟩) rfl

end Cohen

end InfinitaryCombinatorics.Forcing
