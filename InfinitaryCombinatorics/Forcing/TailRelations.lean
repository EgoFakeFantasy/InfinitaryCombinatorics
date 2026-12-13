import InfinitaryCombinatorics.Forcing.Names
import InfinitaryCombinatorics.Invariants.Slaloms
import InfinitaryCombinatorics.Invariants.Cofinality

/-! Boolean interpretations of eventual domination, eventual difference,
localization and anti-localization. The response coordinate for localization
is a finite set satisfying the specified width bound, including width zero. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

open Localization
variable {B : Type} [CompleteBooleanAlgebra B] {P : Set B} {θ : Cardinal}
  {b : ℕ → Type} {h : ℕ → ℕ} {v : ℕ → ℕ → B}

def eventualTest (k : ℕ) (x : ℕ → ℕ) (n a : ℕ) := k ≤ n → x n ≤ a
def differentTest (k : ℕ) (x : ℕ → ℕ) (n a : ℕ) := k ≤ n → x n ≠ a

abbrev Slot (b : ℕ → Type) (h : ℕ → ℕ) (n : ℕ) := {s : Finset (b n) // s.card ≤ h n}

def catchTest (k : ℕ) (x : ∀ n, b n) (n : ℕ) (a : Slot b h n) := k ≤ n → x n ∈ a.val
def avoidTest (k : ℕ) (s : Slalom b h) (n : ℕ) (a : b n) := k ≤ n → a ∉ s.val n

theorem byRows_ed : ByRows differentTest = MADTheory.ED := by
  funext x y
  apply propext
  constructor
  · rintro ⟨k,hk⟩
    exact (finite_lt_nat k).subset (fun n e => lt_of_not_ge fun l => hk n l e)
  · intro hf
    obtain ⟨k,hk⟩ := hf.bddAbove
    exact ⟨k+1,fun n hn e => (Nat.not_succ_le_self _) (hn.trans (hk e))⟩

theorem byRows_avoid : ByRows (avoidTest (b := b) (h := h)) = Avoid := by
  funext s x
  exact propext avoid_iff.symm

def slotsToSlalom (y : ∀ n, Slot b h n) : Slalom b h :=
  ⟨fun n => (y n).val,fun n => (y n).property⟩

theorem slots_equivalent : Equivalent (Catches (b := b) (h := h))
    (ByRows (catchTest (b := b) (h := h))) :=
  ⟨⟨id,slotsToSlalom,fun _ _ => id⟩,
    ⟨id,fun s n => ⟨s.val n,s.property n⟩,fun _ _ => id⟩⟩

variable [Nontrivial B]

theorem DenseBasis.good_eventual (d : DenseBasis P) (small : #P < θ) (hv : PartitionName v) :
    GoodAt EventuallyLE θ (rowsValue eventualTest v) :=
  d.good_rows small eventualTest hv

theorem DenseBasis.good_ed (d : DenseBasis P) (small : #P < θ) (hv : PartitionName v) :
    GoodAt MADTheory.ED θ (rowsValue differentTest v) := by
  rw [← byRows_ed]
  exact d.good_rows small differentTest hv

theorem DenseBasis.good_avoid (d : DenseBasis P) (small : #P < θ)
    {w : ∀ n, b n → B} (hw : PartitionName w) :
    GoodAt (Avoid (b := b) (h := h)) θ (rowsValue avoidTest w) := by
  rw [← byRows_avoid]
  exact d.good_rows small avoidTest hw

theorem DenseBasis.good_catches (d : DenseBasis P) (small : #P < θ)
    {w : ∀ n, Slot b h n → B} (hw : PartitionName w) :
    GoodAt (Catches (b := b) (h := h)) θ (rowsValue catchTest w) :=
  (d.good_rows small catchTest hw).pull id slotsToSlalom (fun _ _ => id) (fun _ => id)

omit [Nontrivial B] in
/-- If θ ≤ 𝔟, the small set of possible eventual dominators has a
single ground bound. This applies to every function name. -/
theorem GoodAt.unbounded {F : Set (ℕ → ℕ)} {w : (ℕ → ℕ) → B}
    (g : GoodAt EventuallyLE θ w) (le : θ ≤ boundingNumber)
    (hu : Relational.Unbounded EventuallyLE F) : ∃ x ∈ F, w x = ⊥ := by
  obtain ⟨H,_,small,miss⟩ := g
  obtain ⟨y,hy⟩ := bounded_small (R := EventuallyLE) (small.trans_le le)
  by_contra! n
  exact hu ⟨y,fun x hx => Classical.byContradiction fun e => n x hx
    (miss x (fun z hz h => e (h.trans (hy z hz))))⟩

theorem DenseBasis.preserves_unbounded (d : DenseBasis P) (small : #P < boundingNumber)
    (hv : PartitionName v) {F : Set (ℕ → ℕ)} (hu : Relational.Unbounded EventuallyLE F) :
    ∃ x ∈ F, rowsValue eventualTest v x = ⊥ :=
  (d.good_eventual small hv).unbounded le_rfl hu

end InfinitaryCombinatorics.Forcing
