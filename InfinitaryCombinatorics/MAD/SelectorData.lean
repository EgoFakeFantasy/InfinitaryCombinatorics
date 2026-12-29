import InfinitaryCombinatorics.MAD.MarkedSelector

/-!
# Data fixed before choosing the ultrafilter

A single marked tree determines the common block indices, the continuous
member and trace coordinates, and the countable stock of genuine members.
None of these choices uses an exceptional set or an ultrafilter.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set TopologicalSpace

variable {K : Type} [TopologicalSpace K]

structure MarkedSelectorData (C : FinSequence ℕ) (U : Set (Set ℕ)) (I : Set ℕ)
    (mark : U → K) where
  tree : SelectorTree C U
  a : (ℕ → Bool) → ℕ → Bool
  φ : (ℕ → Bool) → ℕ → Bool
  ψ : (ℕ → Bool) → K
  inside : ∀ k, tree.n k ∈ I
  continuous_a : Continuous a
  injective_a : Function.Injective a
  continuous_φ : Continuous φ
  injective_φ : Function.Injective φ
  continuous_ψ : Continuous ψ
  record : ∀ x, {n | φ x n = true} = I ∩ R0.trace C {n | a x n = true}
  hit : ∀ x k, a x (tree.select x k) = true
  center : ∀ s, tree.c s = {n | a (SelectorTree.word s) n = true}
  old : ∀ x ∈ FiniteOnes, ∃ b : U, {n | a x n = true} = b.val ∧ ψ x = mark b

variable {C : FinSequence ℕ} {U S : Set (Set ℕ)} {I : Set ℕ} {mark : U → K}

theorem marked_selector_data_of_centered [PolishSpace K] (ha : ADFamily U) (mark : U → K)
    (cen : R0.Centered S) (many : ¬ S.Countable)
    (realize : ∀ s ∈ S, ∃ b ∈ U, s = I ∩ R0.trace C b) :
    Nonempty (MarkedSelectorData C U I mark) := by
  obtain ⟨T,a,φ,ψ,inside,ca,ia,cf,fi,cg,tr,hit,center,old⟩ :=
    marked_selector_of_centered ha mark cen many realize
  exact ⟨⟨T,a,φ,ψ,inside,ca,ia,cf,fi,cg,tr,hit,center,old⟩⟩

namespace MarkedSelectorData

variable (P : MarkedSelectorData C U I mark)

def D : Set ℕ := range P.tree.n

theorem infinite : P.D.Infinite := infinite_range_of_injective P.tree.mono.injective

theorem subset : P.D ⊆ I := range_subset_iff.mpr P.inside

def member (x : ℕ → Bool) : Set ℕ := {n | P.a x n = true}

def indices (x : ℕ → Bool) : Set ℕ := {n | P.φ x n = true}

theorem indices_eq (x : ℕ → Bool) : P.indices x = I ∩ R0.trace C (P.member x) :=
  P.record x

theorem indices_injective : Function.Injective P.indices := by
  intro x y eq
  exact P.injective_φ (funext fun i => Bool.eq_iff_iff.mpr (Set.ext_iff.mp eq i))

theorem common (x : ℕ → Bool) : P.D ⊆ P.indices x := by
  rw [P.indices_eq]
  rintro _ ⟨k,rfl⟩
  exact ⟨P.inside k,P.tree.select x k,P.hit x k,P.tree.select_block x k⟩

/-- This stock works simultaneously for every subsequent thinning. -/
def stock : Set U := Subtype.val ⁻¹' (P.member '' FiniteOnes)

theorem stock_countable : P.stock.Countable :=
  (countable_finiteOnes.image P.member).preimage Subtype.val_injective

theorem marked {x : ℕ → Bool} (hx : x ∈ FiniteOnes) :
    ∃ b ∈ P.stock, P.member x = b.val ∧ P.ψ x = mark b := by
  obtain ⟨b,eq,tag⟩ := P.old x hx
  exact ⟨b,⟨x,hx,eq⟩,eq,tag⟩

end MarkedSelectorData
end InfinitaryCombinatorics.MADTheory
