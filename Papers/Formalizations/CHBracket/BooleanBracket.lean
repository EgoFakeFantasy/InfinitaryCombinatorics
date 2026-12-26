import Formalizations.CHBracket.Statement
import InfinitaryCombinatorics.Forcing.Names

/-!
# The square-bracket assertion in Boolean values

A witness is a name for a genuinely injective ω₁-sequence. A missing
colour and such a witness may be chosen on a stronger positive event
depending on the original event. Both the names and the original
colouring may contain arbitrary mixtures.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket
open Forcing
noncomputable section

variable {I B : Type} [CompleteBooleanAlgebra B]

structure SelectionName (I B : Type) [CompleteBooleanAlgebra B] where
  cell : OmegaOne → I → B
  valid : PartitionName cell
  distinct : ∀ α β, α ≠ β → ∀ i, cell α i ⊓ cell β i = ⊥

structure ColorName (I B C : Type) [CompleteBooleanAlgebra B] where
  cell : I → I → C → B
  total : ∀ i j, (⨆ k, cell i j k) = ⊤
  disjoint : ∀ i j k l, k ≠ l → cell i j k ⊓ cell i j l = ⊥
  sym : ∀ i j, cell i j = cell j i

def SelectionName.avoids (w : SelectionName I B) (v : ColorName I B ℕ) (d : B) (n : ℕ) :=
  ∀ α β, α ≠ β → ∀ i j, d ⊓ w.cell α i ⊓ w.cell β j ⊓ v.cell i j n = ⊥

def BooleanBracket (I B : Type) [CompleteBooleanAlgebra B] : Prop :=
  ∀ v : ColorName I B ℕ, ∀ b : B, b ≠ ⊥ →
    ∃ d ≤ b, d ≠ ⊥ ∧ ∃ w : SelectionName I B, ∃ n, w.avoids v d n

end
end InfinitaryCombinatorics.Formalizations.CHBracket
