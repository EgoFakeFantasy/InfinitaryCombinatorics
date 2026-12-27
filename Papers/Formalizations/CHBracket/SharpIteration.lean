import Formalizations.CHBracket.Sharpness
import Formalizations.CHBracket.IterationResult

/-!
# Sharpness and omission of a residue class in each presentation

Both consequences use the same complete Boolean algebra as the
iteration theorem, with no choice of a generic filter.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

open Cubical

namespace IterationConclusion
variable {κ : Cardinal.{0}} {A : Type} [CompleteBooleanAlgebra A]

theorem binary (h : IterationConclusion κ A) : sentence A binaryStrong = ⊤ := by
  refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
  obtain ⟨w,P,bg,_⟩ := (readAt (ordName (ℵ₁ : Cardinal).ord) (ordName κ.ord) U).mp
    (U.mono U.top h.2.1.symm.le)
  have s := setting U.pairs U.models_zfc ⟨w,_,_,P,bg⟩
  exact (binary_at s.zfc).mpr s.larger

theorem residues (h : IterationConclusion κ A)
    (v : ColorName (Stage κ) A ℕ) (a : A) (nz : a ≠ ⊥) :
    ∃ d ≤ a, d ≠ ⊥ ∧ ∃ w : SelectionName (Stage κ) A, ∃ r : Fin 3,
      ∀ n, w.avoids v d (3 * n + r.val) :=
  residue_avoided (h.2.2.1 _ inferInstance inferInstance) v a nz

end IterationConclusion

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
