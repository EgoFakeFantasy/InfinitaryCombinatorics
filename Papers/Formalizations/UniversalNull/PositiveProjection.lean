import Formalizations.UniversalNull.RelativeFixedProduct
import Formalizations.UniversalNull.StrictSquare
import InfinitaryCombinatorics.Forcing.OrderProjection

/-! Project onto the positive elements of a complete Boolean algebra,
using the repository's preorder projection construction. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set InfinitaryCombinatorics.Forcing SamplerState
open scoped InfinitaryCombinatorics.Forcing ENNReal

namespace Relative
universe u

abbrev Positive (A : Type u) [BooleanAlgebra A] := {a : A // a ≠ ⊥}

variable {A Q : Type u} [CompleteBooleanAlgebra A] [Preorder Q]

theorem positive_presentation (A : Type u) [CompleteBooleanAlgebra A] :
    ∃ e : A ≃o Completion (Positive A), ∀ a : Positive A, e a.val = cone a := by
  let j : Positive A → A := Subtype.val
  have sp : ∀ x, spanned j x := span_of_dense fun x hx => ⟨⟨x,hx⟩,hx,le_rfl⟩
  have comp (a b : Positive A) : Disjoint (cone a) (cone b) ↔ Disjoint (j a) (j b) := by
    rw [disjoint_iff,disjoint_iff]
    apply not_iff_not.mp
    change cone a ⊓ cone b ≠ ⊥ ↔ j a ⊓ j b ≠ ⊥
    rw [cone_compat]
    constructor
    · rintro ⟨p,h,k⟩ e
      exact p.property (bot_unique ((le_inf (show p.val ≤ j a from h)
        (show p.val ≤ j b from k)).trans_eq e))
    exact fun h => ⟨⟨_,h⟩,inf_le_left,inf_le_right⟩
  obtain ⟨e,eq,_,sur⟩ := fixed_compare j cone (fun _ : Unit => OrderIso.refl _) sp
    (fun _ _ => rfl) (fun x _ => cone_span x) comp
  exact ⟨OrderIso.ofSurjective e (fun x => (sur x).mpr fun _ => rfl),eq⟩

theorem embed_positive (v : Q → Positive A) (hv : IsProjection v) :
    ∃ i : CompleteLatticeHom A (Completion Q), Function.Injective i ∧
      ∀ q : Q, project i (cone q) = (v q).val := by
  obtain ⟨e,eq⟩ := positive_presentation A
  let i := hv.embed.comp (CompleteLatticeHom.OrderIso.toCompleteLatticeHom e)
  refine ⟨i,hv.injective.comp e.injective,fun q => ?_⟩
  have adj (a : A) : project i (cone q) ≤ a ↔ (v q).val ≤ a := by
    rw [project_le]
    change cone q ≤ hv.embed (e a) ↔ _
    rw [hv.cone_embed,← eq,e.le_iff_le]
  exact le_antisymm ((adj _).mpr le_rfl) ((adj _).mp le_rfl)

end Relative

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
