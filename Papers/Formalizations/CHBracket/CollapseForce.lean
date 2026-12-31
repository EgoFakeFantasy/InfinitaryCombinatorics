import Formalizations.CHBracket.ClosedForcing
import Formalizations.CHBracket.GenericValuation
import Formalizations.CHBracket.InternalComparison

/-!
# Forcing in the collapse and truth in a Boolean quotient

Read the definable forcing predicate both in the full set universe and
in a countable collapse with the three designated parameters. A linked
point permits evaluation in the original Boolean quotient.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
open Set Filter
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open Cubical.Ramsey
open InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC.Model.Forcing.Internal
namespace SetForcing
variable {A : Type} [CompleteBooleanAlgebra A] {G : Ground}


theorem collapse_force (t : Sentence) (b r a : G.X) :
    ForcesAt G.result.model t (G.part.out b) (G.part.out r) (G.part.out a) ↔
      ForcesAt sets t b.val r.val a.val := by
  let φ := closedForce_m t (.bound 0 : Term 3) (.bound 1) (.bound 2)
  let v : Fin 3 → G.part.T := ![b,r,a]
  have h := G.part.holds φ v a
  exact (closedForce_sat_l G.result.ext t _ (.bound 0 : Term 3) (.bound 1) (.bound 2)).symm.trans
    (h.trans (closedForce_sat_l sets_ext t _ (.bound 0 : Term 3) (.bound 1) (.bound 2)))

theorem Linked.truth {E : Evaluation G A} (h : Linked E) (t : Sentence) :
    (∃ p, Poset.holds G.result (filterSet G E.U) p ∧
      ForcesAt G.result.model t (G.part.out ⟨_,h.order.dom⟩) (G.part.out ⟨_,h.order.rel⟩) p) ↔
      E.U.model.SatisfiesSentence t := by
  have zf := ZFC.models_zf_l G.zfc
  have gen := h.order.generic E.U h.generic
  obtain ⟨e⟩ := Poset.comparison (N := E.result) zf gen h.range_iff
  exact (SetForcing.truth zf (h.order.poset E.U).order (Poset.internal_filter zf gen) t).trans
    ((transfer e t).trans (E.part.sentence t))

theorem Linked.satisfies {E : Evaluation G A} (h : Linked E) {t : Sentence}
    (a : SetForcing.conditions G A) (p : E.U.holds a.val)
    (f : ForcesAt sets t (carrier A) (SetForcing.order A) (labels A a.val)) :
    E.U.model.SatisfiesSentence t :=
  (h.truth t).mp ⟨G.part.out (marked a),(filter_iff _ _).mpr ⟨a,p,rfl⟩,
    (collapse_force t ⟨_,h.order.dom⟩ ⟨_,h.order.rel⟩ (marked a)).mpr f⟩

theorem sample {b : A} (nz : b ≠ ⊥) (a : A) :
    ∃ (G : Ground) (E : Evaluation G A), Linked E ∧ E.U.holds b ∧ a ∈ conditions G A := by
  let W := 𝕍 ⊕ Name A
  let i : 𝕍 ↪ W := .inl
  let j : Name A ↪ W := .inr
  obtain ⟨s,⟨G,t⟩,f,u⟩ := ((grounds i).and
    ((linked i j _ nz).and (clubs.has (i (labels A a))))).exists
  obtain ⟨E,h,l⟩ := f G t
  exact ⟨G,E,l,h,by unfold conditions;rw [t];exact u⟩

end SetForcing
end InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
end
