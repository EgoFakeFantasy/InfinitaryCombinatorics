import Formalizations.CHBracket.AmbientOrder
import Formalizations.CHBracket.CollapseForce

/-!
# Agreement at every nonzero condition

Haoxuan Ye

For a complete Boolean algebra and a sentence of pure set theory, the
internal forcing relation for the coded positive cone is exactly comparison
with the Boolean truth value. The forward direction uses one countable
collapse through a proposed counterexample. Regularity of the forcing
relation gives the reverse implication.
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


theorem force_bound {s : Sentence} {a : A}
    (f : ForcesAt sets s (carrier A) (order A) (labels A a)) :
    a ≤ sentence A s := by
  apply le_of_points
  intro U ha
  by_contra n
  have k := (U.inf _ _).mpr ⟨ha,(U.compl _).mpr n⟩
  obtain ⟨G,E,h,r,m⟩ := sample (pos k) a
  obtain ⟨u,v⟩ := (E.U.inf _ _).mp r
  exact ((E.U.compl _).mp v) ((E.U.sentence_iff s).mp (h.satisfies ⟨a,m⟩ u f))

theorem force_iff (s : Sentence) {a : A} (nz : a ≠ ⊥) :
    ForcesAt sets s (carrier A) (order A) (labels A a) ↔ a ≤ sentence A s := by
  refine ⟨force_bound,fun k => ?_⟩
  by_contra n
  have hp := (mem_label a).mpr nz
  have ne : labels A a ≠ carrier A := fun e => ZFSet.mem_irrefl _ (e ▸
    (show labels A a ∈ carrier A from hp))
  obtain ⟨q,v,f⟩ := contrary (ZFC.models_zf_l sets_zfc) (ambient_order A) hp ne n
  obtain ⟨b,m,rfl⟩ := (mem_carrier A _).mp v.1
  have le := ((entry_label _ _).mp v.2.2).2
  obtain ⟨U,u⟩ := Point.exists_point m
  have t := (U.sentence_iff _).mpr (U.mono u (force_bound f))
  exact ((Object.neg_iff U.model.nonempty.some s).mp t)
    ((U.sentence_iff _).mpr (U.mono u (le.trans k)))

theorem force_all_iff [Nontrivial A] (s : Sentence) :
    (∀ p, sets.mem p (carrier A) → ForcesAt sets s (carrier A) (order A) p) ↔
      sentence A s = ⊤ := by
  constructor
  · intro h
    exact top_unique (force_bound (h _ ((mem_label _).mpr top_ne_bot)))
  intro h p hp
  obtain ⟨a,nz,rfl⟩ := (mem_carrier A _).mp hp
  exact (force_iff _ nz).mpr (le_top.trans h.ge)

end SetForcing
end InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
end
