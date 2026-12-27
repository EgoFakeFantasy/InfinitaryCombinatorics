import Formalizations.CHBracket.SetUniverse
import Formalizations.CHBracket.CountableEdges

/-!
# The countable transitive ground

Its collapse preserves all first-order sentences of the ambient set
universe. In particular an additional first-order starting hypothesis
can be kept in the ground while passing to the two other models.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
open Set Filter
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open Cubical.Ramsey

def groundChoices : Choices 𝕍 := fun {_} φ b c =>
  Classical.epsilon fun z => Formula.satisfies ((assign (M := sets) id b c).push z) φ

theorem groundCorrect : Correct (M := sets) id groundChoices := by
  intro _ _ _ _ h
  exact Classical.epsilon_spec h

structure Ground where
  X : Set 𝕍
  small : X.Countable
  inh : X.Nonempty
  stable : Stable groundChoices X

theorem grounds {W : Type 1} (i : 𝕍 ↪ W) :
    ∀ᶠ s in clubs W, ∃ G : Ground, G.X = i ⁻¹' s := by
  filter_upwards [clubs.small,clubs.has (i ∅),stable groundChoices i] with _ c t h
  exact ⟨⟨_,c.preimage i.injective,⟨∅,t⟩,h⟩,rfl⟩

namespace Ground
variable (G : Ground)

def part : Fragment sets :=
  restrict id sets_ext groundCorrect G.small G.inh G.stable
    (InvImage.wf (fun x : G.X => x.val) ZFSet.mem_wf)

abbrev result := G.part.result
abbrev col : G.X → 𝕍 := G.part.col

theorem zfc : G.result.model.Models ZFC := G.part.models sets_zfc

theorem sentence (φ : Sentence) :
    G.result.model.SatisfiesSentence φ ↔ sets.SatisfiesSentence φ := G.part.sentence φ

theorem child (x : G.X) (t : 𝕍) :
    t ∈ G.col x ↔ ∃ y : G.X, y.val ∈ x.val ∧ G.col y = t := G.part.child x t

theorem mem (x y : G.X) : G.col x ∈ G.col y ↔ x.val ∈ y.val := G.part.mem x y

theorem inj : Function.Injective G.col :=
  fun x y e => Subtype.ext ((G.part.eq x y).mp e)

theorem transitive (x : G.X) (h : x.val.IsTransitive) : (G.col x).IsTransitive := by
  intro y hy z hz
  obtain ⟨a,ha,rfl⟩ := (G.child x _).mp hy
  obtain ⟨b,hb,rfl⟩ := (G.child a _).mp hz
  exact (G.mem _ _).mpr (h _ ha hb)

theorem ordinal (x : G.X) (h : x.val.IsOrdinal) : (G.col x).IsOrdinal := by
  rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive] at h ⊢
  refine ⟨G.transitive x h.1,fun y hy => ?_⟩
  obtain ⟨a,ha,rfl⟩ := (G.child x _).mp hy
  exact G.transitive a (h.2 _ ha)

theorem bounded {x : 𝕍} (h : x.IsOrdinal) (y : G.X) (t : y.val.IsOrdinal)
    (b : x.rank ≤ (G.col y).rank) : x ∈ G.result.V := by
  have s : G.col y ∈ G.result.V := (G.part.val y).property
  rcases b.eq_or_lt with e|l
  · exact (h.rank_inj (G.ordinal y t)).mp e |>.symm ▸ s
  exact G.result.trans _ s ((h.rank_lt_iff_mem (G.ordinal y t)).mp l)

end Ground

/-- A transitive extension with exactly the same ordinals. -/
structure Over (G N : TransitiveModel) : Prop where
  subset : G.V ⊆ N.V
  ordinals : ∀ x : 𝕍, x.IsOrdinal → (x ∈ N.V ↔ x ∈ G.V)

theorem Over.compare {G N M : TransitiveModel} (h : Over G N) (k : Over G M)
    (x : 𝕍) (u : x.IsOrdinal) : x ∈ N.V ↔ x ∈ M.V :=
  (h.ordinals x u).trans (k.ordinals x u).symm

end InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
end
