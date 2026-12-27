import Formalizations.CHBracket.FilterUltrapower
import Formalizations.CHBracket.RamseyParameter

/-!
# Reading the ordinal pairing correctly in a countably closed collapse

The long enumerations used by the pairing test need only exist in
the host H(θ). Pull back the truth of a single formula to the collapse.
This does not require closure of the submodel under uncountable sequences.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

open Reflection

def HLevel (θ : Cardinal.{0}) (V : World) : Prop :=
  ∀ x, x ∈ V.U ↔ ∃ c < θ, Light c x

theorem HLevel.sequences {θ : Cardinal.{0}} {V : World}
    (l : HLevel θ V) (u : ℵ₀ < κ) (t : κ < θ) : RankSequences V κ := by
  intro i f
  have k := light_k u.le
  exact (l _).mpr ⟨κ,t,light_sequence u.le (MeasureAt.initial i).le fun j =>
    (k.down (entry j.val)).pair u.le (k.down (entry (f j)))⟩

theorem Part.Indexed.recognizes {V : World} {M : Part V} (s : M.Indexed κ)
    (u : ℵ₀ < κ) (h : RankSequences V κ) : Test.Recognizes M.W u := by
  intro a x y
  let ρ := ![K κ,idx a,idx x,idx y]
  have p (i : Stage κ) : idx i ∈ M.W.U := World.down s.contains (entry _)
  have b : M.uncollapse.j ∘ ρ = ρ := by
    funext i
    fin_cases i <;> [exact s.imageK;exact s.image_index _;exact s.image_index _;exact s.image_index _]
  refine (M.uncollapse.iff Test.rankPair ρ ?_).trans ?_
  · intro i
    fin_cases i <;> [exact s.contains;exact p a;exact p x;exact p y]
  rw [b]
  exact Test.rankPair_eval h u a x y

/-- One model for each subset, with an internal measure on the collapse. -/
def SubsetMeasures (κ : Cardinal.{0}) : Prop :=
  ℵ₀ < κ ∧ ∀ A : Z, A ⊆ K κ →
    ∃ V : World, RankSequences V κ ∧ ∃ M : Part V, M.Indexed κ ∧ A ∈ M.X ∧
      M.closed ∧ Nonempty (ModelMeasure M.W κ)

namespace SubsetMeasures
variable (h : SubsetMeasures κ)
include h

theorem graphs : MeasuredGraphs κ := by
  intro Y size f
  refine decodeGraphs (fun C : Measured κ => C.W) h.1 ?_ size f
  intro A a
  obtain ⟨V,l,M,s,t,c,⟨d⟩⟩ := h.2 A a
  exact ⟨d.source s.contains (s.omegaClosed h.1 c),M.internal t (s.fixedK a),
    s.contains,s.recognizes h.1 l⟩

theorem inaccessible : κ.IsInaccessible := MeasuredGraphs.inaccessible h.graphs h.1

theorem hasHulls : HasHulls κ := MeasuredGraphs.hulls h.graphs h.1

end SubsetMeasures

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
