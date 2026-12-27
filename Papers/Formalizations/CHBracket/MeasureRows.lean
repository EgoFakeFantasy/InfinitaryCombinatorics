import Formalizations.CHBracket.ModelMeasure

/-!
# From a model ultrafilter to the internal table laws

Restrict a relation to an arbitrary initial segment for completeness.
Use the entire relation for weak amenability. Both applications use
sequences proved to belong to the source.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

variable {κ : Cardinal.{0}}

namespace ModelMeasure
variable {W : World} (m : ModelMeasure W κ)

theorem section_mem (base : K κ ∈ W.U) {R : Z} (r : R ∈ W.U) (i : Stage κ) :
    subsetCode {j | rowOf R i j} ∈ W.U := by
  rw [← World.row_code]
  exact World.separate base (.edge 2 1 0) ![idx i,R]
    (by intro k;fin_cases k <;> [exact World.down base (entry i);exact r])

theorem before (base : K κ ∈ W.U) (R : Z) (r : R ∈ W.U) (a : Stage κ)
    (h : ∀ i < a, ∀ᶠ j in m.U, rowOf R i j) :
    ∀ᶠ j in m.U, ∀ i < a, rowOf R i j := by
  let v := fun t : Iio a => {j | rowOf R t.val j}
  have graph : seq a (subsetCode ∘ v) ∈ W.U :=
    World.series (World.down base (entry a)) base r (fun t : Iio a => t.val) fun _ => below
  have pos (t : Iio a) : v t ∈ m.large :=
    (m.measure_iff _ (section_mem base r t.val)).mp (h _ t.property)
  exact ⟨_,m.complete a v graph pos,fun _ u i hi => mem_iInter.mp u ⟨i,hi⟩⟩

theorem trace (base : K κ ∈ W.U) (R : Z) (r : R ∈ W.U) :
    subsetCode {i | ∀ᶠ j in m.U, rowOf R i j} ∈ W.U := by
  let v := fun i : Stage κ => {j | rowOf R i j}
  have graph : seriesCode v ∈ W.U := World.series base base r id fun _ => entries
  have eq : {i | ∀ᶠ j in m.U, rowOf R i j} = {i | v i ∈ m.large} :=
    Set.ext fun i => m.measure_iff _ (section_mem base r i)
  rw [eq]
  exact m.amenable v graph

def source (base : K κ ∈ W.U) (closure : W.omegaClosed) : Measured κ where
  W := W
  base := base
  closed := closure.closed base
  U := m.U
  proper := m.neBot
  inside := m.inside
  free := m.nonprincipal base
  measure := m.decision
  complete := m.before base
  amenable := m.trace base

end ModelMeasure

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
