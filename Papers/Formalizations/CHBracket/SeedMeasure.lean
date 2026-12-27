import Formalizations.CHBracket.SeedIntersection

/-!
# The weakly amenable measure derived from an embedding

The trace on an internal κ-sequence is definable in the target
from its image and κ. Power-set preservation brings the trace
back into the source. Neither model needs to contain the measure.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace CriticalSeed
variable {W : World} (C : CriticalSeed W κ)

theorem trace {v : Stage κ → Set (Stage κ)} (h : seriesCode v ∈ W.U) :
    subsetCode {i | v i ∈ C.large} ∈ W.U := by
  apply (C.preserves _ (code_subset _)).mpr
  let p : Test 3 := .ex (.both (.edge 3 1 0) (.mem 2 0))
  refine World.section_of C.dst p ![K κ,C.e.j (seriesCode v)]
    (by intro i;fin_cases i <;> [exact C.dst;exact C.e.maps h]) _ ?_
  intro i
  have a := World.row_mem h i
  let q : Test 3 := .all (.equiv (.edge 1 2 0) (.eq 3 0))
  have t : ∀ y ∈ C.V.U, (C.e.j (idx i)).pair y ∈ C.e.j (seriesCode v) ↔
      C.e.j (subsetCode (v i)) = y :=
    (C.e.iff q ![seriesCode v,idx i,subsetCode (v i)]
      (by intro k;fin_cases k <;> [exact h;exact C.src i;exact a])).mp
      (fun _ _ => series_entry)
  rw [C.fixed] at t
  change (∃ y ∈ C.V.U, (idx i).pair y ∈ C.e.j (seriesCode v) ∧ K κ ∈ y) ↔ v i ∈ C.large
  constructor
  · rintro ⟨y,b,e,m⟩
    exact ⟨a,((t _ b).mp e).symm ▸ m⟩
  exact fun m => ⟨_,C.e.maps a,(t _ (C.e.maps a)).mpr rfl,m.2⟩

def measure : ModelMeasure W κ where
  large := C.large
  internal _ a := a.1
  proper := C.proper
  total := C.total
  mono _ a _ b s := C.upward a b s
  inter _ a _ b := C.inter a b
  ultra := C.ultra
  free := C.free
  complete := C.complete
  amenable _ h := C.trace h

theorem normal : C.measure.Normal := fun _ h t => C.diagonal h t

end CriticalSeed

def Witness.seed (C : Witness κ) : CriticalSeed C.W κ :=
  ⟨C.base,C.V,C.e,C.fixed,C.moves,C.preserves⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
