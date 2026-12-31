import Formalizations.UniversalNull.SplitDynamics
import Formalizations.UniversalNull.ReorderRows
import Formalizations.UniversalNull.SplitExchange

/-! Diagonal operation on the reading maps, including the naturality
square for simultaneous injections on both sorts of indices. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Birth
open scoped InfinitaryCombinatorics.Forcing
variable {Z : Type u} [TopologicalSpace Z] {I J K : Type}

open MassOp
variable {b : Measure Bool} [IsProbabilityMeasure b] {a : Measure ℕ} [IsProbabilityMeasure a]
    {hb : ∀ i, 0 < b {i}} {ha : ∀ i, 0 < a {i}}
    {Y : Type u} [CompleteBooleanAlgebra Y]
    {A U : ∀ F : Type, [PinSet F] → Type u}
    [∀ F [PinSet F], CompleteBooleanAlgebra (A F)]
    [∀ F [PinSet F], CompleteBooleanAlgebra (U F)]
variable (S : SamplerFrame b a hb ha Y A U)

variable {F G H : Type} [PinSet F] [PinSet G] [PinSet H]
    [PinSet I] [PinSet J] [PinSet K]


def SamplerFrame.diagPin (F : Type) [PinSet F] :=
  (S.read F Unit).comp (S.row (Equiv.sumComm Unit F).toEmbedding)

def SamplerFrame.diagSample (I : Type) [PinSet I] :=
  (splitTuple Y b a Unit I).comp (S.sample (Unit ⊕ I))

def SamplerFrame.diagRead (F J : Type) [PinSet F] [PinSet J] :=
  (splitTuple (A F) b a Unit J).comp
    ((S.read F (Unit ⊕ J)).comp (S.row (swapHead Unit F J).toEmbedding))

theorem SamplerFrame.diag_pin_map (f : F ↪ G) (v : U (Unit ⊕ F)) :
    rebase (inputs b a Unit) (S.position f) (S.diagPin F v) =
      S.diagPin G (S.row (shiftRow Unit f) v) := by
  simp only [diagPin,CompleteLatticeHom.comp_apply,shiftRow,S.row_swap,S.natural,pick_id]

theorem SamplerFrame.diag_pick (d : I ↪ J) (v : U (Unit ⊕ I)) :
    pickInputs b a d _ (S.diagSample I v) =
      S.diagSample J (S.row (shiftRow Unit d) v) := by
  rw [diagSample,diagSample,CompleteLatticeHom.comp_apply,CompleteLatticeHom.comp_apply,
    ← S.pick,shiftRow,split_pick,pick_id_hom,rebase_id]

theorem SamplerFrame.diag_pin (J : Type) [PinSet J] (x : U (Unit ⊕ F)) :
    S.diagRead F J (S.row (shiftRow Unit (inLeft F J)) x) =
      extend _ _ (S.diagPin F x) := by
  simp only [diagRead,diagPin,CompleteLatticeHom.comp_apply,S.swap_pin]
  rw [shiftRow,S.natural]
  have eq : S.position (Function.Embedding.refl F) = CompleteLatticeHom.id (A F) :=
    CompleteLatticeHom.ext (S.pos_id F)
  rw [eq,rebase_id,split_prefix]

theorem SamplerFrame.diag_extra (F : Type) [PinSet F] (x : U (Unit ⊕ J)) :
    S.diagRead F J (S.row (shiftRow Unit (inRight F J)) x) =
      rebase _ (rebase (inputs b a Unit) (S.ground F)) (S.diagSample J x) := by
  simp only [diagRead,diagSample,CompleteLatticeHom.comp_apply,S.swap_extra,S.extra,split_rebase]

theorem SamplerFrame.diag_natural (f : F ↪ G) (d : I ↪ J) (v : U (Unit ⊕ (F ⊕ I))) :
    S.diagRead G J (S.row (shiftRow Unit (f.sumMap d)) v) =
      rebase _ (rebase (inputs b a Unit) (S.position f)) (pickInputs b a d _ (S.diagRead F I v)) := by
  simp only [diagRead,shiftRow,CompleteLatticeHom.comp_apply,S.swap_natural,S.natural,
    split_rebase,split_pick,pick_id_hom,rebase_id]

theorem SamplerFrame.diag_pin_fixed (F : Type) [PinSet F] (v : Extension (inputs b a Unit) (A F)) :
    v ∈ range (S.diagPin F) ↔ ∀ g, ((S.act F).append (tupleMotion b a hb ha Unit)).map g v = v := by
  rw [diagPin,S.row_pre_range,S.read_fix]

theorem SamplerFrame.diag_read_fixed (F J : Type) [PinSet F] [PinSet J]
    (v : Extension (inputs b a J) (Extension (inputs b a Unit) (A F))) :
    v ∈ range (S.diagRead F J) ↔ ∀ g, (((S.act F).append (tupleMotion b a hb ha Unit)).append
      (tupleMotion b a hb ha J)).map g v = v := by
  apply split_fixed b a hb ha Unit J
  intro z
  rw [S.row_pre_range,S.read_fix]

theorem SamplerFrame.diag_old_pin (v : U F) :
    extend _ _ (S.pinned F v) = S.diagPin F (S.row (inRight Unit F) v) := by
  have e : (inRight Unit F).trans (Equiv.sumComm Unit F).toEmbedding = inLeft F Unit := by
    apply Function.Embedding.ext; intro; rfl
  rw [diagPin,CompleteLatticeHom.comp_apply,← S.row_comp,e,S.pin]

theorem SamplerFrame.diag_old_read (v : U (F ⊕ J)) :
    rebase _ (extend (inputs b a Unit) (A F)) (S.read F J v) =
      S.diagRead F J (S.row (inRight Unit (F ⊕ J)) v) := by
  have e : S.position (Function.Embedding.refl F) = CompleteLatticeHom.id (A F) :=
    CompleteLatticeHom.ext (S.pos_id F)
  simp only [diagRead,CompleteLatticeHom.comp_apply,S.swap_old,shiftRow,S.natural,e,
    rebase_id,split_extra]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
