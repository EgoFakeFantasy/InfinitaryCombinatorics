import Formalizations.UniversalNull.DiagonalPossible
import Formalizations.UniversalNull.PinPaths
import Formalizations.UniversalNull.TripleReading
import Formalizations.UniversalNull.FixedSamplerData
import Formalizations.UniversalNull.DiagonalFrame

/-! Preservation of the full sampler under one diagonal input. The
forward law rekeys the new coordinate. The reverse law instead interchanges
it with the original distinguished input. -/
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
variable {S : SamplerFrame b a hb ha Y A U} (D : SamplerData S)

set_option maxHeartbeats 1300000 in
theorem SamplerData.diag_rho (C : Table) [PinSet I] [PinSet J] (f : I ↪ Fin C.n)
    {H : Set (J → Input)} (m : MeasurableSet H) (v : U (Unit ⊕ (I ⊕ J))) :
    (D.diagForward C).op.massOp.run
      (massAt ((pinLaw b (C.c ∘ f)).prod (inputs b a J)) (univ ×ˢ H)
        (pinImage b a hb ha (C.c ∘ f) J (D.shift C).d _ (S.diagSample _ v))) =
      massAt (inputs b a J) H (S.diagRead (Fin C.n) J
        (S.row (shiftRow Unit (f.sumMap (Function.Embedding.refl J))) v)) := by
  apply new_diagonal (D.forward C).op (many_meas (I := Unit) (D.shift C).d)
    (many_ns b a hb ha _) _ (D.diag_forward_spec C).law (MeasurableSet.univ.prod m) m
  intro L l
  have e : (Function.Embedding.refl Unit).sumMap (Function.Embedding.refl J) =
      Function.Embedding.refl (Unit ⊕ J) := by
    apply Function.Embedding.ext
    rintro (i|i) <;> rfl
  simp only [SamplerFrame.diagSample,SamplerFrame.diagRead,CompleteLatticeHom.comp_apply,
    shiftRow,S.swap_natural,e]
  rw [pin_integral b a hb ha _ _ l m,split_integral b a l m,S.pick]
  exact D.rho C f (glue_meas l m) _

set_option maxHeartbeats 1350000 in
theorem SamplerData.diag_tau [PinSet J] {H : Set (J → Input)} (m : MeasurableSet H)
    (v : U (Unit ⊕ (Unit ⊕ J))) :
    (D.fixedReverse (inputs b a Unit)).op.massOp.run (massAt (inputs b a J) H
      (S.diagRead Unit J v)) =
    massAt (inputs b a J) H (splitTuple _ b a Unit J (S.diagSample _ v)) := by
  let P := inputs b a Unit
  let w := S.row (swapHead Unit Unit J).toEmbedding v
  have h : (D.reverse.raise P).op.massOp.run (massAt (inputs b a J) H (S.diagRead Unit J v)) =
      massAt (inputs b a J) H (splitThree b a Unit Unit J Y (S.sample _ w)) := by
    apply new_diagonal D.reverse.op measurable_id (QuasiMeasurePreserving.id P) _
      (D.reverse.raise_spec P).law m m
    intro L l
    simp only [SamplerFrame.diagRead,splitThree,CompleteLatticeHom.comp_apply]
    have ch : changeInput (measurable_id.prodMap measurable_id)
        (ns_pair measurable_id (QuasiMeasurePreserving.id P) measurable_id
          (QuasiMeasurePreserving.id (inputs b a J))) (A Unit) = CompleteLatticeHom.id _ :=
      change_id_hom
    rw [ch,CompleteLatticeHom.id_apply,split_integral b a l m,split_integral b a l m]
    exact D.tau (glue_meas l m) w
  have g := (D.reverse.raise P).over_mass (asComplete (exchange P P Y)) m _ _ h
  unfold w P at g
  rw [← S.pick,split_three_paths] at g
  exact g

theorem SamplerData.diag_hit (v : Extension (inputs b a Unit) (A Unit)) (n : v ≠ ⊥) :
    ∃ g, (D.fixedReverse (inputs b a Unit)).supp
      (((S.act Unit).append (tupleMotion b a hb ha Unit)).map g v) ≠ ⊥ := by
  obtain ⟨g,h⟩ := D.reverse.raise_hit (inputs b a Unit) (tupleMotion b a hb ha Unit)
    (S.act Unit) D.hit v n
  refine ⟨g,fun eq => h ?_⟩
  exact (exchange (inputs b a Unit) (inputs b a Unit) Y).injective (eq.trans (map_bot _).symm)

set_option maxHeartbeats 1000000 in
def SamplerData.addDiagonal : SamplerData S.addDiagonal where
  groundProb F _ := Over.raise _ (D.groundProb F)
  posProb f := Over.raise _ (D.posProb f)
  shift := D.shift
  forward C := D.diagForward C
  reverse := D.fixedReverse _
  rho := by
    intro C I J _ _ f H m v
    exact D.diag_rho C f m v
  tau := by
    intro J _ H m v
    exact D.diag_tau m v
  possible := D.diag_possible
  hit := D.diag_hit

theorem SamplerData.diag_preserves :
    S.diagArrow.Preserves D D.addDiagonal :=
  ⟨fun F _ => Over.raise_coherent _ (D.groundProb F),
    fun f => Over.raise_coherent _ (D.posProb f),rfl,
    fun C => (D.diag_forward_spec C).old,
    StateName.exchange_old (inputs b a Unit) _ D.reverse⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
