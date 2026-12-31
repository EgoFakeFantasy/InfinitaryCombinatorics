import Formalizations.UniversalNull.DiagonalSamplerData
import Formalizations.UniversalNull.FullFixedProduct
import Formalizations.UniversalNull.ProductSamplerData

/-! Activation. The given sampler produces an actual new sampler on
B ×_U A. The same right copy of A is the whole new fixed algebra, and
both embeddings have strictly positive quotient probability names. -/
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

open Relative

def fullProbability {Γ : Type} [MeasurableSpace Γ] [MeasurableSpace.CountablyGenerated Γ]
    (γ : Measure Γ) [IsProbabilityMeasure γ] (M : Type u) [CompleteBooleanAlgebra M] :
    Over (extend γ M) := by
  let Q := distribution γ M
  refine ⟨fun x v => Q.p x (present _ _ v),fun x => (Q.strict.charge x).pull
    (BoundedLatticeHom.ofClass (present γ M)),fun _ => Q.strict.read _,fun v => ?_⟩
  rw [extend,prefix_project]
  exact Q.strict.support _

def SamplerFrame.activation (S : SamplerFrame b a hb ha Y A U) :
    ProductRoot S.addDiagonal (U Unit) (A Unit) where
  y := S.sample Unit
  w := S.pinned Unit
  iy := S.sample_inj Unit
  iw := S.pinned_inj Unit
  fix g x := (S.sample_fix Unit _).mp (mem_range_self x) g

def SamplerData.activate := S.activation.data D.addDiagonal

def SamplerFrame.activateArrow (S : SamplerFrame b a hb ha Y A U) :=
  S.diagArrow.thenMap S.activation.arrow

theorem SamplerData.activation_preserves : S.activateArrow.Preserves D D.activate :=
  D.diag_preserves.trans (S.activation.preserves D.addDiagonal)

theorem SamplerFrame.activation_agrees (S : SamplerFrame b a hb ha Y A U) (t : U Unit) :
    S.activation.baseCol.left (S.sample Unit t) = S.activation.baseCol.right (S.pinned Unit t) :=
  S.activation.baseCol.comm (S.sample_inj Unit) t

theorem SamplerFrame.activation_fixed (S : SamplerFrame b a hb ha Y A U) (v : S.activation.newY) :
    v ∈ range S.activation.baseCol.right ↔ ∀ g, S.activation.frame.baseAct.map g v = v :=
  ProductAction.full_fixed _ S.activation.newBaseAct (S.sample_inj Unit) (S.sample_fix Unit) v

include D in
theorem SamplerData.activation_strict :
    Nonempty (Over S.activation.baseCol.left) ∧ Nonempty (Over S.activation.baseCol.right) := by
  obtain ⟨c,_,⟨p,hp⟩,⟨q,hq⟩⟩ := D.both
  exact opposite_quotients c S.activation.baseCol (S.pinned_inj Unit) (S.sample_inj Unit)
    ⟨p,hp⟩ ⟨q,hq⟩

include D in
theorem SamplerData.activation_old : Nonempty (Over S.activateArrow.y) := by
  obtain ⟨p⟩ := D.activation_strict.1
  obtain ⟨q,hq,_⟩ := (fullProbability (inputs b a Unit) Y).property.compose p.property
  exact ⟨⟨q,hq⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
