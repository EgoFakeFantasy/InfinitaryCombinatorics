import Formalizations.UniversalNull.GroveSize
import Formalizations.UniversalNull.ChainSamplerData
import Formalizations.UniversalNull.DiagonalFrame
import Formalizations.UniversalNull.ProductSamplerData

/-! Size bounds for the four sampler operations and relative birth.
The size predicate includes every finite set of pins. Sample injections
then bound every finite tuple of labels as well. -/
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
variable {S : SamplerFrame b a hb ha Y A U}
open Relative
variable {R W : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]
variable (P : ProductRoot S R W)

open Cardinal

def SamplerFrame.Small (_ : SamplerFrame b a hb ha Y A U) : Prop :=
  #Y ≤ 𝔠 ∧ ∀ F [PinSet F], #(A F) ≤ 𝔠

theorem SamplerFrame.Small.row (s : S.Small) (I : Type) [PinSet I] : #(U I) ≤ 𝔠 :=
  (mk_le_of_injective (S.sample_inj I)).trans (size_extension _ s.1)

theorem SamplerFrame.Small.fixed (s : S.Small) {Γ : Type} [MeasurableSpace Γ]
    [MeasurableSpace.CountablyGenerated Γ] (γ : Measure Γ) [IsProbabilityMeasure γ] :
    (S.addFixed γ).Small :=
  ⟨size_extension γ s.1,fun F _ => size_extension γ (s.2 F)⟩

theorem SamplerFrame.Small.diagonal (s : S.Small) : S.addDiagonal.Small :=
  ⟨size_extension _ s.1,fun F _ => size_extension _ (s.2 F)⟩

theorem ProductRoot.small (D : SamplerData S) (s : S.Small) (w : #W ≤ 𝔠)
    (t : Charged P.newY) : P.frame.Small :=
  ⟨size_product P.baseCol t s.1 w,fun F _ =>
    size_product (P.posCol F) (t.extend ((P.data D).groundProb F)) (s.2 F) w⟩

theorem grove_small (f : CompleteLatticeHom R W) (hi : Function.Injective f)
    (p : Over f) (t : Charged W) (w : #W ≤ 𝔠) : (groveFrame f hi b a hb ha).Small := by
  have g := size_grove f hi p t w
  obtain ⟨q⟩ := grove_probability f hi p
  have c := (t.restrict f hi).extend q
  refine ⟨g,fun F _ => ?_⟩
  obtain ⟨m⟩ := grove_ground_prob f hi p F
  exact size_product (groveCol f hi F) (c.extend m) g (size_tuple f hi p t w F)

section Limits
variable {κ : Type u} [Preorder κ]
    {b : Measure Bool} [IsProbabilityMeasure b] {a : Measure ℕ} [IsProbabilityMeasure a]
    {hb : ∀ i, 0 < b {i}} {ha : ∀ i, 0 < a {i}}
    {Y : κ → Type u} [∀ j, CompleteBooleanAlgebra (Y j)]
    {A U : κ → ∀ F : Type, [PinSet F] → Type u}
    [∀ j F [PinSet F], CompleteBooleanAlgebra (A j F)]
    [∀ j F [PinSet F], CompleteBooleanAlgebra (U j F)]
variable {S : ∀ j, SamplerFrame b a hb ha (Y j) (A j) (U j)}
    {D : ∀ j, SamplerData (S j)} (P : SamplerChain S D)
variable [IsDirectedOrder κ]
variable [Nonempty κ]


theorem BooleanChain.size {B : κ → Type u} [∀ i, CompleteBooleanAlgebra (B i)]
    (E : BooleanChain B) (s : #κ ≤ 𝔠) (h : ∀ i, #(B i) ≤ 𝔠) (t : Charged E.limit) :
    #E.limit ≤ 𝔠 := by
  apply t.size (fun z : Σ i, B i => E.into z.1 z.2) (size_sigma s h)
  intro v n
  obtain ⟨i,z,hz,e⟩ := E.dense v n
  exact ⟨⟨i,z⟩,hz,e⟩

theorem SamplerChain.small (s : #κ ≤ 𝔠) (h : ∀ i, (S i).Small)
    (t : Charged P.endY) : P.frame.Small :=
  ⟨P.yChain.size s (fun i => (h i).1) t,fun F _ =>
    (P.aChain F).size s (fun i => (h i).2 F) (t.extend (P.data.groundProb F))⟩

end Limits

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
