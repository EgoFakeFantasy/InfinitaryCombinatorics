import Formalizations.UniversalNull.CutBirth
import Formalizations.UniversalNull.CutChain
import Formalizations.UniversalNull.SamplerSize

/-! Cardinal bounds for the actual mark operations, using the path
charge at the upper endpoint when it is needed. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

variable {s : CutLaw} {L : Type u} {P Q T : CutMark s L}

open Cardinal

def CutMark.Small (P : CutMark s L) := P.frame.Small

theorem CutMark.Small.lower (h : P.Small) : #P.X ≤ 𝔠 :=
  (mk_le_of_injective P.inj).trans h.1

theorem CutMark.Small.random (h : P.Small) {Ω : Type} [MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] (γ : Measure Ω) [IsProbabilityMeasure γ] :
    (P.random γ).Small :=
  SamplerFrame.Small.fixed h γ

variable {R W : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]

theorem CutMark.Small.product (h : P.Small)
    (r : ProductRoot P.frame R W) {x : CompleteLatticeHom R P.X}
    (c : Columns x r.w) (e : ∀ z, P.lower (x z) = r.y z)
    (w : #W ≤ 𝔠) (t : Charged r.newY) : (P.product r c e).Small :=
  r.small P.data h w t

theorem CutMark.Small.activate [IsEmpty L] (h : P.Small) (t : Charged P.Y) :
    P.activate.Small := by
  obtain ⟨p⟩ := P.data.activation_old
  exact P.frame.activation.small P.data.addDiagonal
    (SamplerFrame.Small.diagonal h) (h.2 Unit) (t.extend p)

theorem CutMark.listing_small (s : CutLaw) (p : L → BoundedHull R)
    (t : Charged R) (h : #R ≤ 𝔠) : (CutMark.listing s p).Small :=
  grove_small _ (extend_inj s.a) (fullProbability s.a R)
    (t.extend (fullProbability s.a R)) (size_extension _ h)

theorem CutMark.install_small (s : CutLaw) (f : CompleteLatticeHom R W)
    (hi : Function.Injective f) (p : Over f) (t : Charged W) (h : #W ≤ 𝔠) :
    (CutMark.install s f hi p).Small :=
  grove_small f hi p t h

theorem CutChain.small {κ : Type u} [Preorder κ] [IsDirectedOrder κ] [Nonempty κ]
    {B : κ → CutMark s L} (E : CutChain B) (o : κ)
    (h : #κ ≤ 𝔠) (k : ∀ i, (B i).Small) (t : Charged E.sampler.endY) :
    (E.mark o).Small :=
  E.sampler.small h k t

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
