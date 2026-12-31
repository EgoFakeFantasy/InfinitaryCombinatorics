import Formalizations.UniversalNull.GroveCopy
import Formalizations.UniversalNull.GroveData
import Formalizations.UniversalNull.InsertedHit

/-! One probability, chosen before all future sampler arrows, tests the
entire upper endpoint at insertion. The sampled real in the conclusion
is the image through the actual copy of the petal. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open Relative
variable {R T : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra T]
    (f : CompleteLatticeHom R T)
variable (hi : Function.Injective f)

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

set_option maxHeartbeats 1400000 in
theorem grove_probes (p : Over f) (x : ℕ → T) (c : Columns f f)
    (diff : equalReal x c.left c.right = ⊥) :
    Nonempty (SamplerData (groveFrame f hi b a hb ha)) ∧
    Nonempty (Over (Grove.base f)) ∧ Nonempty (Over (groveCopy f hi)) ∧
    ∃ P : CantorCode (GroveBA f),
      (∀ᶠ w in residual (Point (GroveBA f)), NoAtoms ((bits b).map (P.val w))) ∧
      ∀ {Y : Type u} [CompleteBooleanAlgebra Y]
        {A U : ∀ F : Type, [PinSet F] → Type u}
        [∀ F [PinSet F], CompleteBooleanAlgebra (A F)]
        [∀ F [PinSet F], CompleteBooleanAlgebra (U F)]
        {S : SamplerFrame b a hb ha Y A U} (k : FrameArrow (groveFrame f hi b a hb ha) S)
        {H : Type u} [CompleteBooleanAlgebra H] (i : Endpoint Y H)
        (K : CompactTree H) (q : H), q ≠ ⊥ →
        (P.up (i.map.comp k.y)).positive K b q →
        i.old S q ⊓ (i.fresh S ⊓ inTree (pushTree (i.old S) K)
          (fun n => i.inserted S (k.pos Unit (groveCopy f hi (x n))))) ≠ ⊥ := by
  obtain ⟨P,h⟩ := grove_tracks (b := b) (a := a) (hb := hb) (ha := ha) f hi x c diff
  refine ⟨grove_data f hi b a hb ha p,grove_probability f hi p,groveCopy_prob f hi p,
    P,P.atomless b a hb ha,?_⟩
  intro Y _ A U _ _ S k H _ i K q n positive
  exact Tracks.hit k i h K q n positive

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
