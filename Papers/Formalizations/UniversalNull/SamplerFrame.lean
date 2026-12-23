import Formalizations.UniversalNull.PinSet
import Formalizations.UniversalNull.BorelMasks
import Formalizations.UniversalNull.RealReading

/-! The finite-position system of Section 6 on a small family
of input types closed under disjoint sums. The unpinned algebra Y
is kept separately so that an empty tuple never needs a definitional
identification with its one-point random extension. -/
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

structure SamplerFrame (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})
    (Y : Type u) [CompleteBooleanAlgebra Y]
    (A U : ∀ F : Type, [PinSet F] → Type u)
    [∀ F [PinSet F], CompleteBooleanAlgebra (A F)]
    [∀ F [PinSet F], CompleteBooleanAlgebra (U F)] where
  baseAct : Dynamics Y
  act : ∀ F [PinSet F], Dynamics (A F)
  ground : ∀ F [PinSet F], CompleteLatticeHom Y (A F)
  position : ∀ {F G} [PinSet F] [PinSet G], (F ↪ G) → CompleteLatticeHom (A F) (A G)
  row : ∀ {I J} [PinSet I] [PinSet J], (I ↪ J) → CompleteLatticeHom (U I) (U J)
  pinned : ∀ F [PinSet F], CompleteLatticeHom (U F) (A F)
  sample : ∀ I [PinSet I], CompleteLatticeHom (U I) (Extension (inputs b a I) Y)
  read : ∀ F J [PinSet F] [PinSet J],
    CompleteLatticeHom (U (F ⊕ J)) (Extension (inputs b a J) (A F))
  compress : Compresses (law b a) baseAct
  compressed : ∀ F [PinSet F], Compresses (law b a) (act F)
  ground_inj : ∀ F [PinSet F], Function.Injective (ground F)
  position_inj : ∀ {F G} [PinSet F] [PinSet G] (f : F ↪ G), Function.Injective (position f)
  pinned_inj : ∀ F [PinSet F], Function.Injective (pinned F)
  sample_inj : ∀ I [PinSet I], Function.Injective (sample I)
  read_inj : ∀ F J [PinSet F] [PinSet J], Function.Injective (read F J)
  ground_act : ∀ F [PinSet F] g y, (act F).map g (ground F y) = ground F (baseAct.map g y)
  position_act : ∀ {F G} [PinSet F] [PinSet G] (f : F ↪ G) g x,
    (act G).map g (position f x) = position f ((act F).map g x)
  pos_id : ∀ F [PinSet F] x, position (Function.Embedding.refl F) x = x
  pos_comp : ∀ {F G H} [PinSet F] [PinSet G] [PinSet H] (f : F ↪ G) (g : G ↪ H),
    position (f.trans g) = (position g).comp (position f)
  pos_ground : ∀ {F G} [PinSet F] [PinSet G] (f : F ↪ G) y, position f (ground F y) = ground G y
  pos_pin : ∀ {F G} [PinSet F] [PinSet G] (f : F ↪ G) x,
    position f (pinned F x) = pinned G (row f x)
  pin_fix : ∀ F [PinSet F] x, x ∈ range (pinned F) ↔ ∀ g, (act F).map g x = x
  sample_fix : ∀ I [PinSet I] v, v ∈ range (sample I) ↔
    ∀ g, (baseAct.append (tupleMotion b a hb ha I)).map g v = v
  read_fix : ∀ F J [PinSet F] [PinSet J] v, v ∈ range (read F J) ↔
    ∀ g, ((act F).append (tupleMotion b a hb ha J)).map g v = v
  pin : ∀ F J [PinSet F] [PinSet J] x,
    read F J (row (inLeft F J) x) = extend _ _ (pinned F x)
  extra : ∀ F J [PinSet F] [PinSet J] y,
    read F J (row (inRight F J) y) = rebase _ (ground F) (sample J y)
  pick : ∀ {I J} [PinSet I] [PinSet J] (d : I ↪ J) y,
    pickInputs b a d _ (sample I y) = sample J (row d y)
  natural : ∀ {F G I J} [PinSet F] [PinSet G] [PinSet I] [PinSet J]
      (f : F ↪ G) (d : I ↪ J) x,
    read G J (row (f.sumMap d) x) = rebase _ (position f) (pickInputs b a d _ (read F I x))


variable {b : Measure Bool} [IsProbabilityMeasure b] {a : Measure ℕ} [IsProbabilityMeasure a]
    {hb : ∀ i, 0 < b {i}} {ha : ∀ i, 0 < a {i}}
    {Y : Type u} [CompleteBooleanAlgebra Y]
    {A U : ∀ F : Type, [PinSet F] → Type u}
    [∀ F [PinSet F], CompleteBooleanAlgebra (A F)]
    [∀ F [PinSet F], CompleteBooleanAlgebra (U F)]

variable (S : SamplerFrame b a hb ha Y A U)
    [PinSet I] [PinSet J] [PinSet K]

theorem SamplerFrame.row_inj (f : I ↪ J) : Function.Injective (S.row f) := by
  intro x y eq
  apply S.pinned_inj I
  apply S.position_inj f
  rw [S.pos_pin,S.pos_pin,eq]

theorem SamplerFrame.row_id (x : U I) : S.row (Function.Embedding.refl I) x = x := by
  apply S.pinned_inj I
  rw [← S.pos_pin,S.pos_id]

theorem SamplerFrame.row_comp (f : I ↪ J) (g : J ↪ K) (x : U I) :
    S.row (f.trans g) x = S.row g (S.row f x) := by
  apply S.pinned_inj K
  rw [← S.pos_pin,S.pos_comp,CompleteLatticeHom.comp_apply,S.pos_pin,S.pos_pin]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
