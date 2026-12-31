import Formalizations.UniversalNull.SamplerFrame
import Formalizations.UniversalNull.ForwardPossible
import Formalizations.UniversalNull.SplitTuple

/-! Probability data and the two identities, for arbitrary Borel masks.
No positivity or quotient probability on the amalgam is assumed. -/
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

structure StateName (Y M : Type u) [CompleteBooleanAlgebra Y] [CompleteBooleanAlgebra M] where
  supp : Y → M
  val : Point M → Y → ℝ≥0∞
  strict : StrictName supp val
  op : NameIntegral val

def diracName {Y M : Type u} [CompleteBooleanAlgebra Y] [CompleteBooleanAlgebra M]
    (h : BoundedLatticeHom Y M) : StateName Y M :=
  ⟨h,booleanState h,boolean_state_strict h,Classical.choice (boolean_state_strict h).integral⟩

abbrev Over {Y M : Type u} [CompleteBooleanAlgebra Y] [CompleteBooleanAlgebra M]
    (j : CompleteLatticeHom M Y) := {p : Point M → Y → ℝ≥0∞ // StrictName (project j) p}

structure TableShift (ν : Measure Input) (D : Table) where
  d : ℕ → Cell
  pieces : ∀ k, {i | (d i).2.1 = k}.Finite
  embedding : MeasurableEmbedding (rekey d)
  cover : support d = (support D.c)ᶜ
  null : ∀ K, MeasurableSet K → (ν (rekey d ⁻¹' K) = 0 ↔ ν ((support D.c)ᶜ ∩ K) = 0)

variable {b : Measure Bool} [IsProbabilityMeasure b] {a : Measure ℕ} [IsProbabilityMeasure a]
    {hb : ∀ i, 0 < b {i}} {ha : ∀ i, 0 < a {i}}
    {Y : Type u} [CompleteBooleanAlgebra Y]
    {A U : ∀ F : Type, [PinSet F] → Type u}
    [∀ F [PinSet F], CompleteBooleanAlgebra (A F)]
    [∀ F [PinSet F], CompleteBooleanAlgebra (U F)]

variable (S : SamplerFrame b a hb ha Y A U)

structure SamplerData where
  groundProb : ∀ F [PinSet F], Over (S.ground F)
  posProb : ∀ {F G} [PinSet F] [PinSet G] (f : F ↪ G), Over (S.position f)
  shift : ∀ D, TableShift (law b a) D
  forward : ∀ D : Table, StateName Y (A (Fin D.n))
  reverse : StateName (A Unit) (Extension (inputs b a Unit) Y)
  rho : ∀ (D : Table) {I J : Type} [PinSet I] [PinSet J] (f : I ↪ Fin D.n)
      {H : Set (J → Input)}, MeasurableSet H → ∀ x : U (I ⊕ J),
    (forward D).op.massOp.run (massAt ((pinLaw b (D.c ∘ f)).prod (inputs b a J)) (univ ×ˢ H)
      (pinImage b a hb ha (D.c ∘ f) J (shift D).d _ (S.sample _ x))) =
    massAt (inputs b a J) H (S.read (Fin D.n) J (S.row (f.sumMap (Function.Embedding.refl J)) x))
  tau : ∀ {J : Type} [PinSet J] {H : Set (J → Input)}, MeasurableSet H →
      ∀ x : U (Unit ⊕ J),
    reverse.op.massOp.run (massAt (inputs b a J) H (S.read Unit J x)) =
      massAt (inputs b a J) H (splitTuple Y b a Unit J (S.sample _ x))
  possible : ForwardPossible (law b a) (fun D x => (forward D).supp x ≠ ⊥)
  hit : ∀ v, v ≠ ⊥ → ∃ g, reverse.supp ((S.act Unit).map g v) ≠ ⊥



end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
