import Formalizations.UniversalNull.FairProduct
import Formalizations.UniversalNull.UniversalUnions
import Formalizations.UniversalNull.OrdinaryUnion

/-! The two witnesses in a single explicit forcing completion.
The index set is the ground continuum, with no requirement that
it remain the continuum of the extension. The statement below
concerns Boolean names and is independent of any choice of generic
filter. It makes no assertion of syntactic derivability in ZFC. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I : Type u} {s : CutLaw} {Q Q' Q'' R W : Type u}
    [CompleteBooleanAlgebra Q] [CompleteBooleanAlgebra Q'] [CompleteBooleanAlgebra Q'']
    [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]

structure SeparatingWindow (Q : Type u) [CompleteBooleanAlgebra Q] (I : Type*) : Prop where
  proper : (⊤ : Q) ≠ ⊥
  ordinary : ∃ X : I → RealFamily Q,
    (∀ i, (X i).NullAt (WindowBound.constant Q cantorHaar) ⊤) ∧
    ∀ v : Q, (RealFamily.union X).NullAt (WindowBound.constant Q cantorHaar) v → v = ⊥
  universal : ∀ (Y : I → RealFamily Q) (v : Q),
    (∀ i, (Y i).UniversallyNull v) → (RealFamily.union Y).UniversallyNull v

abbrev FinalOrder := IndexOrder.{u} fairLaw
abbrev FinalForcing := Joint fairLaw FinalOrder.{u}
abbrev FinalAlgebra := Completion FinalForcing.{u}

theorem final_proper : (⊤ : FinalAlgebra.{u}) ≠ ⊥ := by
  obtain ⟨p⟩ := Joint.nonempty fairLaw (room_of_cof (index_wide.{u} fairLaw).large)
  exact fun e => cone_pos p (bot_unique (le_top.trans e.le))

theorem boolean_separation : SeparatingWindow FinalAlgebra.{u} Label.{u+1} := by
  refine ⟨final_proper,⟨oldNullFamily fairLaw FinalOrder,oldNullFamily_null _ _,?_⟩,
    index_universal_union fairLaw⟩
  intro v k
  exact ordinary_union_full (room_of_cof (index_wide fairLaw).large) k

theorem boolean_separation_exists :
    ∃ (P : Type (u+2)) (r : Preorder P), SeparatingWindow (@Completion P r) Label.{u+1} :=
  ⟨FinalForcing,inferInstance,boolean_separation⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
