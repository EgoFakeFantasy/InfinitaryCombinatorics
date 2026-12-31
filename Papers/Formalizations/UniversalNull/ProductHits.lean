import Formalizations.UniversalNull.ProductSamplerState
import Formalizations.UniversalNull.ProductReadings

/-! Positive witnesses survive on a narrower rectangle. In the reverse
case the target is a full random extension of the product. -/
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
variable (D : SamplerData S)

theorem ProductRoot.possible :
    ForwardPossible (law b a) (fun C z => (P.prodForward D C).supp z ≠ ⊥) := by
  intro v nv L reg ε pos
  obtain ⟨z,w,n,l,h⟩ := narrow_rectangle P.baseCol v nv
  obtain ⟨C,m,hit⟩ := D.possible z n L reg ε pos
  have good := product_positive P.baseCol (P.aMap (Fin C.n)) (P.posCol (Fin C.n)).left
    (P.posCol (Fin C.n)).right (D.forward C).strict (P.prodForward D C).strict
    (P.forward_exists D C).choose_spec.2 (compatible_rectangle (P.posCol (Fin C.n)))
    (P.forward_pin D C) l hit
  exact ⟨C,m,fun e => good (bot_unique (((P.prodForward D C).strict.mono h).trans_eq e))⟩

theorem ProductRoot.hit (v : P.newA Unit) (nv : v ≠ ⊥) :
    ∃ g, (P.prodReverse D).supp ((P.newAct Unit).act.map g v) ≠ ⊥ := by
  obtain ⟨z,w,n,l,h⟩ := narrow_rectangle (P.posCol Unit) v nv
  obtain ⟨g,hit⟩ := D.hit z n
  have moved := ((S.act Unit).map g).monotone l
  rw [P.a_fix] at moved
  have good := product_positive (P.posCol Unit) P.bMap P.bLeft P.bRight D.reverse.strict
    (P.prodReverse D).strict (P.reverse_exists D).choose_spec.2 P.b_rect
    (P.reverse_pin D) moved hit
  have sub := ((P.newAct Unit).act.map g).monotone h
  rw [InfHomClass.map_inf,(P.newAct Unit).left,(P.newAct Unit).right] at sub
  exact ⟨g,fun e => good (bot_unique (((P.prodReverse D).strict.mono sub).trans_eq e))⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
