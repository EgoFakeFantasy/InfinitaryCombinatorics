import Formalizations.UniversalNull.ProductSamplerFrame
import Formalizations.UniversalNull.DataBoth

/-! The two existing identities determine the states on the common
ground. This makes the product extensions of the states possible. -/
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

theorem ProductRoot.forward_pin (C : Table) (t : R) :
    ∀ᶠ x in residual (Point (A (Fin C.n))),
      x (P.aMap (Fin C.n) t) → (D.forward C).val x (P.y t) = 1 := by
  have eq := D.rho C (Function.Embedding.refl (Fin C.n)) (J := Unit)
    MeasurableSet.univ (P.uMap (Fin C.n ⊕ Unit) t)
  rw [P.sample,P.row,P.read,pinImage,changeInput_base,univ_prod_univ,
    mass_base_full,mass_base_full] at eq
  filter_upwards [(D.forward C).op.read (P.y t)] with x hx h
  rw [← hx]
  exact (congrFun eq x).trans (indicator_of_mem (show x ∈ traceSet _ from h) _)

def ProductRoot.bMap := (extend (inputs b a Unit) Y).comp P.y

theorem ProductRoot.reverse_pin (t : R) :
    ∀ᶠ x in residual (Point (Extension (inputs b a Unit) Y)),
      x (P.bMap t) → D.reverse.val x (P.aMap Unit t) = 1 := by
  have h := D.single_reverse (P.uMap Unit t)
  rw [P.sample,P.pin] at h
  exact h

def ProductRoot.bLeft := rebase (inputs b a Unit) P.baseCol.left

def ProductRoot.bRight := (extend (inputs b a Unit) P.newY).comp P.baseCol.right

theorem ProductRoot.b_comm (t : R) : P.bLeft (P.bMap t) = P.bRight (P.w t) := by
  simp only [bLeft,bRight,bMap,CompleteLatticeHom.comp_apply,rebase_comm,P.baseCol.comm P.iy]

theorem ProductRoot.b_rect (z : Extension (inputs b a Unit) Y) (w : W) :
    P.bLeft z ⊓ P.bRight w = ⊥ ↔ z ⊓ P.bMap (project P.w w) = ⊥ :=
  input_rectangles P.baseCol z w

theorem ProductRoot.forward_exists (C : Table) :
    ∃ F : StateName P.newY (P.newA (Fin C.n)),
      Coherent P.baseCol.left (P.posCol (Fin C.n)).left (D.forward C).val F.val ∧
      ExtendsProduct P.baseCol (P.posCol (Fin C.n)).left (P.posCol (Fin C.n)).right
        (D.forward C).val F.val := by
  obtain ⟨s,q,h,co,ext⟩ := product_state P.baseCol (P.aMap (Fin C.n))
    (P.posCol (Fin C.n)).left (P.posCol (Fin C.n)).right (D.forward C).strict
    ((P.posCol _).comm (P.a_inj _)) (P.forward_pin D C)
  exact ⟨⟨s,q,h,Classical.choice h.integral⟩,co,ext⟩

theorem ProductRoot.reverse_exists :
    ∃ F : StateName (P.newA Unit) (Extension (inputs b a Unit) P.newY),
      Coherent (P.posCol Unit).left P.bLeft D.reverse.val F.val ∧
      ExtendsProduct (P.posCol Unit) P.bLeft P.bRight D.reverse.val F.val := by
  obtain ⟨s,q,h,co,ext⟩ := product_state (P.posCol Unit) P.bMap P.bLeft P.bRight
    D.reverse.strict P.b_comm (P.reverse_pin D)
  exact ⟨⟨s,q,h,Classical.choice h.integral⟩,co,ext⟩

def ProductRoot.prodForward (C : Table) := (P.forward_exists D C).choose

def ProductRoot.prodReverse := (P.reverse_exists D).choose

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
