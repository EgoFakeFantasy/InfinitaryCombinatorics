import Formalizations.UniversalNull.ProductHits
import Formalizations.UniversalNull.ProductSamplerFrame

/-! The common product operation on a full sampler, with the same
choice of both extension states for all masks and all joint events. -/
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

set_option maxHeartbeats 1100000 in
theorem ProductRoot.rho (C : Table) [PinSet I] [PinSet J] (f : I ↪ Fin C.n)
    {H : Set (J → Input)} (m : MeasurableSet H) (x : P.newU (I ⊕ J)) :
    (P.prodForward D C).op.massOp.run
      (massAt ((pinLaw b (C.c ∘ f)).prod (inputs b a J)) (univ ×ˢ H)
        (pinImage b a hb ha (C.c ∘ f) J (D.shift C).d _ (P.newSample _ x))) =
      massAt (inputs b a J) H (P.newRead (Fin C.n) J
        (P.newRow (f.sumMap (Function.Embedding.refl J)) x)) := by
  let d := f.sumMap (Function.Embedding.refl J)
  refine new_product P.baseCol (P.posCol (Fin C.n)).left (P.posCol (Fin C.n)).right
    (P.rowCol (I ⊕ J)) (D.forward C).op (P.prodForward D C).op
    (P.forward_exists D C).choose_spec.2
    ((pinImage b a hb ha (C.c ∘ f) J (D.shift C).d _).comp (S.sample _))
    ((S.read (Fin C.n) J).comp (S.row d))
    ((pinImage b a hb ha (C.c ∘ f) J (D.shift C).d _).comp (P.newSample _))
    ((P.newRead (Fin C.n) J).comp (P.newRow d))
    ?_ ?_ ?_ ?_ (MeasurableSet.univ.prod m) m (D.rho C f m) x
  · intro z
    simp only [CompleteLatticeHom.comp_apply,sample_left,pinImage,changeInput_rebase]
  · intro w
    simp only [CompleteLatticeHom.comp_apply,sample_right,pinImage,changeInput_base]
  · intro z
    simp only [CompleteLatticeHom.comp_apply,newRow,carry_left,read_left]
  intro w
  simp only [CompleteLatticeHom.comp_apply,newRow,carry_right,read_right]

set_option maxHeartbeats 900000 in
theorem ProductRoot.tau [PinSet J] {H : Set (J → Input)} (m : MeasurableSet H)
    (x : P.newU (Unit ⊕ J)) :
    (P.prodReverse D).op.massOp.run (massAt (inputs b a J) H (P.newRead Unit J x)) =
    massAt (inputs b a J) H (splitTuple P.newY b a Unit J (P.newSample _ x)) := by
  refine new_product (P.posCol Unit) P.bLeft P.bRight (P.rowCol (Unit ⊕ J)) D.reverse.op
    (P.prodReverse D).op (P.reverse_exists D).choose_spec.2 (S.read Unit J)
    ((splitTuple Y b a Unit J).comp (S.sample _)) (P.newRead Unit J)
    ((splitTuple P.newY b a Unit J).comp (P.newSample _))
    (P.read_left Unit J) (P.read_right Unit J) ?_ ?_ m m (D.tau m) x
  · intro z
    simp only [CompleteLatticeHom.comp_apply,sample_left,split_rebase,bLeft]
  intro w
  rw [CompleteLatticeHom.comp_apply,P.sample_right]
  exact split_prefix P.newY b a Unit J (extend _ _ (P.baseCol.right w))

def ProductRoot.groundLift (F : Type) [PinSet F] :=
  (carry_strict P.baseCol (P.posCol F) (S.ground F) (S.ground_inj F)
    (fun _ => rfl) (D.groundProb F)).choose

def ProductRoot.posLift [PinSet I] [PinSet J] (f : I ↪ J) :=
  (carry_strict (P.posCol I) (P.posCol J) (S.position f) (S.position_inj f)
    (P.pos f) (D.posProb f)).choose

def ProductRoot.data : SamplerData P.frame where
  groundProb F _ := P.groundLift D F
  posProb f := P.posLift D f
  shift := D.shift
  forward C := P.prodForward D C
  reverse := P.prodReverse D
  rho := by
    intro C I J _ _ f H m v
    exact P.rho D C f m v
  tau := by
    intro J _ H m v
    exact P.tau D m v
  possible := P.possible D
  hit := P.hit D

theorem ProductRoot.preserves : P.arrow.Preserves D (P.data D) := by
  refine ⟨?_,?_,rfl,fun C => (P.forward_exists D C).choose_spec.1,
    (P.reverse_exists D).choose_spec.1⟩
  · intro F _
    exact (carry_strict P.baseCol (P.posCol F) _ (S.ground_inj F)
      (fun _ => rfl) (D.groundProb F)).choose_spec
  intro I J _ _ f
  exact (carry_strict (P.posCol I) (P.posCol J) _ (S.position_inj f)
    (P.pos f) (D.posProb f)).choose_spec

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
