import Formalizations.UniversalNull.ChainStates
import Formalizations.UniversalNull.ChainSamplerFrame

/-! The directed limit operation (d). The completed algebras, actions,
readings, both state identities and the old maps belong to one sampler. -/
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

set_option maxHeartbeats 1050000 in
theorem SamplerChain.rho (o : κ) (C : Table) [PinSet I] [PinSet J] (f : I ↪ Fin C.n)
    {H : Set (J → Input)} (m : MeasurableSet H) (x : P.endU (I ⊕ J)) :
    (P.forward C).op.massOp.run
      (massAt ((pinLaw b (C.c ∘ f)).prod (inputs b a J)) (univ ×ˢ H)
        (pinImage b a hb ha (C.c ∘ f) J ((D o).shift C).d _ (P.sample _ x))) =
      massAt (inputs b a J) H (P.read (Fin C.n) J
        (P.row (f.sumMap (Function.Embedding.refl J)) x)) := by
  let d := f.sumMap (Function.Embedding.refl J)
  refine new_limit P.yChain.into (P.aChain (Fin C.n)).into
    (fun i => ((D i).forward C).op) (P.forward C).op (P.forward_exists C).choose_spec
    (P.uChain (I ⊕ J)).into (P.end_nested _) (P.uChain (I ⊕ J)).dense
    (fun i => (pinImage b a hb ha (C.c ∘ f) J ((D o).shift C).d _).comp ((S i).sample _))
    (fun i => ((S i).read (Fin C.n) J).comp ((S i).row d))
    ((pinImage b a hb ha (C.c ∘ f) J ((D o).shift C).d _).comp (P.sample _))
    ((P.read (Fin C.n) J).comp (P.row d))
    ?_ ?_ (MeasurableSet.univ.prod m) m ?_ x
  · intro i z
    simp only [CompleteLatticeHom.comp_apply,sample_old,pinImage,changeInput_rebase]
  · intro i z
    simp only [CompleteLatticeHom.comp_apply,row_old,read_old]
  intro i z
  rw [P.shift_eq o i]
  exact (D i).rho C f m z

set_option maxHeartbeats 950000 in
theorem SamplerChain.tau [PinSet J] {H : Set (J → Input)} (m : MeasurableSet H)
    (x : P.endU (Unit ⊕ J)) :
    P.reverse.op.massOp.run (massAt (inputs b a J) H (P.read Unit J x)) =
    massAt (inputs b a J) H (splitTuple P.endY b a Unit J (P.sample _ x)) := by
  refine new_limit (P.aChain Unit).into P.bInto (fun i => (D i).reverse.op)
    P.reverse.op P.reverse_exists.choose_spec
    (P.uChain (Unit ⊕ J)).into (P.end_nested _) (P.uChain (Unit ⊕ J)).dense
    (fun i => (S i).read Unit J)
    (fun i => (splitTuple (Y i) b a Unit J).comp ((S i).sample _))
    (P.read Unit J) ((splitTuple P.endY b a Unit J).comp (P.sample _))
    (P.read_old Unit J) ?_ m m (fun i => (D i).tau m) x
  intro i z
  simp only [CompleteLatticeHom.comp_apply,sample_old,split_rebase,bInto]

def SamplerChain.data : SamplerData P.frame where
  groundProb F _ := (P.ground_exists F).choose
  posProb f := (P.pos_exists f).choose
  shift := (D (Classical.arbitrary κ)).shift
  forward := P.forward
  reverse := P.reverse
  rho := by
    intro C I J _ _ f H m v
    exact P.rho (Classical.arbitrary κ) C f m v
  tau := by
    intro J _ H m v
    exact P.tau m v
  possible := P.possible
  hit := P.hit

theorem SamplerChain.preserves (i : κ) : (P.into i).Preserves (D i) P.data :=
  ⟨fun F _ => (P.ground_exists F).choose_spec i,
    fun f => (P.pos_exists f).choose_spec i,P.shift_eq i (Classical.arbitrary κ),
    fun C => (P.forward_exists C).choose_spec i,P.reverse_exists.choose_spec i⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
