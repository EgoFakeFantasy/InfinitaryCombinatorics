import Formalizations.UniversalNull.ChainReadings

/-! Position maps and injections on rows of a completed chain.
The pinned reading determines the row map on the entire completion. -/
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

variable [PinSet I] [PinSet J] [PinSet K]

theorem SamplerChain.ground_old (F : Type) [PinSet F] (i : κ) (z : Y i) :
    (P.ground F).induced (P.yChain.into i z) = (P.aChain F).into i ((S i).ground F z) :=
  (P.ground F).induced_old i z

theorem SamplerChain.pos_old (f : I ↪ J) (i : κ) (z : A i I) :
    (P.position f).induced ((P.aChain I).into i z) =
      (P.aChain J).into i ((S i).position f z) :=
  (P.position f).induced_old i z

theorem SamplerChain.end_pos_id (x : P.endA I) :
    (P.position (Function.Embedding.refl I)).induced x = x := by
  have eq : (P.position (Function.Embedding.refl I)).induced = CompleteLatticeHom.id _ := by
    apply (P.aChain I).ext_limit
    intro i z
    rw [P.pos_old,(S i).pos_id,CompleteLatticeHom.id_apply]
  exact DFunLike.congr_fun eq x

theorem SamplerChain.end_pos_comp (f : I ↪ J) (g : J ↪ K) :
    (P.position (f.trans g)).induced =
      (P.position g).induced.comp (P.position f).induced := by
  apply (P.aChain I).ext_limit
  intro i z
  simp only [CompleteLatticeHom.comp_apply,P.pos_old,SamplerFrame.pos_comp]

theorem SamplerChain.end_ground (f : I ↪ J) (y : P.endY) :
    (P.position f).induced ((P.ground I).induced y) = (P.ground J).induced y := by
  have eq : (P.position f).induced.comp (P.ground I).induced = (P.ground J).induced := by
    apply P.yChain.ext_limit
    intro i z
    rw [CompleteLatticeHom.comp_apply,P.ground_old,P.pos_old,(S i).pos_ground,P.ground_old]
  exact DFunLike.congr_fun eq y

theorem SamplerChain.row_exists (f : I ↪ J) :
    ∃ u : CompleteLatticeHom (P.endU I) (P.endU J), ∀ v,
      P.pinned J (u v) = (P.position f).induced (P.pinned I v) := by
  apply (P.uChain I).factor_fixed (P.aAct J).act (P.pinned J)
    (P.pin_exists J).choose_spec.1 (P.pin_exists J).choose_spec.2.2
    ((P.position f).induced.comp (P.pinned I))
  intro i x
  refine ⟨(P.uChain J).into i ((S i).row f x),?_⟩
  rw [CompleteLatticeHom.comp_apply,P.pin_old,P.pin_old,P.pos_old,(S i).pos_pin]

def SamplerChain.row (f : I ↪ J) := (P.row_exists f).choose

theorem SamplerChain.row_old (f : I ↪ J) (i : κ) (z : U i I) :
    P.row f ((P.uChain I).into i z) = (P.uChain J).into i ((S i).row f z) := by
  apply (P.pin_exists J).choose_spec.1
  change P.pinned J _ = P.pinned J _
  rw [row,(P.row_exists f).choose_spec,P.pin_old,P.pos_old,(S i).pos_pin,P.pin_old]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
