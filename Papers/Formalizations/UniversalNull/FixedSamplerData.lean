import Formalizations.UniversalNull.FixedSamplerFrame
import Formalizations.UniversalNull.StateLiftAux

/-! The fixed full random operation on the entire sampler, carrying the
specified states, both positivity tests, and the old map. -/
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
variable {S : SamplerFrame b a hb ha Y A U} (D : SamplerData S)

variable {Γ : Type} [MeasurableSpace Γ] [MeasurableSpace.CountablyGenerated Γ]
    (γ : Measure Γ) [IsProbabilityMeasure γ]


theorem SamplerData.fixed_possible :
    ForwardPossible (law b a) (fun C v => ((D.forward C).raise γ).supp v ≠ ⊥) := by
  intro v nv L r ε p
  obtain ⟨t,nt,k⟩ := raise_support γ v nv
  obtain ⟨C,c,h⟩ := D.possible t nt L r ε p
  exact ⟨C,c,k _ h⟩

set_option maxHeartbeats 950000 in
theorem SamplerData.fixed_rho (C : Table) [PinSet I] [PinSet J] (f : I ↪ Fin C.n)
    {H : Set (J → Input)} (m : MeasurableSet H) (v : Extension γ (U (I ⊕ J))) :
    ((D.forward C).raise γ).op.massOp.run
      (massAt ((pinLaw b (C.c ∘ f)).prod (inputs b a J)) (univ ×ˢ H)
        (pinImage b a hb ha (C.c ∘ f) J (D.shift C).d _ (crossColumn γ (S.sample _) v))) =
      massAt (inputs b a J) H (crossColumn γ (S.read (Fin C.n) J)
        (rebase γ (S.row (f.sumMap (Function.Embedding.refl J))) v)) := by
  have h := new_fixed (D.forward C).op _ ((D.forward C).raise_spec γ).law
    ((pinImage b a hb ha (C.c ∘ f) J (D.shift C).d _).comp (S.sample _))
    ((S.read (Fin C.n) J).comp (S.row (f.sumMap (Function.Embedding.refl J))))
    (MeasurableSet.univ.prod m) m (D.rho C f m) v
  unfold pinImage at h
  rw [common_rekey,← rebase_comp] at h
  exact h

def SamplerData.fixedReverse :=
  (D.reverse.raise γ).overBase (asComplete (exchange (inputs b a Unit) γ Y))

set_option maxHeartbeats 800000 in
theorem SamplerData.fixed_tau [PinSet J] {H : Set (J → Input)} (m : MeasurableSet H)
    (v : Extension γ (U (Unit ⊕ J))) :
    (D.fixedReverse γ).op.massOp.run (massAt (inputs b a J) H
      (crossColumn γ (S.read Unit J) v)) =
    massAt (inputs b a J) H (splitTuple _ b a Unit J (crossColumn γ (S.sample _) v)) := by
  have h := new_fixed D.reverse.op _ (D.reverse.raise_spec γ).law (S.read Unit J)
    ((splitTuple _ b a Unit J).comp (S.sample _)) m m (D.tau m) v
  rw [← rebase_comp] at h
  rw [cross_eq,cross_eq,split_exchange]
  exact (D.reverse.raise γ).over_mass _ m _ _ h

theorem SamplerData.fixed_hit (v : Extension γ (A Unit)) (n : v ≠ ⊥) :
    ∃ g, (D.fixedReverse γ).supp (((S.act Unit).append (fixedMotion Move γ)).map g v) ≠ ⊥ := by
  obtain ⟨g,h⟩ := D.reverse.raise_hit γ (fixedMotion Move γ) (S.act Unit) D.hit v n
  refine ⟨g,fun eq => h ?_⟩
  exact (exchange (inputs b a Unit) γ Y).injective (eq.trans (map_bot _).symm)

set_option maxHeartbeats 900000 in
def SamplerData.addFixed : SamplerData (S.addFixed γ) where
  groundProb F _ := Over.raise γ (D.groundProb F)
  posProb f := Over.raise γ (D.posProb f)
  shift := D.shift
  forward C := (D.forward C).raise γ
  reverse := D.fixedReverse γ
  rho := by
    intro C I J _ _ f H m v
    exact D.fixed_rho γ C f m v
  tau := by
    intro J _ H m v
    exact D.fixed_tau γ m v
  possible := D.fixed_possible γ
  hit := D.fixed_hit γ

theorem SamplerData.fixed_preserves :
    (S.fixedArrow γ).Preserves D (D.addFixed γ) :=
  ⟨fun F _ => Over.raise_coherent γ (D.groundProb F),
    fun f => Over.raise_coherent γ (D.posProb f),rfl,
    fun C => ((D.forward C).raise_spec γ).old,
    StateName.exchange_old γ _ D.reverse⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
