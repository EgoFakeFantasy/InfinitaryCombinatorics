import Formalizations.UniversalNull.FixedSamplerData
import Formalizations.UniversalNull.DiagonalFrame

/-! Possible positivity at a fresh diagonal input. The table is chosen
after shrinking the requested region and before transferring the mass
bound through its actual rekeying. -/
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

theorem TableShift.single_ac {C : Table} (s : TableShift (law b a) C)
    {J : Set Input} (j : J ⊆ (support C.c)ᶜ) :
    (inputs b a Unit).restrict (singleEquiv.symm ⁻¹' J) ≪
      (inputs b a Unit).map (rekeyMany s.d) := by
  intro E n
  let μ := inputs b a Unit
  let T := toMeasurable (μ.map (rekeyMany s.d)) E
  have m : MeasurableSet T := measurableSet_toMeasurable _ _
  have z : μ.map (rekeyMany s.d) T = 0 := (measure_toMeasurable E).trans n
  rw [Measure.map_apply (many_meas s.d) m,← (single_law b a).measure_preimage_equiv] at z
  have k : law b a (rekey s.d ⁻¹' (singleEquiv ⁻¹' T)) = 0 := z
  have h := (s.null _ (singleEquiv.measurable m)).mp k
  apply measure_mono_null (subset_toMeasurable _ E)
  rw [Measure.restrict_apply m,← (single_law b a).measure_preimage_equiv]
  refine measure_mono_null ?_ h
  intro x hx
  have q : singleEquiv.symm (singleEquiv x) ∈ J := hx.2
  exact ⟨j (by simpa using q),hx.1⟩

def SamplerData.diagForward (C : Table) :=
  ((D.forward C).lifted (many_meas (I := Unit) (D.shift C).d)
    (many_ns b a hb ha _)).choose

theorem SamplerData.diag_forward_spec (C : Table) :
    (D.forward C).Lifted (many_meas (I := Unit) (D.shift C).d)
      (many_ns b a hb ha _) (D.diagForward C) :=
  ((D.forward C).lifted (many_meas (I := Unit) (D.shift C).d)
    (many_ns b a hb ha _)).choose_spec

theorem SamplerData.diag_possible :
    ForwardPossible (law b a) (fun C v => (D.diagForward C).supp v ≠ ⊥) := by
  intro v nv L reg ε pos
  let e := renameInput (single_law b a) Y
  have ne : present _ _ (e v) ≠ ⊥ :=
    fun h => nv (e.injective ((show e v = ⊥ from h).trans (map_bot e).symm))
  have half := ENNReal.half_pos pos.ne'
  obtain ⟨K,k,sub,small,off⟩ := thin_region b a hb ha _ ne reg half
  let J := singleEquiv.symm ⁻¹' Kᶜ
  have mJ : MeasurableSet J := singleEquiv.symm.measurable k.meas.compl
  have r : singleEquiv ⁻¹' J = Kᶜ := by ext; simp [J]
  have out : present _ _ v ⊓ test (inputs b a Unit) Y J ≠ ⊥ := by
    intro z
    apply off
    have h := congrArg e (show v ⊓ inputEvent _ _ J = ⊥ from z)
    unfold e at h
    rw [OrderIso.map_inf,rename_test (single_law b a) mJ,r,OrderIso.map_bot] at h
    exact h
  obtain ⟨E,m,h⟩ := event_rep _ (present (inputs b a Unit) Y v)
  rw [← h] at out
  obtain ⟨q,nq,t,pt,lb⟩ := event_piece (distribution _ _) m mJ out
  obtain ⟨C,fit,hit⟩ := D.possible q nq K k _ half
  refine ⟨C,fits_trans sub small fit,?_⟩
  change (D.diagForward C).supp v ≠ ⊥
  rw [(D.diag_forward_spec C).supp,StateName.next,← h]
  exact rekey_positive _ _ _ _ _ (D.forward C).strict m J
    ((D.shift C).single_ac (compl_subset_compl.mpr fit.1)) hit pt lb

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
