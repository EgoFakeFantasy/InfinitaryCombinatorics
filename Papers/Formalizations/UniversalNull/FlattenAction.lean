import Formalizations.UniversalNull.DisjointInputStep
import Formalizations.UniversalNull.InputNaturality

/-! Flattening two random steps respects both diagonal motions,
including the action on the base. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open MeasurableSpace
variable {Γ Ω Δ : Type} [MeasurableSpace Γ] [MeasurableSpace Ω] [MeasurableSpace Δ]
    [CountablyGenerated Γ] [CountablyGenerated Ω] [CountablyGenerated Δ]
    {γ : Measure Γ} {μ : Measure Ω} {δ : Measure Δ}
    [IsProbabilityMeasure γ] [IsProbabilityMeasure μ] [IsProbabilityMeasure δ]
    {M A : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra A]

def Motion.pair (s : Motion Move Γ γ) (t : Motion Move Ω μ) :
    Motion Move (Γ × Ω) (γ.prod μ) where
  k g := Prod.map (s.k g) (t.k g)
  meas g := (s.meas g).prodMap (t.meas g)
  ae g := (ns_pair (s.meas g) (s.ns g) (t.meas g) (t.ns g)).tendsto_ae
  one p := Prod.ext (s.one p.1) (t.one p.2)
  mul g h p := Prod.ext (s.mul g h p.1) (t.mul g h p.2)

theorem append_formula (α : Dynamics A) (s : Motion Move Γ γ) (g : Move) (p : Extension γ A) :
    (α.append s).map g p =
      changeInput (s.meas g) (s.ns g) A
        (rebase γ (CompleteLatticeHom.OrderIso.toCompleteLatticeHom (α.map g)) p) := rfl

theorem flatten_action (α : Dynamics A) (s : Motion Move Γ γ) (t : Motion Move Ω μ)
    (g : Move) (x : Extension μ (Extension γ A)) :
    flatten γ μ A (((α.append s).append t).map g x) =
      (α.append (s.pair t)).map g (flatten γ μ A x) := by
  let i := CompleteLatticeHom.OrderIso.toCompleteLatticeHom (α.map g)
  have e : CompleteLatticeHom.OrderIso.toCompleteLatticeHom ((α.append s).map g) =
      (changeInput (s.meas g) (s.ns g) A).comp (rebase γ i) := by
    apply CompleteLatticeHom.ext
    intro v
    rfl
  rw [append_formula,e,← rebase_comp,flatten_inputs,flatten_natural]
  rfl

theorem flatten_box (A : Type u) [CompleteBooleanAlgebra A] {J : Set Γ} {K : Set Ω}
    (mJ : MeasurableSet J) (mK : MeasurableSet K) :
    flatten γ μ A (extend μ _ (inputEvent γ A J) ⊓ inputEvent μ _ K) =
      inputEvent (γ.prod μ) A (J ×ˢ K) := by
  rw [InfHomClass.map_inf]
  apply (present _ _).injective
  rw [InfHomClass.map_inf,flatten_first γ μ A (inputEvent γ A J) (test_eq γ A mJ)]
  have eq : present (γ.prod μ) A (flatten γ μ A (inputEvent μ (Extension γ A) K)) =
      test (γ.prod μ) A (Prod.snd ⁻¹' K) := flatten_second γ μ A mK
  rw [eq,test_eq _ _ (measurable_snd mK)]
  change _ = test (γ.prod μ) A (J ×ˢ K)
  rw [test_eq _ _ (mJ.prod mK)]
  rfl

variable {e : Δ ≃ᵐ Γ} (π : MeasurePreserving e δ γ)

theorem return_inputs (p : Extension γ A) :
    changeInput e.symm.measurable (π.symm e).quasiMeasurePreserving A
      (changeInput e.measurable π.quasiMeasurePreserving A p) = p := by
  apply (present _ _).injective
  rw [changeInput_eq,changeInput_eq]
  obtain ⟨E,m,h⟩ := event_rep _ (present _ _ p)
  rw [← h,rekey_eq,rekey_eq]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun _ => by simp

def renameInput (A : Type u) [CompleteBooleanAlgebra A] : Extension γ A ≃o Extension δ A where
  toFun := changeInput e.measurable π.quasiMeasurePreserving A
  invFun := changeInput e.symm.measurable (π.symm e).quasiMeasurePreserving A
  left_inv := return_inputs π
  right_inv := return_inputs (π.symm e)
  map_rel_iff' := by
    intro x y
    refine ⟨fun h => ?_,fun h => OrderHomClass.mono
      (changeInput e.measurable π.quasiMeasurePreserving A) h⟩
    have le := OrderHomClass.mono
      (changeInput e.symm.measurable (π.symm e).quasiMeasurePreserving A) h
    exact (return_inputs π x).ge.trans (le.trans_eq (return_inputs π y))

theorem rename_natural (i : CompleteLatticeHom M A) (v : Extension γ M) :
    renameInput π A (rebase γ i v) = rebase δ i (renameInput π M v) :=
  changeInput_rebase e.measurable π.quasiMeasurePreserving i v

theorem rename_base (x : A) : renameInput π A (extend γ A x) = extend δ A x := rfl

theorem rename_test {J : Set Γ} (mJ : MeasurableSet J) :
    renameInput π A (inputEvent γ A J) = inputEvent δ A (e ⁻¹' J) := by
  apply (present δ A).injective
  change rekeyInput e.measurable π.quasiMeasurePreserving A (test γ A J) = test _ _ _
  rw [test_eq _ _ mJ,test_eq _ _ (e.measurable mJ)]
  rfl

theorem rename_action (α : Dynamics A) (s : Motion Move Γ γ) (t : Motion Move Δ δ)
    (compat : ∀ g y, s.k g (e y) = e (t.k g y)) (g : Move) (v : Extension γ A) :
    renameInput π A ((α.append s).map g v) =
      (α.append t).map g (renameInput π A v) := by
  apply (present δ A).injective
  change rekeyInput e.measurable π.quasiMeasurePreserving A
    (s.action α.map g (present γ A v)) =
      t.action α.map g (rekeyInput e.measurable π.quasiMeasurePreserving A (present γ A v))
  obtain ⟨E,m,h⟩ := event_rep _ (present γ A v)
  rw [← h,s.action_eq,rekey_eq,rekey_eq,t.action_eq]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun p => by simp only [mem_preimage,Motion.transform,compat]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
