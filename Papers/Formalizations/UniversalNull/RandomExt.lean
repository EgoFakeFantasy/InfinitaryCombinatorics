import Formalizations.UniversalNull.DisjointInputStep
import Formalizations.UniversalNull.CompleteRekey

/-! Equality of complete maps out of a random extension is determined
by the old algebra and the input tests. Product rectangles need not be
order dense. The equalizer is a sigma algebra. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

open MeasurableSpace
variable {Ω Γ Δ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace Δ]
    [CountablyGenerated Ω] [CountablyGenerated Γ] [CountablyGenerated Δ]
    {A B : Type u} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {γ : Measure Γ} [IsProbabilityMeasure γ]
    {δ : Measure Δ} [IsProbabilityMeasure δ]

theorem inputEvent_eq {J : Set Ω} (m : MeasurableSet J) :
    present μ A (inputEvent μ A J) = event _ _ (measurable_snd m) := test_eq _ _ m

def joint {E : Set (Point A × Ω)} (m : MeasurableSet E) : Extension μ A :=
  (present μ A).symm (event _ E m)

theorem joint_union {E : ℕ → Set (Point A × Ω)} (m : ∀ n, MeasurableSet (E n)) :
    joint (μ := μ) (MeasurableSet.iUnion m) = ⨆ n, joint (μ := μ) (m n) := by
  apply le_antisymm
  · exact (union_le m _).mpr (fun n => le_iSup (fun n => joint (μ := μ) (m n)) n)
  apply iSup_le
  exact (union_le m _).mp le_rfl

variable (f g : CompleteLatticeHom (Extension μ A) B)

structure JointAgree (E : Set (Point A × Ω)) : Prop where
  meas : MeasurableSet E
  eq : f (joint meas) = g (joint meas)

@[instance_reducible] def agreeSpace : MeasurableSpace (Point A × Ω) where
  MeasurableSet' := JointAgree f g
  measurableSet_empty := ⟨MeasurableSet.empty,(BotHomClass.map_bot f).trans
    (BotHomClass.map_bot g).symm⟩
  measurableSet_compl S h := by
    refine ⟨h.meas.compl,?_⟩
    change f ((joint h.meas)ᶜ) = g ((joint h.meas)ᶜ)
    rw [map_compl',h.eq,map_compl']
  measurableSet_iUnion E h := by
    let m := fun i => (h i).meas
    refine ⟨MeasurableSet.iUnion m,?_⟩
    rw [joint_union m,_root_.map_iSup,_root_.map_iSup]
    exact iSup_congr fun i => (h i).eq

theorem random_ext (old : ∀ a, f (extend μ A a) = g (extend μ A a))
    (inputs : ∀ J, MeasurableSet J → f (inputEvent μ A J) = g (inputEvent μ A J)) :
    f = g := by
  have total : (inferInstance : MeasurableSpace (Point A × Ω)) ≤ agreeSpace f g := by
    apply sup_le
    · rintro _ ⟨E,m,rfl⟩
      refine ⟨measurable_fst m,?_⟩
      let v := event (residual (Point A)) E m
      let a := (stoneTruth A).symm v
      have he : joint (μ := μ) (measurable_fst m) = extend μ A a := by
        have eq : v = stoneTruth A a := ((stoneTruth A).apply_symm_apply v).symm
        exact congrArg (fun z => pull Prod.fst measurable_fst
          (L := order μ A) (K := residual (Point A)) (by
            apply tendsto_def.mpr
            intro t ht
            apply eventually_curry_iff.mpr
            exact (show ∀ᶠ x in residual (Point A), x ∈ t from ht).mono
              fun _ hx => Eventually.of_forall fun _ => hx) z) eq
      rw [he,old]
    rintro _ ⟨J,m,rfl⟩
    refine ⟨measurable_snd m,?_⟩
    have e : joint (μ := μ) (A := A) (measurable_snd m) = inputEvent μ A J :=
      (inputEvent_eq m).symm
    rw [e,inputs J m]
  apply CompleteLatticeHom.ext
  intro v
  obtain ⟨E,m,r⟩ := event_rep _ (present μ A v)
  have h : JointAgree f g E := total E m
  have e : joint (μ := μ) (A := A) h.meas = v := r
  rw [← e,h.eq]

theorem rebase_test (i : CompleteLatticeHom A B) {J : Set Ω} (m : MeasurableSet J) :
    rebase μ i (inputEvent μ A J) = inputEvent μ B J := by
  apply (present μ B).injective
  rw [rebase_eq,inputEvent_eq m,inputEvent_eq m,lift_eq]
  rfl

theorem change_test {k : Γ → Ω} (mk : Measurable k) (hk : QuasiMeasurePreserving k γ μ)
    {J : Set Ω} (m : MeasurableSet J) :
    changeInput mk hk A (inputEvent μ A J) = inputEvent γ A (k ⁻¹' J) := by
  apply (present γ A).injective
  rw [changeInput_eq,inputEvent_eq m,inputEvent_eq (mk m),rekey_eq]
  rfl

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
