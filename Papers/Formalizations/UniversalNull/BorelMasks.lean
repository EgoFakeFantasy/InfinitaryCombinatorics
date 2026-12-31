import Formalizations.UniversalNull.BoxExt
import Formalizations.UniversalNull.InitialForward

/-! A finitely additive prefix state gives a countably additive
marginal in the extra inputs. This permits all Borel masks. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Birth
open scoped InfinitaryCombinatorics.Forcing
variable {Z : Type u} [TopologicalSpace Z] {I J K : Type}

open MeasurableSpace MassOp
variable {Y M : Type u} [CompleteBooleanAlgebra Y] [CompleteBooleanAlgebra M]
    {Ω : Type} [MeasurableSpace Ω] [CountablyGenerated Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : Point M → Y → ℝ≥0∞}

theorem state_measure (D : NameIntegral p) (v : Extension μ Y) (x : Point M) :
    ∃ ν : Measure Ω, IsFiniteMeasure ν ∧
      ∀ H, MeasurableSet H → ν H = D.massOp.run (massAt μ H v) x := by
  let m := (mix_marginal D (distribution μ Y)).slices x
  refine ⟨m.sectionMeasure (present μ Y v),inferInstance,?_⟩
  intro H mh
  unfold massAt
  rw [m.section_apply _ mh,integrate_trace,inf_comm]
  rfl

theorem input_measure (v : Extension μ M) (x : Point M) :
    ∃ ν : Measure Ω, IsFiniteMeasure ν ∧ ∀ H, MeasurableSet H → ν H = massAt μ H v x := by
  obtain ⟨D⟩ := (boolean_state_strict (BoundedLatticeHom.id M)).integral
  obtain ⟨ν,f,h⟩ := state_measure D v x
  refine ⟨ν,f,fun H m => ?_⟩
  rw [h _ m,eval_mass]
  rfl

variable [Fintype J] {ν : Measure (J → Input)} [IsProbabilityMeasure ν]

theorem all_masks (D : NameIntegral p) (v : Extension (μ.prod ν) Y) (w : Extension ν M)
    (eq : ∀ c : J → Cell,
      D.massOp.run (massAt (μ.prod ν) (univ ×ˢ rectangle c) v) = massAt ν (rectangle c) w)
    {H : Set (J → Input)} (m : MeasurableSet H) :
    D.massOp.run (massAt (μ.prod ν) (univ ×ˢ H) v) = massAt ν H w := by
  funext x
  obtain ⟨α,fin,r⟩ := state_measure D v x
  obtain ⟨β,_,s⟩ := input_measure w x
  have h (K : Set (J → Input)) (mk : MeasurableSet K) :
      α.map Prod.snd K = D.massOp.run (massAt (μ.prod ν) (univ ×ˢ K) v) x := by
    rw [Measure.map_apply measurable_snd mk,show Prod.snd ⁻¹' K = (univ : Set Ω) ×ˢ K by
      ext; simp,r _ (MeasurableSet.univ.prod mk)]
  have e : α.map Prod.snd = β := by
    apply box_ext
    intro c
    rw [h _ (rectangle_meas c),eq,s _ (rectangle_meas c)]
  rw [← h H m,e,s H m]

section
variable [Nonempty Z] [CompactSpace Z] {F : Type} [Fintype I]
variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

variable {e : ForestBA Z ≃o events (residual (World Z))}
    {α : Dynamics (ForestBA Z)}
    {i : CompleteLatticeHom (RowBA Z (I ⊕ J)) (Extension (inputs b a (I ⊕ J)) (ForestBA Z))}
    {j : CompleteLatticeHom (RowBA Z J) (Extension (inputs b a J) (ForestBA Z))}
    {V : CompleteLatticeHom (RowBA Z (F ⊕ J)) (Extension (inputs b a J) (MountBA Z F))}
    {c : F → Cell} (s : Installed Z (law b a) c) (f : I ↪ F)

variable (rep : ∀ p, e (cone p) = opens p)


variable (hi : Sampling b a hb ha e α i) (hj : Sampling b a hb ha e α j)
    (hv : ReadsOn b a hb ha α j V) (D : NameIntegral (booleanState (installHom s e)))


include rep hi hj hv in
theorem forward_borel {H : Set (J → Input)} (mh : MeasurableSet H)
    (x : RowBA Z (I ⊕ J)) :
    D.massOp.run (massAt ((pinLaw b (c ∘ f)).prod (inputs b a J)) (univ ×ˢ H)
      (pinImage b a hb ha (c ∘ f) J s.d _ (i x))) =
    massAt (inputs b a J) H (V (rowsMap (f.sumMap (Function.Embedding.refl J)) x)) :=
  all_masks D _ _ (fun u => forward_identity b a hb ha s f rep hi hj hv D u x) mh

end

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
