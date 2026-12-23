import Formalizations.UniversalNull.StateRules
import Formalizations.UniversalNull.RectangleSqueeze

/-! Equality of the two conditional readings on a meet-closed dense
set determines all joint events. The left-hand side is integrated by
the given finitely additive state, the right-hand side uses a complete
embedding. Neither side requires a common exceptional set. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open MeasurableSpace MassOp

variable {S M A : Type u} [CompleteBooleanAlgebra S] [CompleteBooleanAlgebra M]
    [CompleteBooleanAlgebra A]
    {Γ Ω Δ Λ : Type} [MeasurableSpace Γ] [MeasurableSpace Ω]
    [MeasurableSpace Δ] [MeasurableSpace Λ]
    [CountablyGenerated Γ] [CountablyGenerated Ω] [CountablyGenerated Δ] [CountablyGenerated Λ]
    {γ : Measure Γ} {μ : Measure Ω} {δ : Measure Δ} {ν : Measure Λ}
    [IsProbabilityMeasure γ] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure δ] [IsProbabilityMeasure ν]
    {p : Point M → A → ℝ≥0∞} {r : A → M} (I : NameIntegral p)

theorem mass_rep {T : Set Λ} (mT : MeasurableSet T) (v : Extension ν M)
    {E : Set (Point M × Λ)} (m : MeasurableSet E)
    (e : event (order ν M) E m = present ν M v) :
    ∀ᶠ x in residual (Point M), (ν.restrict T).real (fibre E x) = (massAt ν T v x).toReal := by
  unfold massAt
  rw [integrate_trace,← e,test_eq _ _ mT]
  filter_upwards [(distribution ν M).mass _ ((measurable_snd mT).inter m)] with x h
  change _ = ((distribution ν M).p x (event _ _ ((measurable_snd mT).inter m))).toReal
  rw [h,measureReal_def,Measure.restrict_apply (show MeasurableSet (fibre E x) from
    measurable_prodMk_left m),inter_comm]
  rfl

theorem mass_top {T : Set Λ} (mT : MeasurableSet T) (x : Point M) :
    massAt ν T ⊤ x = ν T := by
  unfold massAt
  rw [integrate_trace,TopHomClass.map_top,inf_top_eq]
  exact (distribution ν M).test_mass mT x

theorem present_lub (j : CompleteLatticeHom S (Extension ν M)) (s : Set S) :
    IsLUB ((fun v => present ν M (j v)) '' s) (present ν M (j (sSup s))) := by
  rw [map_sSup]
  simpa only [image_image,Function.comp_def] using
    ((present ν M).isLUB_image').mpr (isLUB_sSup (j '' s))

set_option maxHeartbeats 700000 in
theorem dense_identity (i : BoundedLatticeHom S (Extension μ A))
    (j : CompleteLatticeHom S (Extension ν M)) (H : Set Ω)
    {T : Set Λ} (mT : MeasurableSet T)
    (D : Set S) (zero : ⊥ ∈ D) (one : ⊤ ∈ D)
    (inter : ∀ u ∈ D, ∀ v ∈ D, u ⊓ v ∈ D)
    (dense : ∀ x, x ≠ ⊥ → ∃ d ∈ D, d ≠ ⊥ ∧ d ≤ x)
    (old : ∀ v ∈ D, I.massOp.run (massAt μ H (i v)) = massAt ν T (j v)) (v : S) :
    I.massOp.run (massAt μ H (i v)) = massAt ν T (j v) := by
  let P := distribution μ A
  let k := (show BoundedLatticeHom S (Rand μ A) from
    (show BoundedLatticeHom (Extension μ A) (Rand μ A) from present μ A).comp i)
  let l := (show BoundedLatticeHom S (Rand ν M) from
    (show BoundedLatticeHom (Extension ν M) (Rand ν M) from present ν M).comp j.toBoundedLatticeHom)
  let t := test μ A H
  let q := fun d x => (mix I P x (t ⊓ k d)).toReal
  have rep (d : S) (x) : q d x = (I.massOp.run (massAt μ H (i d)) x).toReal := by
    unfold massAt
    rw [integrate_trace]
    rfl
  have mp (d) : Measurable (q d) := (I.cont _).measurable.ennreal_toReal
  have inc (a b : S) (le : a ≤ b) : ∀ᶠ x in residual (Point M), q a x ≤ q b x := by
    apply Eventually.of_forall
    intro x
    have c := mix_charge I P x
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((c.mono le_top).trans_eq c.2.1)) (c.mono (inf_le_inf le_rfl (OrderHomClass.mono k le)))
  have val (a b : S) (x) : q (a ⊔ b) x + q (a ⊓ b) x = q a x + q b x := by
    have e := (mix_charge I P x).valuation (t ⊓ k a) (t ⊓ k b)
    rw [← inf_sup_left,inf_inf_inf_comm,inf_idem] at e
    unfold q
    rw [SupHomClass.map_sup,InfHomClass.map_inf]
    exact e
  have comp (a : S) : ∀ᶠ x in residual (Point M), q aᶜ x = (ν.restrict T).real univ - q a x := by
    apply Eventually.of_forall
    intro x
    have e := val aᶜ a x
    have bot : q ⊥ x = 0 := by
      unfold q
      rw [BotHomClass.map_bot,inf_bot_eq,(mix_charge I P x).1,ENNReal.toReal_zero]
    rw [sup_comm,inf_comm aᶜ,sup_compl_eq_top,inf_compl_eq_bot,bot,add_zero,
      rep,old _ one,TopHomClass.map_top,mass_top mT] at e
    rw [eq_sub_iff_add_eq,← e,measureReal_def,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  have tests (d : S) (hd : d ∈ D) : ∃ E, ∃ me : MeasurableSet E, event (order ν M) E me = l d ∧
      ∀ᶠ x in residual (Point M), (ν.restrict T).real (fibre E x) = q d x := by
    obtain ⟨E,m,e⟩ := event_rep _ (l d)
    refine ⟨E,m,e,?_⟩
    filter_upwards [mass_rep mT (j d) m e] with x h
    rw [rep,old d hd,h]
  obtain ⟨V,m,e⟩ := event_rep _ (l v)
  have eq := squeeze_rectangles ν T mT l (present_lub j) D zero one inter dense q mp inc comp
    (fun a b => Eventually.of_forall (val a b)) tests v V m e
  apply equal_continuous (I.cont _) (integrate_cont _ _ _ _)
  filter_upwards [eq,mass_rep mT (j v) m e] with x hx h
  rw [rep] at hx
  have ub := (I.massOp.mono (g := fun _ => 1) (mass_bound H (i v))).trans (I.massOp.const 1)
  exact (ENNReal.toReal_eq_toReal_iff'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (ub x))
    (ne_top_of_le_ne_top ENNReal.one_ne_top (mass_bound T (j v) x))).mp (hx.symm.trans h)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
