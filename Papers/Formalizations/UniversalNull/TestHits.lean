import Formalizations.UniversalNull.FibreCuts

/-! If an invariant event has no old refinement, every old test whose
section is fixed by the other moves must hit its complement. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open MeasurableSpace
universe v
variable {κ : Type v} [Preorder κ] [IsDirectedOrder κ]
    {B : κ → Type u} [∀ i, CompleteBooleanAlgebra (B i)]
    {A : Type u} [CompleteBooleanAlgebra A]
variable {H : Subgroup Move} {b : A} {F : Stages B A}
    {μ : Measure Input} [IsProbabilityMeasure μ] (s : Motion Move Input μ)
    {K S : Set (Point A × Input)}

theorem hits_of_no_old (d : F.DenseAt H b)
    (m : MeasurableSet K) (inv : FixedFibre μ F.act H K)
    (bd : event (order μ A) K m ≤ base μ A b)
    (no : ∀ z, (F.append s).Old z → z ≤ (present μ A).symm (event _ K m) → z = ⊥)
    (ms : MeasurableSet S) (sfix : FixedFibre μ F.act H S)
    (old : (F.append s).Old ((present μ A).symm (event _ S ms))) :
    Hits (residual (Point A)) μ (fun x => (fibre K x)ᶜ) (fibre S) := by
  have diff : FixedFibre μ F.act H (S \ K) := by
    intro g hg
    filter_upwards [sfix g hg,inv g hg] with x hx k
    filter_upwards [hx,k] with y hy u
    exact and_congr hy (not_congr u)
  obtain ⟨a,ha,ea⟩ := fixed_cut μ ms sfix 0
  obtain ⟨t,ht,et⟩ := fixed_cut μ (ms.diff m) diff 0
  have read : ∀ᶠ x in residual (Point A), x (a ⊓ tᶜ) ↔
      0 < μ.real (fibre S x) ∧ (∀ᵐ y ∂μ, (x,y) ∈ S → (x,y) ∈ K) := by
    filter_upwards [ea,et] with x u v
    rw [InfHomClass.map_inf,map_compl']
    change (x a ∧ ¬ x t) ↔ _
    rw [u,v,not_lt,fibre_zero]
    exact and_congr_right fun _ => eventually_congr (Eventually.of_forall fun y => by
      change (¬ ((x,y) ∈ S ∧ (x,y) ∉ K)) ↔ _
      tauto)
  have zero : a ⊓ tᶜ = ⊥ := by
    by_contra nz
    have le : a ⊓ tᶜ ≤ b := by
      apply (trace_residual_le _ _).mp
      filter_upwards [read,eventually_curry_iff.mp ((event_le _ (ht :=
        measurable_fst (trace_open b).measurableSet)).mp bd)] with x hx k
      intro h
      obtain ⟨pos,sub⟩ := hx.mp h
      by_contra nb
      apply pos.not_ge
      apply (fibre_zero μ).mpr
      filter_upwards [sub,k] with y hy u
      exact fun a => nb (u (hy a))
    obtain ⟨r,hr,nr,l⟩ := d _ nz le (fun g hg => by
      rw [InfHomClass.map_inf,map_compl',ha g hg,ht g hg])
    have good := (trace_residual_le _ _).mpr l
    have le' : base μ A r ⊓ event (order μ A) S ms ≤ event _ K m := by
      apply (event_le _ (hs := (measurable_fst (trace_open r).measurableSet).inter ms)).mpr
      apply eventually_curry_iff.mpr
      filter_upwards [read,good] with x hx k
      by_cases e : x r
      · exact (hx.mp (k e)).2.mono fun _ h u => h u.2
      exact Eventually.of_forall fun _ u => (e u.1).elim
    have z : base μ A r ⊓ event (order μ A) S ms = ⊥ :=
      no _ ((hr.append F s).inf old) le'
    have bad := eventually_curry_iff.mp ((event_le _ (hs :=
      (measurable_fst (trace_open r).measurableSet).inter ms) (ht := MeasurableSet.empty)).mp z.le)
    apply nr
    apply bot_unique
    apply (trace_residual_le _ _).mp
    filter_upwards [bad,read,good] with x hx u k
    intro xr
    exact (((u.mp (k xr)).1).not_ge ((fibre_zero μ).mpr
      (hx.mono fun _ f v => f ⟨xr,v⟩))).elim
  filter_upwards [read] with x hx
  intro h
  apply (fibre_zero μ).mp
  by_contra! pos
  have hit := hx.mpr ⟨pos,h.mono fun _ k a => not_not.mp (k a)⟩
  rw [zero,BotHomClass.map_bot] at hit
  exact hit.elim

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
