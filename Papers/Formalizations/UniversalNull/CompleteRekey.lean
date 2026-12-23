import Formalizations.UniversalNull.BoundedDensity
import Formalizations.UniversalNull.RandomFunctor

/-! The Boolean inverse image of an arbitrary nonsingular input map
is complete. The map can kill positive events. Its projection is the
support of the image of each restricted kernel. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

open ProbabilityTheory MeasurableSpace

variable {M : Type u} [CompleteBooleanAlgebra M]
    {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] {μ : Measure Ω} {γ : Measure Γ}
    {k : Γ → Ω} (mk : Measurable k) (hk : QuasiMeasurePreserving k γ μ)

def pushed (γ : Measure Γ) [IsProbabilityMeasure γ] {S : Set (Point M × Γ)} (m : MeasurableSet S) :
    Kernel (Point M) Ω where
  toFun x := (γ.restrict (fibre S x)).map k
  measurable' := Measure.measurable_of_measurable_coe _ fun J mJ => by
    simp_rw [Measure.map_apply mk mJ,Measure.restrict_apply (mk mJ)]
    exact measurable_measure_prodMk_left (ν := γ) ((measurable_snd (mk mJ)).inter m)

variable [IsProbabilityMeasure γ]

theorem push_le {S : Set (Point M × Γ)} (m : MeasurableSet S) (x : Point M) :
    pushed mk γ m x ≤ γ.map k :=
  Measure.map_mono Measure.restrict_le_self mk

instance push_finite {S : Set (Point M × Γ)} (m : MeasurableSet S) :
    IsFiniteKernel (pushed mk γ m) where
  exists_univ_le := ⟨1,ENNReal.one_lt_top,fun x =>
    ((push_le mk m x) _).trans_eq (by rw [Measure.map_apply mk MeasurableSet.univ,
      preimage_univ,measure_univ])⟩

variable [IsProbabilityMeasure μ] [CountablyGenerated Ω]

include hk in
theorem rekey_adjoint (M : Type u) [CompleteBooleanAlgebra M] :
    ∃ r, GaloisConnection r (rekeyInput mk hk M) := by
  have step (v : Rand γ M) : ∃ u : Rand μ M,
      ∀ b, u ⊓ b = ⊥ ↔ v ⊓ rekeyInput mk hk M b = ⊥ := by
    obtain ⟨S,m,rfl⟩ := event_rep _ v
    let ν := pushed mk γ m
    let F (p : Point M × Ω) := ν.rnDeriv (Kernel.const _ μ) p.1 p.2
    have mf : Measurable F := Kernel.measurable_rnDeriv _ _
    have ac (x) : ν x ≪ μ :=
      (Measure.absolutelyContinuous_of_le (push_le mk m x)).trans hk.absolutelyContinuous
    refine ⟨event _ _ (measurableSet_lt (measurable_const (a := (0 : ℝ≥0∞))) mf),?_⟩
    intro b
    obtain ⟨E,me,rfl⟩ := event_rep _ b
    rw [positive_inter mf me,rekey_eq]
    let D := S ∩ ((fun p => (p.1,k p.2)) ⁻¹' E)
    have md : MeasurableSet D := m.inter ((measurable_fst.prodMk (mk.comp measurable_snd)) me)
    change _ ↔ event (order γ M) D md = ⊥
    rw [← le_bot_iff]
    change _ ↔ event (order γ M) D md ≤ event _ _ MeasurableSet.empty
    rw [event_le,eventually_curry_iff]
    apply eventually_congr
    apply Eventually.of_forall
    intro x
    have mx : MeasurableSet (fibre E x) := measurable_prodMk_left me
    have eq : (∫⁻ w in fibre E x, F (x,w) ∂μ) = ν x (fibre E x) :=
      (lintegral_congr_ae (ae_restrict_of_ae
        (Kernel.rnDeriv_eq_rnDeriv_measure (κ := ν) (η := Kernel.const _ μ) (a := x)))).trans
        (Measure.setLIntegral_rnDeriv' (ac x) mx)
    rw [eq]
    change (γ.restrict (fibre S x)).map k (fibre E x) = 0 ↔
      ∀ᵐ w ∂γ, (x,w) ∈ D → False
    rw [Measure.map_apply mk mx,Measure.restrict_apply (mk mx),inter_comm]
    exact compl_mem_ae_iff.symm
  choose r hr using step
  refine ⟨r,fun v b => ?_⟩
  rw [← disjoint_compl_right_iff,← disjoint_compl_right_iff,
    disjoint_iff,disjoint_iff,← map_compl',hr]

section Complete
variable {Ω' Γ' : Type} [MeasurableSpace Ω'] [MeasurableSpace Γ']
    [CountablyGenerated Ω'] [CountablyGenerated Γ']
    {μ' : Measure Ω'} {γ' : Measure Γ'} [IsProbabilityMeasure μ'] [IsProbabilityMeasure γ']
    {k' : Γ' → Ω'} (m : Measurable k') (h : QuasiMeasurePreserving k' γ' μ')

def changeInput (M : Type u) [CompleteBooleanAlgebra M] :
    CompleteLatticeHom (Extension μ' M) (Extension γ' M) :=
  let adj := rekey_adjoint m h M
  column (reindexed m h (present μ' M) (present γ' M))
    (fun v => (present μ' M).symm (adj.choose (present γ' M v)))
    (fun _ _ => (present μ' M).symm_apply_le.trans ((adj.choose_spec _ _).trans
      (present γ' M).le_symm_apply.symm))

theorem changeInput_eq (v : Extension μ' M) :
    present γ' M (changeInput m h M v) = rekeyInput m h M (present μ' M v) := rfl

theorem changeInput_base (a : M) :
    changeInput m h M (extend μ' M a) = extend γ' M a := rfl

theorem changeInput_rebase {A : Type u} [CompleteBooleanAlgebra A]
    (i : CompleteLatticeHom M A) (v : Extension μ' M) :
    changeInput m h A (rebase μ' i v) = rebase γ' i (changeInput m h M v) := by
  apply (present γ' A).injective
  rw [changeInput_eq,rebase_eq,rebase_eq,changeInput_eq]
  obtain ⟨E,me,e⟩ := event_rep _ (present μ' M v)
  rw [← e,rekey_eq,lift_eq]
  rfl

end Complete

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
