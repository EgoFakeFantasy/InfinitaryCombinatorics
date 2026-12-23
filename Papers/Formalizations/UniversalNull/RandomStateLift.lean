import Formalizations.UniversalNull.DerivativeProjection
import Formalizations.UniversalNull.ReadingSupport

/-! One strict state after appending a full random point to both
algebras. The target may be any presentation of the lower random step. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

variable {M A : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra A]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {W : Type*} [CompleteBooleanAlgebra W]
    (e : W ≃o Rand μ M)

def down : BoundedLatticeHom (Rand μ M) W := e.symm

def prefixMap : BoundedLatticeHom M W := (down e).comp (base μ M)

theorem prefix_adj (P : Law μ M) :
    GaloisConnection (fun d => P.proj (e d)) (prefixMap e) := by
  intro d m
  exact (P.adj _ _).trans e.le_symm_apply.symm

omit [IsProbabilityMeasure μ] in
theorem prefix_cv (U : Reading (down e)) (x : Point W) :
    Tendsto Prod.fst (U.filters x : Filter (Point M × Ω)) (𝓝 (stonePull (prefixMap e) x)) := by
  apply tendsto_def.mpr
  intro s hs
  obtain ⟨t,sub,op,hx⟩ := mem_nhds_iff.mp hs
  obtain ⟨a,ha,le⟩ := op _ hx
  have k : Prod.fst ⁻¹' traceSet a ∈ U.filters x :=
    (U.test x _ (measurable_fst (trace_open a).measurableSet)).mpr ha
  exact mem_of_superset k (fun _ h => sub (le h))

variable {i : CompleteLatticeHom M A} {p : Point M → A → ℝ≥0∞}
    (I : NameIntegral p) (Q : Law μ A)

variable [MeasurableSpace.CountablyGenerated Ω]

def densityName (U : Reading (down e)) (x : Point W) (b : Rand μ A) :=
  U.value ((mix_marginal I Q).density b) x

theorem named_density (U : Reading (down e)) (P : Law μ M) {r : A → M} (h : StrictName r p) :
    StrictName (fun b => down e (projection I Q b)) (densityName e I Q U) ∧
      (∀ b, Continuous (fun x => densityName e I Q U x b)) ∧
      ∀ a, ∀ᶠ x in residual (Point W),
        densityName e I Q U x (base μ A a) = p (stonePull (prefixMap e) x) a := by
  let H := mix_marginal I Q
  let z (x : Point W) (b : Rand μ A) := U.value (H.density b) x
  have cont (b) : Continuous (fun x => z x b) := U.continuous _
  have ch (x) : Charge (z x) := by
    apply U.charge (fun y b => H.density b y) _ _ _ x
    · exact eventually_curry_iff.mpr (Eventually.of_forall H.zero)
    · exact eventually_curry_iff.mpr (Eventually.of_forall H.normalized)
    exact fun b c d => eventually_curry_iff.mpr (Eventually.of_forall (H.add b c d))
  refine ⟨⟨ch,fun b => ⟨_,(cont b).measurable,EventuallyEq.rfl⟩,fun b => ?_⟩,cont,fun a => ?_⟩
  · exact U.positive e.symm.surjective (fun _ _ => e.symm.le_iff_le.mp) (H.measurable b)
  obtain ⟨v,hv,cv,eq⟩ := h.realize
  have agree : ∀ᶠ t in order μ M, v t.1 a = H.density (base μ A a) t := by
    apply eventually_curry_iff.mpr
    filter_upwards [eq a,mix_constant I Q h a] with y he hx
    exact hx.mono fun _ u => he.trans u.symm
  filter_upwards [(residual_pull (prefixMap e) _ (prefix_adj e P)).eventually (eq a)] with x hx
  apply Eq.trans _ hx
  exact tendsto_nhds_unique (U.cv _ x)
    (((cv a).continuousAt.tendsto.comp (prefix_cv e U x)).congr' (agree.filter_mono (U.fine x)))

theorem strict_density (P : Law μ M) {r : A → M} (h : StrictName r p) :
    ∃ z : Point W → Rand μ A → ℝ≥0∞,
      StrictName (fun b => down e (projection I Q b)) z ∧
      (∀ b, Continuous (fun x => z x b)) ∧
      ∀ a, ∀ᶠ x in residual (Point W),
        z x (base μ A a) = p (stonePull (prefixMap e) x) a := by
  obtain ⟨U⟩ := reading_exists (down e)
  exact ⟨_,named_density e I Q U P h⟩

theorem square_state (P : Law μ M) (Q : Law μ A) (h : StrictName (project i) p) :
    ∃ (r : Rand μ A → W) (z : Point W → Rand μ A → ℝ≥0∞),
      GaloisConnection r ((lift μ i).comp (e : BoundedLatticeHom W (Rand μ M))) ∧
      (∀ a, r (base μ A a) = prefixMap e (project i a)) ∧ StrictName r z ∧
      (∀ b, Continuous (fun x => z x b)) ∧
      ∀ a, ∀ᶠ x in residual (Point W),
        z x (base μ A a) = p (stonePull (prefixMap e) x) a := by
  obtain ⟨J⟩ := h.integral
  obtain ⟨z,hz,cz,eq⟩ := strict_density e J Q P h
  refine ⟨_,z,fun b d => ?_,fun a => ?_,hz,cz,eq⟩
  · exact e.symm_apply_le.trans (projection_adj J Q P h b (e d))
  exact congrArg (down e) (projection_base J Q h a)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
