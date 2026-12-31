import Formalizations.UniversalNull.StoneReading
import Formalizations.UniversalNull.LabelAverage
import InfinitaryCombinatorics.Forcing.OrderProjection

/-! A single coherent integral for all bounded functions on the upper
Stone space. The value of each function varies continuously on the base. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set Filter SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

variable {M A : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra A]
    {p : Point M → A → ℝ≥0∞}

structure NameIntegral (p : Point M → A → ℝ≥0∞) where
  op : Point M → Integral A
  unit : ∀ x r, op x (fun _ => r) = r
  hom : ∀ x r, r ≠ ∞ → ∀ f, op x (fun y => r * f y) = r * op x f
  read : ∀ a, ∀ᶠ x in residual (Point M),
    op x ((traceSet a).indicator (fun _ => 1)) = p x a
  cont : ∀ f, Continuous (fun x => op x f)

theorem StrictName.integral {r : A → M} (h : StrictName r p) : Nonempty (NameIntegral p) := by
  choose J one hom pin using fun x => (h.charge x).integral
  obtain ⟨F⟩ := reading_exists (truthInv M)
  let op (x : Point M) : Integral A := {
    toFun := fun f => F.value (fun y => J y f) x
    map_zero' := tendsto_nhds_unique (F.cv _ x)
      (tendsto_const_nhds.congr fun y => (map_zero (J y)).symm)
    map_add' := fun f g => tendsto_nhds_unique (F.cv _ x)
      (((F.cv (fun y => J y f) x).add (F.cv (fun y => J y g) x)).congr
        fun y => (map_add (J y) f g).symm) }
  refine ⟨⟨op,fun x r => ?_,fun x r hr f => ?_,fun a => ?_,fun _ => F.continuous _⟩⟩
  · exact tendsto_nhds_unique (F.cv (fun y => J y (fun _ => r)) x)
      (tendsto_const_nhds.congr fun y => (one y r).symm)
  · change F.value (fun y => J y (fun z => r * f z)) x = r * F.value (fun y => J y f) x
    simp_rw [fun y => hom y r hr f]
    exact F.hom _ hr _ _
  change F.value (fun y => J y ((traceSet a).indicator (fun _ => 1))) =ᶠ[residual _] _
  simp_rw [fun y => pin y a]
  exact F.realize (h.read a)

theorem positive_piece {f : Point A → ℝ≥0∞} (cf : Continuous f) {a : A}
    (hf : ∀ᶠ y in residual (Point A), 0 < f y ↔ y a)
    (b : A) (ne : b ≠ ⊥) (sub : b ≤ a) :
    ∃ d, d ≠ ⊥ ∧ d ≤ b ∧ ∃ r : ℝ≥0∞, 0 < r ∧ r ≠ ∞ ∧
      ∀ y : Point A, y d → r ≤ f y := by
  obtain ⟨y,hy,h⟩ := (dense_of_mem_residual hf).inter_open_nonempty _
    (trace_open b) (point_of_pos ne)
  obtain ⟨r,hr,lt⟩ := exists_between (h.mpr ((trace_le _ _).mpr sub hy))
  have op : IsOpen {z | r < f z} := isOpen_lt continuous_const cf
  obtain ⟨d,hd,le⟩ := ((trace_open b).inter op) y ⟨hy,lt⟩
  refine ⟨d,fun e => ?_,(trace_le _ _).mp fun _ hz => (le hz).1,
    r,hr,ne_top_of_lt lt,fun z hz => le_of_lt (le hz).2⟩
  simp [traceSet,e] at hd

variable (I : NameIntegral p)

theorem NameIntegral.lower {f : Point A → ℝ≥0∞} {d : A} {r : ℝ≥0∞}
    (fin : r ≠ ∞) (lb : ∀ y : Point A, y d → r ≤ f y) :
    ∀ᶠ x in residual (Point M), r * p x d ≤ I.op x f := by
  filter_upwards [I.read d] with x hx
  rw [← hx,← I.hom x r fin]
  apply RandomState.mono
  intro y
  by_cases hy : y d
  · simp only [indicator_of_mem (show y ∈ traceSet d from hy),mul_one]
    exact lb y hy
  simp [indicator_of_notMem (show y ∉ traceSet d from hy)]

theorem NameIntegral.support {i : CompleteLatticeHom M A} (h : StrictName (project i) p)
    {f : Point A → ℝ≥0∞} (cf : Continuous f) (unit : ∀ y, f y ≤ 1)
    {a : A} (hf : ∀ᶠ y in residual (Point A), 0 < f y ↔ y a) :
    ∀ᶠ x in residual (Point M), 0 < I.op x f ↔ x (project i a) := by
  obtain ⟨c,hc⟩ := trace_rep _ (measurableSet_lt measurable_const (I.cont f).measurable)
  have up : c ≤ project i a := by
    apply (trace_residual_le _ _).mp
    filter_upwards [I.read a,hc,h.support a] with x eq he hx
    intro hy
    apply hx.mp
    rw [← eq]
    apply (show 0 < I.op x f from he.mp hy).trans_le
    apply RandomState.mono
    intro y
    by_cases e : y a
    · rw [indicator_of_mem (show y ∈ traceSet a from e)]
      exact unit _
    rw [indicator_of_notMem (show y ∉ traceSet a from e)]
    apply le_of_eq
    apply clopen_eq cf (a := aᶜ) _ y (by rw [map_compl']; exact e)
    filter_upwards [hf] with z ez
    rw [map_compl']
    exact fun k => nonpos_iff_eq_zero.mp (not_lt.mp (fun g => k (ez.mp g)))
  have lo : project i a ≤ c := by
    apply (project_le i).mpr
    rw [← disjoint_compl_right_iff,disjoint_iff]
    by_contra ne
    obtain ⟨d,nd,le,r,hr,fin,lb⟩ := positive_piece cf hf _ ne inf_le_left
    have bound : project i d ≤ c := by
      apply (trace_residual_le _ _).mp
      filter_upwards [h.support d,I.lower fin lb,hc] with x hx l e
      exact fun hy => e.mpr ((ENNReal.mul_pos hr.ne' (hx.mpr hy).ne').trans_le l)
    exact nd (bot_unique ((le_inf ((project_le i).mp bound)
      (le.trans inf_le_right)).trans inf_compl_eq_bot.le))
  rw [← le_antisymm up lo]
  exact hc.mono fun _ e => e.symm


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
