import Formalizations.UniversalNull.BaireReading
import Formalizations.UniversalNull.CommonProductCharge

/-! Eventwise Borel readings of a pointwise extension. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open MeasureTheory Filter Set SamplerState
open scoped ENNReal Topology

variable {X : Type*} [TopologicalSpace X] [BaireSpace X] [MeasurableSpace X] [BorelSpace X]

def Readable (f : X → ℝ≥0∞) : Prop :=
  ∃ g, Measurable g ∧ f =ᶠ[residual X] g

def smooth (U : X → Ultrafilter X) (f : X → ℝ≥0∞) (x : X) := ((U x).map f).lim

omit [TopologicalSpace X] [BaireSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem smooth_tendsto (U : X → Ultrafilter X) (f : X → ℝ≥0∞) (x : X) :
    Tendsto f (U x : Filter X) (𝓝 (smooth U f x)) := Ultrafilter.le_nhds_lim _

theorem smooth_readable (U : X → Ultrafilter X)
    (lift : ∀ s : Set X, ∃ t, MeasurableSet t ∧ ∀ᶠ x in residual X, s ∈ U x ↔ x ∈ t)
    (f : X → ℝ≥0∞) : Readable (smooth U f) := by
  classical
  obtain ⟨D,c,d⟩ := TopologicalSpace.exists_countable_dense ℝ≥0∞
  let : Countable D := c.to_subtype
  choose E m e using fun r : D => lift {y | r.val < f y}
  refine ⟨fun x => ⨆ r : D, (E r).indicator (fun _ => r.val) x,
    Measurable.iSup (fun r => measurable_const.indicator (m r)),?_⟩
  filter_upwards [eventually_countable_forall.mpr e] with x ex
  have cv := smooth_tendsto U f x
  apply le_antisymm
  · by_contra! h
    obtain ⟨r,hr,lo,hi⟩ := d.exists_between h
    let j : D := ⟨r,hr⟩
    have yes : x ∈ E j := (ex j).mp (cv.eventually (lt_mem_nhds hi))
    exact lo.not_ge (le_iSup_of_le j (by rw [indicator_of_mem yes]))
  apply iSup_le
  intro r
  by_cases h : x ∈ E r
  · rw [indicator_of_mem h]
    exact ge_of_tendsto cv ((show ∀ᶠ y in (U x : Filter X), r.val < f y from
      (ex r).mpr h).mono fun _ hy => hy.le)
  rw [indicator_of_notMem h]
  exact bot_le

theorem smooth_eq (U : X → Ultrafilter X)
    (fix : ∀ s : Set X, MeasurableSet s → ∀ᶠ x in residual X, s ∈ U x ↔ x ∈ s)
    {f : X → ℝ≥0∞} (hf : Readable f) : smooth U f =ᶠ[residual X] f := by
  obtain ⟨g,mg,e⟩ := hf
  obtain ⟨T,sub,gt,dt⟩ := mem_residual.mp e
  obtain ⟨D,c,d⟩ := TopologicalSpace.exists_countable_dense ℝ≥0∞
  let : Countable D := c.to_subtype
  have er := fun r : D => fix {y | r.val < g y} (measurableSet_lt measurable_const mg)
  filter_upwards [eventually_countable_forall.mpr er,fix T gt.measurableSet,
    residual_of_dense_Gδ gt dt,e] with x ex et hx eq
  have cv : Tendsto g (U x : Filter X) (𝓝 (smooth U f x)) :=
    (smooth_tendsto U f x).congr' (mem_of_superset (et.mpr hx) sub)
  rw [eq]
  apply le_antisymm
  · by_contra! h
    obtain ⟨r,hr,lo,hi⟩ := d.exists_between h
    exact lo.not_gt ((ex ⟨r,hr⟩).mp (cv.eventually (lt_mem_nhds hi)))
  by_contra! h
  obtain ⟨r,hr,lo,hi⟩ := d.exists_between h
  have hh : ∀ᶠ y in (U x : Filter X), r < g y := (ex ⟨r,hr⟩).mpr hi
  exact lo.not_ge (ge_of_tendsto cv (hh.mono fun _ hy => hy.le))


variable {A B W C : Type*} [BooleanAlgebra A] [BooleanAlgebra B] [BooleanAlgebra W]
    [BooleanAlgebra C]

theorem regularize_charge (p : X → A → ℝ≥0∞) (hp : ∀ x, Charge (p x)) :
    ∃ q : X → A → ℝ≥0∞, (∀ x, Charge (q x)) ∧ (∀ a, Readable (fun x => q x a)) ∧
      ∀ a, Readable (fun x => p x a) → ∀ᶠ x in residual X, q x a = p x a := by
  obtain ⟨U,lift,fix⟩ := regularizing_filters X
  refine ⟨fun x a => smooth U (fun y => p y a) x,fun x => ?_,
    fun a => smooth_readable U lift _,fun a h => smooth_eq U fix h⟩
  have cv := fun a => smooth_tendsto U (fun y => p y a) x
  refine ⟨tendsto_nhds_unique (cv _) (tendsto_const_nhds.congr fun y => (hp y).1.symm),
    tendsto_nhds_unique (cv _) (tendsto_const_nhds.congr fun y => (hp y).2.1.symm),?_⟩
  exact fun a b d => tendsto_nhds_unique (cv _)
    (((cv a).add (cv b)).congr fun y => ((hp y).2.2 _ _ d).symm)

open Classical in
theorem readable_product (p : X → A → ℝ≥0∞) (hp : ∀ x, Charge (p x))
    (rp : ∀ a, Readable (fun x => p x a))
    (i : BoundedLatticeHom A B) (k : BoundedLatticeHom W B)
    (v : X → Point W)
    (rv : ∀ t, ∃ s : Set X, MeasurableSet s ∧ ∀ᶠ x in residual X, v x t ↔ x ∈ s)
    (f : BoundedLatticeHom C A) (g : BoundedLatticeHom C W)
    (π : W → C) (adj : GaloisConnection π g)
    (rect : ∀ a t, i a ⊓ k t = ⊥ → a ⊓ f (π t) = ⊥)
    (truth : ∀ x u, v x (g u) → p x (f u) = 1) :
    ∃ q : X → B → ℝ≥0∞, (∀ x, Charge (q x)) ∧ (∀ b, Readable (fun x => q x b)) ∧
      (∀ a, ∀ᶠ x in residual X, q x (i a) = p x a) ∧
      ∀ a t, ∀ᶠ x in residual X, q x (i a ⊓ k t) = if v x t then p x a else 0 := by
  choose z hz old cut using fun x =>
    (hp x).common_product i k (v x) f g π adj rect (truth x)
  obtain ⟨q,hq,rq,eq⟩ := regularize_charge z hz
  refine ⟨q,hq,rq,fun a => ?_,fun a t => ?_⟩
  · have read : Readable (fun x => z x (i a)) := by
      simp_rw [fun x => old x a]
      exact rp a
    exact (eq _ read).mono fun x h => h.trans (old x a)
  have read : Readable (fun x => z x (i a ⊓ k t)) := by
    obtain ⟨s,ms,es⟩ := rv t
    obtain ⟨l,ml,el⟩ := rp a
    refine ⟨s.indicator l,ml.indicator ms,?_⟩
    filter_upwards [es,el] with x ex ax
    rw [cut x a t,ex,ax,Set.indicator]
  exact (eq _ read).mono fun x h => h.trans (cut x a t)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
