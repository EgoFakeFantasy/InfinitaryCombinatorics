import Formalizations.UniversalNull.ForestFinite

/-! Arbitrary joins in the category-then-random order. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open MeasureTheory MeasurableSpace Filter Set Synchronous KeyFiltration DiagonalDensity
open scoped Topology

variable {X ι : Type*} [TopologicalSpace X] [BaireSpace X] [MeasurableSpace X] [BorelSpace X]

theorem open_join {α : Type*} (s : α → Set X) (hs : ∀ i, MeasurableSet (s i)) :
    ∃ u : Set X, IsOpen u ∧ (∀ i, ∀ᶠ x in residual X, x ∈ s i → x ∈ u) ∧
      ∀ v : Set X, MeasurableSet v → (∀ i, ∀ᶠ x in residual X, x ∈ s i → x ∈ v) →
        ∀ᶠ x in residual X, x ∈ u → x ∈ v := by
  choose t ht eq using fun i => (hs i).residualEq_isOpen
  refine ⟨⋃ i, t i,isOpen_iUnion ht,fun i => ?_,?_⟩
  · filter_upwards [eq i] with x hx
    exact fun h => mem_iUnion.mpr ⟨i,hx.mp h⟩
  intro v hv bound
  obtain ⟨w,hw,ew⟩ := hv.residualEq_isOpen
  filter_upwards [ew,closure_residualEq hw.isLocallyClosed] with x ex ax
  intro h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  apply ex.mpr
  apply ax.mp
  by_contra no
  have d := dense_of_mem_residual (show {y | y ∈ t i → y ∈ w} ∈ residual X from by
    filter_upwards [eq i,ew,bound i] with y a b c
    exact fun hy => b.mp (c (a.mpr hy)))
  obtain ⟨y,⟨hy,ny⟩,gy⟩ := d.inter_open_nonempty _ ((ht i).inter isClosed_closure.isOpen_compl)
    ⟨x,hi,no⟩
  exact ny (subset_closure (gy hy))

def boxesAt (n : ℕ) (x : ι → Input) := fun i => slot n (x i)

@[instance_reducible] def jointLevel (n : ℕ) : MeasurableSpace (ι → Input) where
  MeasurableSet' A := MeasurableSet A ∧ ∀ x y : ι → Input, (∀ i, code n (x i) = code n (y i)) → (x ∈ A ↔ y ∈ A)
  measurableSet_empty := ⟨MeasurableSet.empty, fun _ _ _ => Iff.rfl⟩
  measurableSet_compl := fun _ h => ⟨h.1.compl, fun x y eq => not_congr (h.2 x y eq)⟩
  measurableSet_iUnion := by
    intro f h
    refine ⟨MeasurableSet.iUnion fun i => (h i).1, fun x y eq => ?_⟩
    simp only [mem_iUnion]
    exact exists_congr fun i => (h i).2 x y eq

def jointLevels (ι : Type*) : Filtration ℕ (inferInstance : MeasurableSpace (ι → Input)) where
  seq := jointLevel
  mono' := fun _ _ h _ hs => ⟨hs.1, fun x y eq => hs.2 x y (fun i => truncate h (eq i))⟩
  le' := fun _ _ hs => hs.1


theorem joint_generates : (⨆ n, jointLevels ι n) = (inferInstance : MeasurableSpace (ι → Input)) := by
  refine le_antisymm (iSup_le (jointLevels ι).le) ?_
  change (⨆ i : ι, (inferInstance : MeasurableSpace Input).comap (fun x : ι → Input => x i)) ≤ _
  apply iSup_le
  intro i
  rw [← generates,MeasurableSpace.comap_iSup]
  apply iSup_le
  intro n
  apply le_trans _ (le_iSup (jointLevels ι).seq n)
  apply measurable_iff_comap_le.mp
  intro U hu
  exact ⟨measurable_pi_apply i hu.1, fun x y e => hu.2 _ _ (e i)⟩

variable [Fintype ι]

theorem box_mem (n : ℕ) (x : ι → Input) :
    MeasurableSet[jointLevels ι n] (rectangle (boxesAt n x)) := by
  refine ⟨MeasurableSet.pi countable_univ fun i _ => cyl_measurable _, fun y z e => ?_⟩
  simp only [rectangle,Set.mem_pi,mem_univ,true_implies,cyl,mem_ofPred_eq,boxesAt,slot,e]

omit [Fintype ι] in
theorem box_atom (n : ℕ) (x : ι → Input) (U : Set (ι → Input))
    (hu : MeasurableSet[jointLevels ι n] U) (hx : x ∈ U) : rectangle (boxesAt n x) ⊆ U :=
  fun y hy => (hu.2 y x fun i => hy i (mem_univ _)).mpr hx


def decodeBoxes (u : (ι → Cell) → Set X) : Set (X × (ι → Input)) :=
  {w | ∀ᶠ n in atTop, w.1 ∈ u (boxesAt n w.2)}

omit [BaireSpace X] in
theorem measurable_decode {u : (ι → Cell) → Set X} (hu : ∀ c, IsOpen (u c)) :
    MeasurableSet (decodeBoxes u) := by
  have each (n : ℕ) : MeasurableSet {w : X × (ι → Input) | w.1 ∈ u (boxesAt n w.2)} := by
    have h (c : ι → Cell) : MeasurableSet {y : ι → Input | boxesAt n y = c} := by
      by_cases e : ∃ z, boxesAt n z = c
      · obtain ⟨z,rfl⟩ := e
        have eq : {y : ι → Input | boxesAt n y = boxesAt n z} = rectangle (boxesAt n z) := by
          ext y
          simp [funext_iff,boxesAt,slot,rectangle,Set.mem_pi,cyl]
        rw [eq]
        exact (jointLevels ι).le n _ (box_mem n z)
      have eq : {y : ι → Input | boxesAt n y = c} = ∅ := eq_empty_of_forall_notMem fun y a => e ⟨y,a⟩
      rw [eq]
      exact MeasurableSet.empty
    convert MeasurableSet.iUnion (fun c => (hu c).measurableSet.prod (h c)) using 1
    ext w
    simp
  simp only [decodeBoxes,eventually_atTop,ofPred_exists,ofPred_forall]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => each j

variable (μ : Measure (ι → Input)) [IsProbabilityMeasure μ]
def heavy (E : Set (X × (ι → Input))) (c : ι → Cell) :=
  {x | (1:ℝ)/2 < average μ (Prod.mk x ⁻¹' E) (rectangle c)}

omit [TopologicalSpace X] [BaireSpace X] [BorelSpace X] in
theorem decode_exact (pos : ∀ c, 0 < μ.real (rectangle c))
    {E : Set (X × (ι → Input))} (hE : MeasurableSet E) (x : X) :
    ∀ᵐ y ∂μ, (x,y) ∈ decodeBoxes (heavy μ E) ↔ (x,y) ∈ E := by
  let K := Prod.mk x ⁻¹' E
  have hk : MeasurableSet K := hE.preimage measurable_prodMk_left
  let f := K.indicator (fun _ => (1 : ℝ))
  have hf : Integrable f μ := (integrable_const (1 : ℝ)).indicator hk
  have hm : StronglyMeasurable[⨆ n, jointLevels ι n] f := by
    rw [joint_generates]
    exact stronglyMeasurable_const.indicator hk
  filter_upwards [hf.tendsto_ae_condExp (ℱ := jointLevels ι) hm] with y hy
  have t : Tendsto (fun n => average μ K (rectangle (boxesAt n y))) atTop (𝓝 (f y)) :=
    hy.congr fun n => (cell_value μ (jointLevels ι) hk n y (box_mem n y) (pos _) (box_atom n y)).symm
  change (∀ᶠ n in atTop, (1:ℝ)/2 < average μ K (rectangle (boxesAt n y))) ↔ y ∈ K
  by_cases h : y ∈ K
  · exact iff_of_true (t.eventually (lt_mem_nhds (by simp [f,h]; norm_num))) h
  refine iff_of_false (fun z => ?_) h
  obtain ⟨n,p,q⟩ := (z.and (t.eventually (gt_mem_nhds (a := (1:ℝ)/2) (by simp [f,h])))).exists
  exact (lt_asymm p q)


omit [Fintype ι] [BaireSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem heavy_mono {E W : Set (X × (ι → Input))}
    (h : Below (residual X) μ E W) (c : ι → Cell) :
    ∀ᶠ x in residual X, x ∈ heavy μ E c → x ∈ heavy μ W c := by
  filter_upwards [h] with x hx
  intro v
  simp only [heavy,mem_ofPred_eq,Synchronous.average] at v ⊢
  apply lt_of_lt_of_le v
  apply div_le_div_of_nonneg_right _ measureReal_nonneg
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hx] with y hy
  exact fun h => ⟨h.1,hy h.2⟩

omit [BaireSpace X] [BorelSpace X] [MeasurableSpace X] [IsProbabilityMeasure μ] in
theorem decode_mono {u v : (ι → Cell) → Set X}
    (h : ∀ c, ∀ᶠ x in residual X, x ∈ u c → x ∈ v c) :
    Below (residual X) μ (decodeBoxes u) (decodeBoxes v) := by
  filter_upwards [eventually_countable_forall.mpr h] with x hx
  exact Eventually.of_forall fun y a => Eventually.mono a fun n hn => hx _ hn

/-- The measurable presentation is already complete, also for a
non-ccc forest. No countability assumption on the joining family. -/
theorem section_sup (pos : ∀ c, 0 < μ.real (rectangle c)) {α : Type*}
    (E : α → Set (X × (ι → Input))) (me : ∀ i, MeasurableSet (E i)) :
    ∃ U, MeasurableSet U ∧ (∀ i, Below (residual X) μ (E i) U) ∧
      ∀ W, MeasurableSet W → (∀ i, Below (residual X) μ (E i) W) → Below (residual X) μ U W := by
  have hm {V : Set (X × (ι → Input))} (hv : MeasurableSet V) (c : ι → Cell) :
      MeasurableSet (heavy μ V c) :=
    measurableSet_lt measurable_const (mass_measurable hv
      (MeasurableSet.pi countable_univ fun i _ => cyl_measurable (c i)))
  choose u op up least using fun c => open_join (fun i => heavy μ (E i) c) (fun i => hm (me i) c)
  refine ⟨decodeBoxes u,measurable_decode op,fun i => ?_,?_⟩
  · filter_upwards [decode_mono μ (u := heavy μ (E i)) (v := u) (fun c => up c i)] with x hx
    filter_upwards [hx,decode_exact μ pos (me i) x] with y hy ey
    exact fun h => hy (ey.mpr h)
  intro W mw h
  have bound (c) := least c _ (hm mw c) (fun i => heavy_mono μ (h i) c)
  filter_upwards [decode_mono μ (u := u) (v := heavy μ W) bound] with x hx
  filter_upwards [hx,decode_exact μ pos mw x] with y hy ey
  exact fun h => ey.mp (hy h)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
