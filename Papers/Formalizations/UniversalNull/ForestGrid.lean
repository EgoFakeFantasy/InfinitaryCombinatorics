import Formalizations.UniversalNull.ForestTuples

/-! A dense family of product labels is met on every tuple of distinct
branches, on a residual set of forests depending on that family. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set Filter KeyFiltration DiagonalDensity

variable {ι : Type*} {Z : Type*} [TopologicalSpace Z]

def ProductDense (D : Set (ι → Label Z)) : Prop :=
  ∀ t : ι → Label Z, (∀ i, (t i).val.Nonempty) →
    ∃ u ∈ D, ∀ i, (u i).val.Nonempty ∧ (u i).val ⊆ (t i).val

def reads (x : World Z) (y : ι → Input) (t : ι → Label Z) : Prop :=
  ∀ i, ∃ c, y i ∈ cyl c ∧ x ∈ mark (t i) c

variable [Fintype ι]

private theorem grid {D : Set (ι → Label Z)} (hD : ProductDense D)
    (n : ι → ℕ) (t : ∀ i, Fin (n i) → Label Z) (ht : ∀ i j, (t i j).val.Nonempty) :
    ∃ u : ∀ i, Fin (n i) → Label Z,
      (∀ i j, (u i j).val.Nonempty ∧ (u i j).val ⊆ (t i j).val) ∧
      ∀ k : ∀ i, Fin (n i), ∃ v ∈ D, ∀ i, (u i (k i)).val ⊆ (v i).val := by
  classical
  suffices ∀ s : Finset (∀ i, Fin (n i)), ∃ u : ∀ i, Fin (n i) → Label Z,
      (∀ i j, (u i j).val.Nonempty ∧ (u i j).val ⊆ (t i j).val) ∧
      ∀ k ∈ s, ∃ v ∈ D, ∀ i, (u i (k i)).val ⊆ (v i).val by
    obtain ⟨u,hu,e⟩ := this Finset.univ
    exact ⟨u,hu,fun k => e k (Finset.mem_univ k)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨t,fun i j => ⟨ht i j,Subset.rfl⟩,by simp⟩
  | @insert k s _ ih =>
    obtain ⟨u,hu,e⟩ := ih
    obtain ⟨v,hv,sub⟩ := hD (fun i => u i (k i)) (fun i => (hu i _).1)
    let w := fun i (j : Fin (n i)) => if j = k i then v i else u i j
    have h (i j) : (w i j).val.Nonempty ∧ (w i j).val ⊆ (u i j).val := by
      by_cases he : j = k i
      · subst j; simpa [w] using sub i
      · simpa [w,he] using (hu i j).1
    refine ⟨w,fun i j => ⟨(h i j).1,(h i j).2.trans (hu i j).2⟩,?_⟩
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl|hl
    · exact ⟨v,hv,fun i => by simp [w]⟩
    obtain ⟨r,hr,inc⟩ := e l hl
    exact ⟨r,hr,fun i => (h i _).2.trans (inc i)⟩

theorem hit_rectangle {D : Set (ι → Label Z)} (hD : ProductDense D)
    {c : ι → Cell} (hc : Apart c) :
    ∀ᶠ x in residual (World Z), ∀ y ∈ rectangle c, ∃ t ∈ D, reads x y t := by
  classical
  let U := {x : World Z | ∀ y ∈ rectangle c, ∃ t ∈ D, reads x y t}
  apply mem_of_superset (residual_of_dense_open (isOpen_interior (s := U)) ?_) interior_subset
  rw [dense_iff_inter_open]
  intro W hw nw
  obtain ⟨x,hx⟩ := nw
  obtain ⟨p,hp,inc⟩ := hw x hx
  choose n d t cov dis rows using fun i => partition p (c i)
  have sub (i j) : cyl (d i j) ⊆ cyl (c i) := by rw [← cov i]; exact subset_iUnion (fun k => cyl (d i k)) j
  have ht (i j) : (t i j).val.Nonempty := by
    have h := put_mem (d i j) (fun _ => false)
    rw [← rows i j _ h]
    exact ⟨_,hp _⟩
  obtain ⟨u,hu,hit⟩ := grid hD n t ht
  let V := ⋂ i, ⋂ j, mark (u i j) (d i j)
  have op : IsOpen V := isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun j => mark_open _ _
  have good : V ⊆ U := by
    intro z hz y hy
    have each (i) : ∃ j, y i ∈ cyl (d i j) := by
      apply mem_iUnion.mp
      rw [cov]; exact hy i (mem_univ _)
    choose k hk using each
    obtain ⟨v,hv,le⟩ := hit k
    exact ⟨v,hv,fun i => ⟨_,hk i,fun w e =>
      le i (mem_iInter.mp (mem_iInter.mp hz i) (k i) w e)⟩⟩
  have exist (y : Input) : ∃ a ∈ p.row y, ∀ i j, y ∈ cyl (d i j) → a ∈ (u i j).val := by
    by_cases h : ∃ i j, y ∈ cyl (d i j)
    · obtain ⟨i,j,e⟩ := h
      obtain ⟨a,ha⟩ := (hu i j).1
      refine ⟨a,by rw [rows i j y e]; exact (hu i j).2 ha,?_⟩
      intro i' j' e'
      have hi : i' = i := by
        by_contra ne
        exact disjoint_left.mp (hc ne) (sub _ _ e') (sub _ _ e)
      subst i'
      have hj : j' = j := by
        by_contra ne
        exact disjoint_left.mp (dis i ne) e' e
      subst j'
      exact ha
    exact ⟨_,hp y,fun i j e => (h ⟨i,j,e⟩).elim⟩
  choose f hf ok using exist
  have hv : World.mk f ∈ V :=
    mem_iInter.mpr fun i => mem_iInter.mpr fun j y e => ok y i j e
  exact ⟨⟨f⟩,inc hf,interior_maximal good op hv⟩

theorem hit_distinct {D : Set (ι → Label Z)} (hD : ProductDense D) :
    ∀ᶠ x in residual (World Z), ∀ y : ι → Input, Function.Injective y →
      ∃ t ∈ D, reads x y t := by
  have each (c : ι → Cell) : ∀ᶠ x in residual (World Z), Apart c →
      ∀ y ∈ rectangle c, ∃ t ∈ D, reads x y t := by
    by_cases h : Apart c
    · exact (hit_rectangle hD h).mono fun _ e _ => e
    exact Eventually.of_forall fun _ e => (h e).elim
  filter_upwards [eventually_countable_forall.mpr each] with x hx
  intro y hy
  obtain ⟨d,hd,e⟩ := distinct_cells y hy
  exact hx d hd y (fun i _ => e i)


omit [Fintype ι] in
theorem reads_move (g : Move) (x : World Z) (y : ι → Input) (t : ι → Label Z)
    (h : reads x y t) : reads (g • x) (fun i => g • y i) t := by
  intro i
  obtain ⟨c,hy,hx⟩ := h i
  obtain ⟨b,d,_,sub,hd,move⟩ := pieces (Z := Z) g c _ hy
  exact ⟨d,hd,move (t i) x (mark_refine (t i) c b sub hx)⟩

omit [Fintype ι] in
theorem reads_invariant (g : Move) (x : World Z) (y : ι → Input) (t : ι → Label Z) :
    reads (g • x) (fun i => g • y i) t ↔ reads x y t := by
  refine ⟨fun h => ?_,reads_move g x y t⟩
  simpa using reads_move g⁻¹ _ _ _ h

theorem measurable_reads (t : ι → Label Z) :
    MeasurableSet {p : World Z × (ι → Input) | reads p.1 p.2 t} := by
  have e : {p : World Z × (ι → Input) | reads p.1 p.2 t} =
      ⋂ i, ⋃ c : Cell, mark (t i) c ×ˢ ((fun y : ι → Input => y i) ⁻¹' cyl c) := by
    ext p
    simp [reads,and_comm]
  rw [e]
  exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun c =>
    (mark_open _ _).measurableSet.prod ((measurable_pi_apply i) (cyl_measurable c))

theorem prescribed (k : ι → ℕ) :
    ∃ d : ι → Cell, Apart d ∧ ∀ i, (d i).2.1 = k i := by
  classical
  let e := Fintype.equivFin ι
  let d : ι → Cell := fun i => ⟨Fintype.card ι,k i,fun j => decide (j = e i)⟩
  refine ⟨d,?_,fun i => rfl⟩
  intro i j ne
  apply disjoint_left.mpr
  intro y hi hj
  have h := (show KeyFiltration.code (Fintype.card ι) y = (d i).2 from hi).symm.trans hj
  have m := congrFun (congrArg Prod.snd h) (e i)
  simp [d,e.injective.ne ne] at m

open MeasureTheory

theorem prescribed_positive [CompactSpace Z] [Nonempty Z]
    (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})
    (k : ι → ℕ) (t : ι → Label Z) (ht : ∀ i, (t i).val.Nonempty) :
    ∃ᶠ x in residual (World Z), inputs b a ι
      {y | (∀ i, (y i).1 = k i) ∧ reads x y t} ≠ 0 := by
  classical
  obtain ⟨d,hd,hk⟩ := prescribed k
  choose z hz using ht
  have possible (y : Input) : ∃ a : Z, ∀ i, y ∈ cyl (d i) → a ∈ (t i).val := by
    by_cases h : ∃ i, y ∈ cyl (d i)
    · obtain ⟨i,hi⟩ := h
      refine ⟨z i, fun j hj => ?_⟩
      have e : i = j := Classical.byContradiction fun ne => disjoint_left.mp (hd ne) hi hj
      subst j
      exact hz i
    exact ⟨Classical.arbitrary Z,fun i hi => (h ⟨i,hi⟩).elim⟩
  choose f hf using possible
  have op : IsOpen (labels t d) := isOpen_iInter_of_finite fun i => mark_open _ _
  have ne : (labels t d).Nonempty := ⟨⟨f⟩,mem_iInter.mpr fun i y => hf y i⟩
  intro bad
  obtain ⟨x,hx,hz'⟩ := (dense_of_mem_residual bad).inter_open_nonempty _ op ne
  apply (rectangle_pos b a hb ha d).ne'
  apply (measureReal_eq_zero_iff).mpr
  apply measure_mono_null _ (not_not.mp hz')
  intro y hy
  exact ⟨fun i => (key_of_mem (hy i (mem_univ _))).trans (hk i),
    fun i => ⟨d i,hy i (mem_univ _),mem_iInter.mp hx i⟩⟩
end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
