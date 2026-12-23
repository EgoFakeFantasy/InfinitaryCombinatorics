import Formalizations.UniversalNull.ForestOutside
import Mathlib.Order.Filter.Curry

/-! Relative extraction tests. A protected region records fixed forest
requirements while the tuple varies on a disjoint rectangle. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set Filter KeyFiltration DiagonalDensity

open MeasureTheory
variable {ι κ : Type*} {Z : Type*} [TopologicalSpace Z]

def zone (c : ι → Cell) (P : Set Input) (p : Box Z) (t : ι → Label Z) :
    Set (World Z × (ι → Input)) :=
  {w | w.1 ∈ guardOn P p ∧ w.2 ∈ rectangle c ∧ reads w.1 w.2 t}

def Basic (c : ι → Cell) (P : Set Input) (W : Set (World Z × (ι → Input))) : Prop :=
  ∃ p t, W = zone c P p t ∧ (guardOn P p).Nonempty ∧ ∀ i, (t i).val.Nonempty

theorem Basic.cut {c : ι → Cell} {P : Set Input}
    {V W : Set (World Z × (ι → Input))} (hv : Basic c P V) (hw : Basic c P W)
    (hit : (V ∩ W).Nonempty) : ∃ U, Basic c P U ∧ U ⊆ V ∩ W := by
  obtain ⟨p,t,rfl,_,_⟩ := hv
  obtain ⟨q,u,rfl,_,_⟩ := hw
  obtain ⟨⟨x,y⟩,⟨xp,hy,xt⟩,xq,_,xu⟩ := hit
  let v : ι → Label Z := fun i => ⟨(t i).val ∩ (u i).val,(t i).property.inter (u i).property⟩
  refine ⟨zone c P (p.meet q) v,⟨_,_,rfl,⟨x,fun z hz => ⟨xp z hz,xq z hz⟩⟩,?_⟩,?_⟩
  · intro i
    obtain ⟨d,hd,e⟩ := xt i
    obtain ⟨f,hf,h⟩ := xu i
    exact ⟨_,e _ hd,h _ hf⟩
  rintro ⟨a,b⟩ ⟨ha,hb,hv⟩
  refine ⟨⟨fun z hz => (ha z hz).1,hb,?_⟩,fun z hz => (ha z hz).2,hb,?_⟩
  · intro i
    obtain ⟨d,e,h⟩ := hv i
    exact ⟨d,e,fun z hz => (h z hz).1⟩
  intro i
  obtain ⟨d,e,h⟩ := hv i
  exact ⟨d,e,fun z hz => (h z hz).2⟩

theorem guard_join {P Q : Set Input} (dis : Disjoint P Q) {p q : Box Z}
    (h : (guardOn P p).Nonempty) (k : (guardOn Q q).Nonempty) :
    (guardOn P p ∩ guardOn Q q).Nonempty := by
  classical
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  refine ⟨⟨fun z => if z ∈ P then x.val z else y.val z⟩, ?_, ?_⟩
  · intro z hz
    simpa only [hz,ite_true] using hx z hz
  intro z hz
  have no := fun a => disjoint_left.mp dis a hz
  simpa only [show z ∉ P from no,ite_false] using hy z hz

variable [Fintype ι] [Fintype κ]

theorem Basic.measurable {c : ι → Cell} {r : κ → Cell}
    {W : Set (World Z × (ι → Input))} (h : Basic c (support r) W) : MeasurableSet W := by
  obtain ⟨p,t,rfl,_,_⟩ := h
  exact ((guard_open r p).measurableSet.preimage measurable_fst).inter
    (((MeasurableSet.univ_pi fun i => cyl_measurable (c i)).preimage measurable_snd).inter
      (measurable_reads t))

omit [Fintype ι] in
theorem Basic.invariant {c : ι → Cell} {P : Set Input} {W : Set (World Z × (ι → Input))}
    (h : Basic c P W) (g : Move) (fix : ∀ y ∈ P, g • y = y)
    (x : World Z) {y : ι → Input} (hy : y ∈ rectangle c)
    (hz : (fun i => g • y i) ∈ rectangle c) :
    (g • x,fun i => g • y i) ∈ W ↔ (x,y) ∈ W := by
  obtain ⟨p,t,rfl,_,_⟩ := h
  have e : g • x ∈ guardOn P p ↔ x ∈ guardOn P p := by
    have same (z) (a : z ∈ P) : (g • x).val z = x.val z :=
      congrArg x.val (inv_smul_eq_iff.mpr (fix _ a).symm)
    constructor
    · intro h z a; rw [← same z a]; exact h z a
    intro h z a; rw [same z a]; exact h z a
  exact and_congr e (and_congr (iff_of_true hz hy) (reads_invariant _ _ _ _))

abbrev orderFilter (Z : Type*) [TopologicalSpace Z] (μ : Measure (ι → Input)) :=
  (residual (World Z)).curry (ae μ)

variable [CompactSpace Z]

theorem Basic.positive {c : ι → Cell} {r : κ → Cell}
    {W : Set (World Z × (ι → Input))} (h : Basic c (support r) W)
    (hc : Apart c) (dis : Disjoint (support r) (support c))
    {μ : Measure (ι → Input)} (pos : μ (rectangle c) ≠ 0) :
    ∃ᶠ w in orderFilter Z μ, w ∈ W := by
  classical
  obtain ⟨p,t,rfl,⟨x,hx⟩,ht⟩ := h
  choose z hz using ht
  have seed (y : Input) : ∃ a : Z, (y ∈ support r → a ∈ p.row y) ∧
      ∀ i, y ∈ cyl (c i) → a ∈ (t i).val := by
    by_cases h : ∃ i, y ∈ cyl (c i)
    · obtain ⟨i,hi⟩ := h
      refine ⟨z i,fun b => (disjoint_left.mp dis b (mem_iUnion.mpr ⟨i,hi⟩)).elim,?_⟩
      intro j hj
      have e : i = j := Classical.byContradiction fun ne => disjoint_left.mp (hc ne) hi hj
      subst j
      exact hz i
    exact ⟨x.val y,hx y,fun i hi => (h ⟨i,hi⟩).elim⟩
  choose f hf ok using seed
  have op := (guard_open r p).inter (show IsOpen (labels t c) from
    isOpen_iInter_of_finite fun i => mark_open _ _)
  have ne : (guardOn (support r) p ∩ labels t c).Nonempty :=
    ⟨⟨f⟩,hf,mem_iInter.mpr fun i y e => ok y i e⟩
  intro bad
  obtain ⟨w,⟨hw,hr⟩,off⟩ := (dense_of_mem_residual (eventually_curry_iff.mp bad)).inter_open_nonempty _ op ne
  apply pos
  apply compl_mem_ae_iff.mp
  filter_upwards [off] with y hy
  exact fun e => hy ⟨hw,e,fun i => ⟨_,e i (mem_univ _),mem_iInter.mp hr i⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
