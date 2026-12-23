import Formalizations.UniversalNull.ForestZones

/-! Strengthen the shared coordinates successively. Only the requirements
on the disjoint new subcylinders are selected independently. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set Filter KeyFiltration DiagonalDensity

open MeasureTheory
variable {ι κ : Type*} {Z : Type*} [TopologicalSpace Z]

def addCell (r : κ → Cell) (d : Cell) : Option κ → Cell := fun i => Option.elim i d r

theorem support_add (r : κ → Cell) (d : Cell) :
    support (addCell r d) = support r ∪ cyl d := by
  ext y
  simp [support,addCell,Option.exists,or_comm]

theorem guard_cell (d : Cell) (p : Box Z) : IsOpen (guardOn (cyl d) p) := by
  have e : support (fun _ : Unit => d) = cyl d := by ext y; simp [support]
  rw [← e]
  exact guard_open _ _

theorem guard_of_sub {p q : Box Z} {P : Set Input}
    (hp : p.region.Nonempty) (h : p.region ⊆ guardOn P q) :
    guardOn P p ⊆ guardOn P q := by
  classical
  obtain ⟨x,hx⟩ := hp
  intro y hy
  let z := World.mk fun w => if w ∈ P then y.val w else x.val w
  have hz : z ∈ p.region := by
    intro w
    by_cases k : w ∈ P
    · simpa [z,k] using hy w k
    simpa [z,k] using hx w
  intro w k
  simpa [z,k] using h hz w k

def attach (W : Set (World Z × (ι → Input))) (d : Cell) (p : Box Z) :=
  {w ∈ W | w.1 ∈ guardOn (cyl d) p}

variable [Fintype κ]

theorem attach_basic {c : ι → Cell} {r : κ → Cell} {d : Cell}
    (dis : Disjoint (support r) (cyl d))
    {W : Set (World Z × (ι → Input))} (hw : Basic c (support r) W)
    {p : Box Z} (hp : (guardOn (cyl d) p).Nonempty) :
    ∃ V, Basic c (support (addCell r d)) V ∧ V ⊆ attach W d p := by
  obtain ⟨q,t,rfl,hq,ht⟩ := hw
  obtain ⟨x,hx⟩ := guard_join dis hq hp
  obtain ⟨v,hv,sub⟩ := ((guard_open r q).inter (guard_cell d p)) x hx
  have e := guard_of_sub (p := v) ⟨_,hv⟩ (sub.trans inter_subset_left)
  have f := guard_of_sub (p := v) ⟨_,hv⟩ (sub.trans inter_subset_right)
  rw [support_add]
  refine ⟨zone c (support r ∪ cyl d) v t,⟨_,_,rfl,⟨x,fun y _ => hv y⟩,ht⟩,?_⟩
  rintro w ⟨h,a,b⟩
  exact ⟨⟨e (fun y hy => h y (Or.inl hy)),a,b⟩,f (fun y hy => h y (Or.inr hy))⟩

variable [Fintype ι] [CompactSpace Z]

theorem attach_positive {c : ι → Cell} {r : κ → Cell} {d : Cell}
    (hc : Apart c) (dis : Disjoint (support r) (cyl d))
    (space : Disjoint (support r ∪ cyl d) (support c))
    {μ : Measure (ι → Input)} (pos : μ (rectangle c) ≠ 0)
    {W : Set (World Z × (ι → Input))} (hw : Basic c (support r) W)
    {p : Box Z} (hp : (guardOn (cyl d) p).Nonempty) :
    ∃ᶠ w in orderFilter Z μ, w ∈ attach W d p := by
  obtain ⟨V,hv,sub⟩ := attach_basic dis hw hp
  exact (hv.positive hc (by rwa [support_add]) pos).mono fun _ h => sub h

omit [CompactSpace Z] in
private theorem combine {n : ℕ} {d : Fin n → Cell} (hd : Apart d)
    (p : Fin n → Box Z) (hp : ∀ i, (guardOn (cyl (d i)) (p i)).Nonempty)
    [Nonempty Z] : (⋂ i, guardOn (cyl (d i)) (p i)).Nonempty := by
  classical
  have h (y : Input) : ∃ z, ∀ i, y ∈ cyl (d i) → z ∈ (p i).row y := by
    by_cases e : ∃ i, y ∈ cyl (d i)
    · obtain ⟨i,hi⟩ := e
      obtain ⟨x,hx⟩ := hp i
      refine ⟨x.val y,fun j hj => ?_⟩
      have a : j = i := Classical.byContradiction fun ne => disjoint_left.mp (hd ne) hj hi
      subst j
      exact hx y hi
    exact ⟨Classical.arbitrary Z,fun i hi => (e ⟨i,hi⟩).elim⟩
  choose f hf using h
  exact ⟨⟨f⟩,mem_iInter.mpr fun i y hy => hf y i hy⟩

variable [Nonempty Z] {n : ℕ}

theorem simultaneous_refinement {c : ι → Cell} {r : κ → Cell} {D : Cell}
    {d : Fin n → Cell} (hd : Apart d) (cov : (⋃ i, cyl (d i)) = cyl D)
    (hc : Apart c) (dis : Disjoint (support r) (cyl D))
    (space : Disjoint (support r ∪ cyl D) (support c))
    {μ : Measure (ι → Input)} (pos : μ (rectangle c) ≠ 0)
    {W : Set (World Z × (ι → Input))} (hw : Basic c (support r) W)
    (bad : Fin n → Set (World Z × (ι → Input)))
    (step : ∀ i V, Basic c (support r) V → V ⊆ W →
      ∃ U, Basic c (support r) U ∧ U ⊆ V ∧ ∃ p : Box Z,
        (guardOn (cyl (d i)) p).Nonempty ∧
        ∀ᶠ w in orderFilter Z μ, w ∈ attach U (d i) p → w ∈ bad i) :
    ∃ᶠ w in orderFilter Z μ, w ∈ W ∧ ∀ i, w ∈ bad i := by
  classical
  have finite (s : Finset (Fin n)) : ∃ V, Basic c (support r) V ∧ V ⊆ W ∧
      ∀ i ∈ s, ∃ p : Box Z, (guardOn (cyl (d i)) p).Nonempty ∧
        ∀ᶠ w in orderFilter Z μ, w ∈ attach V (d i) p → w ∈ bad i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨W,hw,Subset.rfl,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨V,hv,sub,h⟩ := ih
      obtain ⟨U,hu,inc,e⟩ := step i V hv sub
      refine ⟨U,hu,inc.trans sub,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact e
      obtain ⟨p,hp,f⟩ := h j hj
      exact ⟨p,hp,f.mono fun _ a b => a ⟨inc b.1,b.2⟩⟩
  obtain ⟨V,hv,sub,h⟩ := finite Finset.univ
  choose p hp low using fun i => h i (Finset.mem_univ _)
  obtain ⟨x,hx⟩ := combine hd p hp
  have op := isOpen_iInter_of_finite fun i => guard_cell (d i) (p i)
  obtain ⟨q,hq,inc⟩ := op x hx
  have hit := attach_positive hc dis space pos hv (p := q) ⟨x,fun y _ => hq y⟩
  apply (hit.and_eventually (eventually_countable_forall.mpr low)).mono
  rintro w ⟨⟨a,b⟩,e⟩
  refine ⟨sub a,fun i => e i ⟨a,?_⟩⟩
  apply guard_of_sub (p := q) ⟨x,hq⟩ (fun _ k => mem_iInter.mp (inc k) i)
  intro y hy
  exact b y (by rw [← cov]; exact mem_iUnion.mpr ⟨i,hy⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
