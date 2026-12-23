import Formalizations.UniversalNull.ForestChoice

/-! Extraction relative to a pointwise stabilizer, with an arbitrary
finite family of protected cylinders. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set Filter KeyFiltration DiagonalDensity

open MeasureTheory
variable {ι κ : Type*} {Z : Type*} [TopologicalSpace Z]

def Stable (μ : Measure (ι → Input)) (c : ι → Cell) (P : Set Input)
    (E : Set (World Z × (ι → Input))) : Prop :=
  ∀ g : Move, (∀ y ∈ P, g • y = y) → ∀ᶠ w in orderFilter Z μ,
    w.2 ∈ rectangle c → (fun i => g • w.2 i) ∈ rectangle c →
      ((g • w.1,fun i => g • w.2 i) ∈ E ↔ w ∈ E)

def Extract (Z : Type*) [TopologicalSpace Z] (μ : Measure (ι → Input))
    (c : ι → Cell) (P : Set Input) : Prop :=
  ∀ E : Set (World Z × (ι → Input)), MeasurableSet E → Stable μ c P E →
    (∃ᶠ w in orderFilter Z μ, w.2 ∈ rectangle c ∧ w ∈ E) →
    ∃ W, Basic c P W ∧ ∀ᶠ w in orderFilter Z μ, w ∈ W → w ∈ E

variable {μ : Measure (ι → Input)} {c : ι → Cell} {r : κ → Cell} {d : Cell}

theorem split_basic {V : Set (World Z × (ι → Input))}
    (h : Basic c (support (addCell r d)) V) :
    ∃ U, Basic c (support r) U ∧ ∃ p : Box Z,
      (guardOn (cyl d) p).Nonempty ∧ V = attach U d p := by
  rw [support_add] at h
  obtain ⟨p,t,rfl,⟨x,hx⟩,ht⟩ := h
  refine ⟨zone c (support r) p t,⟨_,_,rfl,⟨x,fun y a => hx y (Or.inl a)⟩,ht⟩,
    p,⟨x,fun y a => hx y (Or.inr a)⟩,?_⟩
  ext w
  exact ⟨fun h => ⟨⟨fun y a => h.1 y (Or.inl a),h.2⟩,fun y a => h.1 y (Or.inr a)⟩,
    fun h => ⟨fun y a => a.elim (h.1.1 y) (h.2 y),h.1.2⟩⟩

variable [Fintype ι] [Fintype κ] [CompactSpace Z]

theorem Extract.refine (ex : Extract Z μ c (support (addCell r d)))
    (hc : Apart c) (space : Disjoint (support r ∪ cyl d) (support c))
    (pos : μ (rectangle c) ≠ 0)
    {V E : Set (World Z × (ι → Input))} (hv : Basic c (support r) V)
    (me : MeasurableSet E) (stable : Stable μ c (support (addCell r d)) E)
    (hit : ∃ᶠ w in orderFilter Z μ, w ∈ V ∧ w ∈ E) :
    ∃ U, Basic c (support r) U ∧ U ⊆ V ∧ ∃ p : Box Z,
      (guardOn (cyl d) p).Nonempty ∧
      ∀ᶠ w in orderFilter Z μ, w ∈ attach U d p → w ∈ E := by
  have hi : Stable μ c (support (addCell r d)) (V ∩ E) := by
    intro g fix
    have f : ∀ y ∈ support r, g • y = y := fun y h => fix y (by rw [support_add]; exact Or.inl h)
    filter_upwards [stable g fix] with w h
    exact fun a b => and_congr (hv.invariant g f w.1 a b) (h a b)
  have fr : ∃ᶠ w in orderFilter Z μ, w.2 ∈ rectangle c ∧ w ∈ V ∩ E := by
    obtain ⟨p,t,rfl,_,_⟩ := hv
    exact hit.mono fun _ h => ⟨h.1.2.1,h⟩
  obtain ⟨W,hw,le⟩ := ex _ (hv.measurable.inter me) hi fr
  obtain ⟨w,a,b⟩ := ((hw.positive hc (by rwa [support_add]) pos).and_eventually le).exists
  obtain ⟨S,hs,p,hp,rfl⟩ := split_basic hw
  obtain ⟨U,hu,sub⟩ := hs.cut hv ⟨w,a.1,(b a).1⟩
  exact ⟨U,hu,sub.trans inter_subset_right,p,hp,
    le.mono fun _ e h => (e ⟨(sub h.1).1,h.2⟩).2⟩

omit [Fintype ι] in
theorem extract_empty [IsEmpty ι] [IsProbabilityMeasure μ] :
    Extract Z μ c (support r) := by
  intro E me stable pos
  let z : ι → Input := isEmptyElim
  let V := {x : World Z | (x,z) ∈ E}
  have hv : MeasurableSet V := measurable_prodMk_right me
  have hi (g : Move) (fix : ∀ y ∈ support r, g • y = y) :
      ∀ᶠ x in residual (World Z), g⁻¹ • x ∈ V → x ∈ V := by
    have f (y) (h : y ∈ support r) : g⁻¹ • y = y := inv_smul_eq_iff.mpr (fix _ h).symm
    filter_upwards [eventually_curry_iff.mp (stable g⁻¹ f)] with x hx
    obtain ⟨y,hy⟩ := hx.exists
    have e := hy (fun i => isEmptyElim i) (fun i => isEmptyElim i)
    change (g⁻¹ • x,fun i => g⁻¹ • y i) ∈ E ↔ (x,y) ∈ E at e
    rw [show (fun i => g⁻¹ • y i) = z from Subsingleton.elim _ _,show y = z from Subsingleton.elim _ _] at e
    exact e.mp
  obtain ⟨U,hu,eu⟩ := hv.residualEq_isOpen
  have same := Filter.eventuallyEqSet_iff.mp eu
  have frequent : ∃ᶠ x in residual (World Z), x ∈ V := by
    intro no
    apply pos
    apply eventually_curry_iff.mpr
    filter_upwards [no] with x hx
    exact Eventually.of_forall fun y h => hx (by change (x,z) ∈ E; rw [Subsingleton.elim z y]; exact h.2)
  obtain ⟨x,hx,he⟩ := (frequent.and_eventually same).exists
  obtain ⟨p,hp,sub⟩ := hu x (he.mp hx)
  have h := erase_outside r hv hi p ⟨x,hp⟩ (same.mono fun _ e h => e.mpr (sub h))
  refine ⟨zone c (support r) p isEmptyElim,
    ⟨_,_,rfl,⟨x,fun y _ => hp y⟩,fun i => isEmptyElim i⟩,eventually_curry_iff.mpr ?_⟩
  filter_upwards [h] with w hw
  exact Eventually.of_forall fun y hy => by rw [Subsingleton.elim y z]; exact hw hy.1

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
