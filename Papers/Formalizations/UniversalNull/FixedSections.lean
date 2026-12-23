import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Fixed random coordinates, English manuscript, equation (fixedrandom).
Countably many distance tests recover a section for every base point.
The exceptional null set in the random coordinate may depend on that point. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.FixedSections

open MeasureTheory MeasurableSpace Set Filter
open scoped ENNReal symmDiff

variable {X Ω G : Type*} [m : MeasurableSpace X] [s : MeasurableSpace Ω]
  (ν : Measure Ω) [IsFiniteMeasure ν] [CountablyGenerated Ω]

/-- One list of measurable sets approximates all measurable random events. -/
theorem tests : ∃ D : ℕ → Set Ω, (∀ i, MeasurableSet (D i)) ∧
    ∀ A, MeasurableSet A → ∀ ε : ℝ≥0∞, 0 < ε → ∃ i, ν (D i ∆ A) < ε := by
  let C := generateSetAlgebra (countableGeneratingSet Ω)
  have alg : IsSetAlgebra C := isSetAlgebra_generateSetAlgebra
  have gen : s = generateFrom C :=
    (generateFrom_countableGeneratingSet (α := Ω)).symm.trans generateFrom_generateSetAlgebra_eq.symm
  have cnt : C.Countable := countable_generateSetAlgebra (countable_countableGeneratingSet (α := Ω))
  obtain ⟨D, hd⟩ := cnt.exists_eq_range ⟨_, alg.univ_mem⟩
  have cover : ∃ B : Set (Set Ω), B.Countable ∧ B ⊆ C ∧ ν (⋃₀ B)ᶜ = 0 :=
    ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr alg.univ_mem, by simp⟩
  refine ⟨D, fun i => ?_, fun A hA ε he => ?_⟩
  · exact (show generateFrom C ≤ s from gen.ge) _
      (measurableSet_generateFrom (show D i ∈ C by rw [hd]; exact mem_range_self _))
  obtain ⟨t, ht, small⟩ :=
    exists_measure_symmDiff_lt_of_generateFrom_isSetRing alg.isSetRing cover gen hA he
  rw [hd] at ht
  obtain ⟨i, rfl⟩ := ht
  exact ⟨i, small⟩

/-- Reconstruct a jointly measurable event from measurable distance tests.
No probability measure or measurable selection theorem on the base is needed. -/
theorem reconstruct (K : X → Set Ω) (hk : ∀ x, MeasurableSet (K x))
    (cuts : ∀ D, MeasurableSet D → ∀ ε : ℝ≥0∞, MeasurableSet {x | ν (D ∆ K x) < ε}) :
    ∃ B : Set (X × Ω), MeasurableSet B ∧ ∀ x, Prod.mk x ⁻¹' B =ᵐ[ν] K x := by
  obtain ⟨D, hd, dense⟩ := tests ν
  obtain ⟨δ, pos, bound⟩ := ENNReal.exists_pos_sum_of_countable' ENNReal.top_ne_zero ℕ
  let U (n i : ℕ) := {x | ν (D i ∆ K x) < δ n}
  let V (n : ℕ) := ⋃ i, disjointed (U n) i ×ˢ D i
  have mv (n : ℕ) : MeasurableSet (V n) := by
    exact MeasurableSet.iUnion fun i =>
      (MeasurableSet.disjointed (f := U n) (fun j => cuts _ (hd j) _) i).prod (hd i)
  have approx (x : X) (n : ℕ) : ν ((Prod.mk x ⁻¹' V n) ∆ K x) < δ n := by
    have cover : x ∈ ⋃ i, disjointed (U n) i := by
      rw [iUnion_disjointed]
      exact mem_iUnion.mpr (dense _ (hk x) _ (pos n))
    obtain ⟨i, hi⟩ := mem_iUnion.mp cover
    have eq : Prod.mk x ⁻¹' V n = D i := by
      ext y
      change (x,y) ∈ ⋃ j, disjointed (U n) j ×ˢ D j ↔ y ∈ D i
      constructor
      · intro h
        obtain ⟨j, hj⟩ := mem_iUnion.mp h
        have ij : i = j := by
          by_contra ne
          exact Set.disjoint_left.mp (disjoint_disjointed (U n) ne) hi hj.1
        exact ij.symm ▸ (show y ∈ D j from hj.2)
      exact fun h => mem_iUnion.mpr ⟨i, hi, h⟩
    rw [eq]
    exact disjointed_le (U n) i hi
  refine ⟨⋃ k, ⋂ n ≥ k, V n, MeasurableSet.iUnion fun k =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => mv n, fun x => ?_⟩
  have fin : (∑' n, ν ((Prod.mk x ⁻¹' V n) ∆ K x)) ≠ ∞ :=
    ((tsum_le_tsum fun n => (approx x n).le).trans_lt bound).ne
  filter_upwards [ae_eventually_notMem fin] with y hy
  obtain ⟨k, h⟩ := eventually_atTop.1 hy
  have same (n : ℕ) (hn : k ≤ n) : (x,y) ∈ V n ↔ y ∈ K x := by
    have hh := h n hn
    rw [mem_symmDiff, mem_preimage] at hh
    tauto
  change (x,y) ∈ (⋃ k, ⋂ n ≥ k, V n) ↔ y ∈ K x
  simp only [mem_iUnion, mem_iInter]
  constructor
  · rintro ⟨l, hl⟩
    exact (same _ (le_max_left k l)).mp (hl _ (le_max_right k l))
  exact fun a => ⟨k, fun n hn => (same n hn).mpr a⟩

variable (L : Filter X) [CountableInterFilter L] (T : G → X → X)

/-- The invariant σ-algebra modulo null sets. Different transformations
can have different exceptional sets. -/
@[instance_reducible] def fixed : MeasurableSpace X where
  MeasurableSet' A := MeasurableSet A ∧ ∀ g, ∀ᶠ x in L, T g x ∈ A ↔ x ∈ A
  measurableSet_empty := ⟨MeasurableSet.empty, fun _ => Eventually.of_forall fun _ => Iff.rfl⟩
  measurableSet_compl := fun _ h => ⟨h.1.compl, fun g => (h.2 g).mono fun _ hx => not_congr hx⟩
  measurableSet_iUnion := by
    intro f h
    refine ⟨MeasurableSet.iUnion fun i => (h i).1, fun g => ?_⟩
    filter_upwards [eventually_countable_forall.mpr fun i => (h i).2 g] with x hx
    simp only [mem_iUnion]
    exact exists_congr hx

theorem fixed_le : fixed L T ≤ m := fun _ h => h.1

/-- Distance to every fixed test is invariant. The reconstruction
keeps even the individual sections over exceptional base points. -/
theorem descend {E : Set (X × Ω)} (hE : MeasurableSet E)
    (inv : ∀ g, ∀ᶠ x in L, Prod.mk (T g x) ⁻¹' E =ᵐ[ν] Prod.mk x ⁻¹' E) :
    ∃ B, MeasurableSet[(fixed L T).prod s] B ∧
      ∀ x, Prod.mk x ⁻¹' B =ᵐ[ν] Prod.mk x ⁻¹' E := by
  refine reconstruct (m := fixed L T) ν (fun x => Prod.mk x ⁻¹' E)
    (fun _ => hE.preimage measurable_prodMk_left) ?_
  intro D hD ε
  have mass : Measurable fun x => ν (D ∆ (Prod.mk x ⁻¹' E)) := by
    exact measurable_measure_prodMk_left (ν := ν)
      ((hD.preimage measurable_snd).symmDiff hE)
  refine ⟨measurableSet_lt mass measurable_const, fun g => ?_⟩
  filter_upwards [inv g] with x hx
  have eq : ν (D ∆ (Prod.mk (T g x) ⁻¹' E)) = ν (D ∆ (Prod.mk x ⁻¹' E)) := by
    apply measure_congr
    apply Filter.eventuallyEqSet_iff.mpr
    filter_upwards [Filter.eventuallyEqSet_iff.mp hx] with y hy
    change (T g x,y) ∈ E ↔ (x,y) ∈ E at hy
    simp only [mem_symmDiff, mem_preimage, hy]
  exact iff_of_eq (congrArg (fun v => v < ε) eq)


omit m [CountablyGenerated Ω] in
/-- A product over invariant base sets has equal whole fibres on a large
set of base points, even before quotienting the random coordinate. -/
private theorem sections {b : MeasurableSpace X} (g : G)
    (h : ∀ A, MeasurableSet[b] A → ∀ᶠ x in L, T g x ∈ A ↔ x ∈ A)
    {B : Set (X × Ω)} (hb : MeasurableSet[b.prod s] B) :
    ∀ᶠ x in L, ∀ y, (T g x,y) ∈ B ↔ (x,y) ∈ B := by
  let _ : MeasurableSpace X := b
  induction B, hb using induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => exact Eventually.of_forall fun _ _ => Iff.rfl
  | basic A ha =>
    obtain ⟨a, ha, c, _, rfl⟩ := ha
    exact (h a ha).mono fun _ hx _ => and_congr hx Iff.rfl
  | compl _ _ ih => exact ih.mono fun _ hx y => not_congr (hx y)
  | iUnion f _ _ ih =>
    filter_upwards [eventually_countable_forall.mpr ih] with x hx
    intro y
    simp only [mem_iUnion]
    exact exists_congr fun i => hx i y

/-- Fixed events in an iterated quotient. The base can use any σ-ideal
via its dual filter. Equivalence tests the base first, then the random
coordinate. No product measure or Fubini interchange on the base is used. -/
theorem fixed_fibres (ns : ∀ g, Tendsto (T g) L L)
    {E : Set (X × Ω)} (hE : MeasurableSet E) :
    (∀ g, ∀ᶠ x in L, Prod.mk (T g x) ⁻¹' E =ᵐ[ν] Prod.mk x ⁻¹' E) ↔
    ∃ B, MeasurableSet[(fixed L T).prod s] B ∧
      ∀ᶠ x in L, Prod.mk x ⁻¹' B =ᵐ[ν] Prod.mk x ⁻¹' E := by
  constructor
  · intro h
    obtain ⟨B, hb, same⟩ := descend ν L T hE h
    exact ⟨B, hb, Eventually.of_forall same⟩
  rintro ⟨B, hb, same⟩ g
  have exactFibres := sections L T (b := fixed L T) g (fun _ h => h.2 g) hb
  filter_upwards [exactFibres, same, (ns g).eventually same] with x he hx ht
  have eq : Prod.mk (T g x) ⁻¹' B =ᵐ[ν] Prod.mk x ⁻¹' B :=
    Filter.eventuallyEqSet_iff.mpr (Eventually.of_forall he)
  exact ht.symm.trans (eq.trans hx)

variable (μ : Measure X)
omit [CountablyGenerated Ω] in
private theorem agree {A B : Set (X × Ω)} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    MeasurableSet {z | z ∈ A ↔ z ∈ B} := by
  convert (ha.symmDiff hb).compl using 1
  ext x
  simp only [mem_ofPred_eq, mem_compl_iff, mem_symmDiff]
  tauto

/-- In a product measure algebra the fixed classes for the base action
are exactly the classes with representatives over the fixed σ-algebra.
The family of nonsingular maps need not be countable or measure preserving. -/
theorem fixed_random [SFinite μ] (ns : ∀ g, QuasiMeasurePreserving (T g) μ μ)
    (mt : ∀ g, Measurable (T g)) {E : Set (X × Ω)} (hE : MeasurableSet E) :
    (∀ g, Prod.map (T g) id ⁻¹' E =ᵐ[μ.prod ν] E) ↔
    ∃ B, MeasurableSet[(fixed (ae μ) T).prod s] B ∧ B =ᵐ[μ.prod ν] E := by
  have up : (fixed (ae μ) T).prod s ≤ m.prod s := prod_mono (fixed_le (ae μ) T) le_rfl
  rw [← show (∀ g, ∀ᵐ x ∂μ, Prod.mk (T g x) ⁻¹' E =ᵐ[ν] Prod.mk x ⁻¹' E) ↔
      (∀ g, Prod.map (T g) id ⁻¹' E =ᵐ[μ.prod ν] E) from by
        apply forall_congr'
        intro g
        have tr : Measurable (Prod.map (T g) (id : Ω → Ω)) := (mt g).prodMap measurable_id
        rw [Filter.eventuallyEqSet_iff, Measure.ae_prod_iff_ae_ae (agree (hE.preimage tr) hE)]
        exact eventually_congr (Eventually.of_forall fun _ => Filter.eventuallyEqSet_iff)]
  rw [fixed_fibres ν (ae μ) T (fun g => (ns g).tendsto_ae) hE]
  apply exists_congr
  intro B
  apply and_congr_right
  intro hb
  rw [Filter.eventuallyEqSet_iff, Measure.ae_prod_iff_ae_ae (agree (up _ hb) hE)]
  exact eventually_congr (Eventually.of_forall fun _ => Filter.eventuallyEqSet_iff)

end InfinitaryCombinatorics.Formalizations.UniversalNull.FixedSections
