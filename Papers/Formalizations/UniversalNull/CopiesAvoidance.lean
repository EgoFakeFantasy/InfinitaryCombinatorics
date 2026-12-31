import Formalizations.UniversalNull.BlockAvoidance
import Mathlib.MeasureTheory.Constructions.Pi
import Formalizations.UniversalNull.DirectedSqueeze

/-! Finite powers of one conditional avoidance assertion. Only tests
on one coordinate and fixed measurable sets in the other coordinates
are needed. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set
open scoped ENNReal Topology
universe u
open MeasurableSpace
open scoped symmDiff

variable {X Ω : Type*} [MeasurableSpace Ω]
    {L : Filter X} [CountableInterFilter L]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}

abbrev copies (μ : Measure Ω) (n : ℕ) := Measure.pi (fun _ : Fin n => μ)

def assemble (i : Fin (n+1)) (y : Ω) (z : Fin n → Ω) : Fin (n+1) → Ω :=
  i.insertNth y z

theorem assemble_meas (i : Fin (n+1)) :
    Measurable (fun p : Ω × (Fin n → Ω) => assemble i p.1 p.2) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => Ω) i).symm.measurable

theorem split_null (i : Fin (n+1)) {S : Set (Fin (n+1) → Ω)} (m : MeasurableSet S) :
    (∀ᵐ y ∂copies μ (n+1), y ∉ S) ↔
    ∀ᵐ y ∂μ, ∀ᵐ z ∂copies μ n, assemble i y z ∉ S := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => Ω) i
  have hp : MeasurePreserving e.symm (μ.prod (copies μ n)) (copies μ (n+1)) :=
    MeasurePreserving.symm e (measurePreserving_piFinSuccAbove (fun _ => μ) i)
  rw [← hp.map_eq,ae_map_iff e.symm.measurable.aemeasurable m.compl]
  exact Measure.ae_prod_iff_ae_ae (e.symm.measurable m.compl)

def testSlot (i : Fin (n+1)) (W : Set (Fin (n+1) → Ω)) (D : Set (Fin n → Ω))
    (k : ℕ) : Set Ω :=
  {y | tol k < (copies μ n).real ((assemble i y ⁻¹' W) ∩ D)}

theorem testSlot_meas (i : Fin (n+1)) {W : Set (X × (Fin (n+1) → Ω))}
    [MeasurableSpace X] (m : MeasurableSet W) {D : Set (Fin n → Ω)} (d : MeasurableSet D)
    (k : ℕ) : MeasurableSet {p : X × Ω | p.2 ∈ testSlot μ i (fibre W p.1) D k} := by
  have e : Measurable (fun p : (X × Ω) × (Fin n → Ω) =>
      (p.1.1,assemble i p.1.2 p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((assemble_meas i).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact measurableSet_lt (measurable_const (a := tol k))
    (measurable_measure_prodMk_left (ν := copies μ n) ((e m).inter (measurable_snd d))).ennreal_toReal

def allIn {ι : Type*} (T : Finset ι) (C : Set Ω) := {w : ι → Ω | ∀ i ∈ T, w i ∈ C}

theorem allIn_meas {ι : Type*} (T : Finset ι) {C : Set Ω} (m : MeasurableSet C) :
    MeasurableSet (allIn T C) := by
  have e : allIn T C = ⋂ i ∈ T, (fun w : ι → Ω => w i) ⁻¹' C := by
    ext w
    simp [allIn]
  rw [e]
  exact MeasurableSet.biInter (Finset.countable_toSet T) fun i _ => measurable_pi_apply i m

theorem copies_avoid [CountablyGenerated (Fin n → Ω)] (C : X → Set Ω) (W : X → Set (Fin (n+1) → Ω))
    (m : ∀ x, MeasurableSet (W x)) (c : ∀ x, MeasurableSet (C x))
    (hits : ∀ i D, MeasurableSet D → ∀ k,
      Hits L μ C (fun x => testSlot μ i (W x) D k)) :
    ∀ᶠ x in L, (∀ᵐ y ∂copies μ (n+1), y ∈ W x → ¬ ∀ i, y i ∈ C x) →
      ∀ᵐ y ∂copies μ (n+1), y ∉ W x := by
  classical
  filter_upwards [eventually_countable_forall.mpr fun i =>
    block_avoid μ (copies μ n) C (fun x y => assemble i y ⁻¹' W x) (hits i)] with x hx
  have drop (T : Finset (Fin (n+1))) :
      (∀ᵐ y ∂copies μ (n+1), y ∉ W x ∩ allIn T (C x)) →
        ∀ᵐ y ∂copies μ (n+1), y ∉ W x := by
    induction T using Finset.induction_on with
    | empty => simp [allIn]
    | @insert i T hi ih =>
      intro no
      let B := Finset.univ.filter (fun j : Fin n => i.succAbove j ∈ T)
      let D := allIn B (C x)
      have ok (y : Ω) (z : Fin n → Ω) : assemble i y z ∈ allIn T (C x) ↔ z ∈ D := by
        constructor
        · intro yes j hj
          have a := yes (i.succAbove j) (Finset.mem_filter.mp hj).2
          simpa only [assemble,Fin.insertNth_apply_succAbove] using a
        intro yes j hj
        obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq (show j ≠ i from fun e => hi (e ▸ hj))
        simpa only [assemble,Fin.insertNth_apply_succAbove] using
          yes k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
      have bad := (split_null μ i ((m x).inter (allIn_meas _ (c x)))).mp no
      have e : ∀ᵐ y ∂μ, y ∈ C x → ∀ᵐ z ∂copies μ n, z ∈ assemble i y ⁻¹' W x → z ∉ D := by
        filter_upwards [bad] with y hy
        intro cy
        filter_upwards [hy] with z hz
        intro h d
        apply hz
        refine ⟨h,fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl|hT
        · simpa [assemble] using cy
        exact (ok y z).mpr d j hT
      apply ih
      apply (split_null μ i ((m x).inter (allIn_meas _ (c x)))).mpr
      filter_upwards [hx i D (allIn_meas _ (c x)) e] with y hy
      filter_upwards [hy] with z hz
      exact fun k => hz k.1 ((ok y z).mp k.2)
  intro no
  apply drop Finset.univ
  filter_upwards [no] with y hy
  exact fun k => hy k.1 (fun i => k.2 i (Finset.mem_univ _))

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
