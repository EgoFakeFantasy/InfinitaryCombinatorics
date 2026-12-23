import Formalizations.UniversalNull.MountedPoints
import Formalizations.UniversalNull.SlotCharge

/-! Locate a fixed positive slice before choosing the fine table. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.Birth
open Set MeasureTheory Filter SamplerState InfinitaryCombinatorics.Forcing KeyFiltration
open scoped InfinitaryCombinatorics.Forcing ENNReal
universe u

variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]

def singleBox (c : Cell) := rectangle (fun _ : Unit => c)

theorem single_meas (c : Cell) : MeasurableSet (singleBox c) :=
  MeasurableSet.univ_pi fun _ => cyl_measurable _

theorem single_iff (c : Cell) (w : Unit → Input) : w ∈ singleBox c ↔ w () ∈ cyl c :=
  ⟨fun h => h () trivial,fun h i _ => by cases i; exact h⟩

theorem slice_positive (μ : Measure (Unit → Input)) [IsProbabilityMeasure μ]
    (E : Set (World Z × (Unit → Input))) (m : MeasurableSet E)
    (ne : event (orderFilter Z μ) E m ≠ ⊥) :
    ∃ c : Cell, ∃ s : Set (World Z), ∃ ms : MeasurableSet s, ∃ ε : ℝ≥0∞,
      event (residual (World Z)) s ms ≠ ⊥ ∧ 0 < ε ∧
      ∀ x ∈ s, ε ≤ μ (singleBox c ∩ fibre E x) := by
  by_contra no
  have each (c : Cell) (n : ℕ) : ∀ᶠ x in residual (World Z),
      ¬ (n : ℝ≥0∞)⁻¹ < μ (singleBox c ∩ fibre E x) := by
    let s := {x | (n : ℝ≥0∞)⁻¹ < μ (singleBox c ∩ fibre E x)}
    have ms : MeasurableSet s := measurableSet_lt measurable_const
      (measurable_measure_prodMk_left (ν := μ) (((single_meas c).preimage measurable_snd).inter m))
    have zero : event (residual (World Z)) s ms = ⊥ := by
      by_contra nz
      exact no ⟨c,s,ms,_,nz,ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n),
        fun _ hx => le_of_lt hx⟩
    exact (event_le _ (ht := MeasurableSet.empty)).mp zero.le
  apply ne
  apply (event_zero μ E m).mpr
  filter_upwards [eventually_countable_forall.mpr (fun c =>
    eventually_countable_forall.mpr (each c))] with x hx
  intro h
  apply h
  have z (c) : μ (singleBox c ∩ fibre E x) = 0 := by
    by_contra nz
    obtain ⟨n,hn⟩ := ENNReal.exists_inv_nat_lt nz
    exact hx c n hn
  apply measure_mono_null _ (measure_iUnion_null z)
  intro y hy
  exact mem_iUnion.mpr ⟨slot 0 (y ()),(single_iff _ _).mpr rfl,hy⟩

variable {ι : Type*} [Fintype ι]
    (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

abbrev TablePoint (Z ι : Type*) [TopologicalSpace Z] := Point (Completion (Mounted Z ι))

structure SlotState {c : ι → Cell} (s : Installed Z (law b a) c) where
  v : ι → TablePoint Z ι → Full b a Z Unit → ℝ≥0∞
  charge : ∀ i x, Charge (v i x)
  pin : ∀ (i : ι) (p : Mounted Z ι) (t : Label Z), (p.2.val i).val ⊆ t.val →
    ∀ x : TablePoint Z ι, x (cone p) → v i x (sampleVal b a (fun _ : Unit => t)) = 1
  hit : ∀ E (me : MeasurableSet E) L (ml : MeasurableSet L) (ε : ℝ≥0∞),
    0 < ε → (∀ y ∈ L, ε ≤ inputs b a Unit ((⋃ i, singleBox (c i)) ∩ fibre E y)) →
    s.state (event _ L ml) ≠ ⊥ →
    ∃ (i : ι) (p : Mounted Z ι) (d : ℝ≥0∞), 0 < d ∧
      ∀ x : TablePoint Z ι, x (cone p) → d ≤ v i x (event _ E me)

include hb ha in
theorem slot_state {c : ι → Cell} (s : Installed Z (law b a) c) :
    Nonempty (SlotState b a s) := by
  have pos (i) : inputs b a Unit (singleBox (c i)) ≠ 0 := fun e =>
    (rectangle_pos b a hb ha (fun _ : Unit => c i)).ne' ((measureReal_eq_zero_iff).mpr e)
  obtain ⟨v,hv,full,hit⟩ := slot_charge _ _ (fun i => single_meas (c i)) pos s.state
  refine ⟨⟨v,hv,?_,?_⟩⟩
  · intro i p t le x hx
    let U : OpenPart Z := ⟨mark t (c i),mark_open _ _⟩
    have h : covers s.w U p := by
      intro w hw z hz y hy
      rw [s.pin w z i y hy]
      exact le (hz i)
    apply full i _ (measurable_reads (fun _ : Unit => t)) U.val U.property.measurableSet
      _ x (point_mono x (s.realize U p h) hx)
    intro w hw y hy j
    exact ⟨_,hy j trivial,hw⟩
  intro E m L ml ε he hi hn
  obtain ⟨i,u,d,ne,hd,all⟩ := hit E m L ml ε he hi hn
  obtain ⟨_,⟨p,rfl⟩,le⟩ := cone_dense.2 u ne
  exact ⟨i,p,d,hd,fun x hx => all x (point_mono x le hx)⟩

include hb in
theorem slots_hit
    (F : ∀ n (c : Fin n → Cell), Apart c → Installed Z (law b a) c)
    (S : ∀ n c h, SlotState b a (F n c h)) (v : Full b a Z Unit) (ne : v ≠ ⊥) :
    ∃ (n : ℕ) (c : Fin n → Cell) (h : Apart c) (i : Fin n) (p : Mounted Z (Fin n))
      (d : ℝ≥0∞), 0 < d ∧ ∀ x : TablePoint Z (Fin n), x (cone p) → d ≤ (S n c h).v i x v := by
  obtain ⟨E,m,rfl⟩ := event_rep _ v
  obtain ⟨k,L,ml,ε,pos,he,high⟩ := slice_positive _ E m ne
  let r := fun _ : Unit => k
  have hr : (support r).Nonempty :=
    ⟨_,mem_iUnion.mpr ⟨(),put_mem k (fun _ => false)⟩⟩
  obtain ⟨n,c,h,_,cov,_,hit⟩ := forward_hit b a hb F r hr _ pos zero_lt_one
  have cover : singleBox k = ⋃ i, singleBox (c i) := by
    ext y
    simp only [single_iff,mem_iUnion]
    have e : y () ∈ support c ↔ y () ∈ support r := by rw [cov]
    simpa [support,r] using e.symm
  rw [cover] at high
  obtain ⟨i,p,d,hd,ok⟩ := (S n c h).hit E m L ml ε he high hit
  exact ⟨n,c,h,i,p,d,hd,ok⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.Birth
