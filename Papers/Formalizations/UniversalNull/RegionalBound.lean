import Formalizations.UniversalNull.CopiesAvoidance
import Formalizations.UniversalNull.ThinRegion

/-! Local compression obstruction for the forest law. A move may distort
the masses of the cylinders. We always sum using their original weights. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Synchronous

def Inside (L : Set Input) (g : Move) := ∀ y ∉ L, g • y = y

def Sends {ι : Type*} (L : Set Input) (c : ι → Cell) (d : ℕ)
    (y : ι → Input) (g : Move) := Inside L g ∧ Carries g c (fun i => slot d (y i))

variable {ι : Type*} [Fintype ι] {L : Set Input}
variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})


include hb ha in
theorem regional_bound {c : ι → Cell} {d : ℕ} {y : ι → Input} {g : Move}
    (h : Sends L c d y g) {K : Set Input} (m : MeasurableSet K) (sub : K ⊆ L) :
    (law b a).real ((fun z => g • z) ⁻¹' K) ≤
      (law b a).real (L \ support c) +
      ∑ i, (law b a).real (cyl (c i)) * average (law b a) K (cyl (slot d (y i))) := by
  let T := (fun z => g • z) ⁻¹' K
  have incl : T ⊆ (L \ support c) ∪ ⋃ i, cyl (c i) ∩ T := by
    intro z hz
    by_cases h' : z ∈ support c
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h'
      exact .inr (mem_iUnion.mpr ⟨i,hi,hz⟩)
    refine .inl ⟨?_,h'⟩
    by_contra no
    exact no (sub ((h.1 z no) ▸ (show g • z ∈ K from hz)))
  refine (measureReal_mono incl).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((measureReal_iUnion_fintype_le _).trans ?_)))
  apply le_of_eq
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := carry_average b a hb ha (measurable_move g) (fun _ hy => h.2.on_cell i hy) K m
  rw [← e, Synchronous.average, mul_div_cancel₀ _ (mass_pos b a hb ha _).ne']

include hb ha in
theorem regional_escape (c : ι → Cell) {δ : ℝ} (loss : (law b a).real (L \ support c) < δ)
    {K : Set Input} (m : MeasurableSet K) (sub : K ⊆ L) :
    ∀ᵐ y ∂inputs b a ι, (∃ᶠ d in atTop, ∃ g, Sends L c d y g ∧
      δ < (law b a).real ((fun z => g • z) ⁻¹' K)) → ∃ i, y i ∈ K := by
  have nonsing (i : ι) : QuasiMeasurePreserving (fun y : ι → Input => y i)
      (inputs b a ι) (law b a) :=
    (measurePreserving_eval (fun _ : ι => law b a) i).quasiMeasurePreserving
  filter_upwards [simultaneous (law b a) levels (inputs b a ι)
    (fun i y => y i) nonsing generates K m (fun d y => cyl (slot d y))
    slot_measurable (fun _ _ => mass_pos b a hb ha _) slot_atom
    (fun i => (law b a).real (cyl (c i))) loss] with y hy
  intro often
  apply hy
  apply often.mono
  rintro d ⟨g,s,v⟩
  exact v.trans_le (regional_bound b a hb ha s m sub)

include hb ha in
theorem no_compression {X : Type*} {F : Filter X} [CountableInterFilter F]
    {n : ℕ} (c : Fin (n+1) → Cell) {δ : ℝ} (loss : (law b a).real (L \ support c) < δ)
    (K : X → Set Input) (m : ∀ x, MeasurableSet (K x)) (sub : ∀ x, K x ⊆ L)
    (W : X → Set (Fin (n+1) → Input)) (w : ∀ x, MeasurableSet (W x))
    (hits : ∀ i D, MeasurableSet D → ∀ k,
      Hits F (law b a) (fun x => (K x)ᶜ) (fun x => testSlot (law b a) i (W x) D k))
    (moves : ∀ᶠ x in F, ∀ᵐ y ∂inputs b a (Fin (n+1)), y ∈ W x →
      ∃ᶠ d in atTop, ∃ g, Sends L c d y g ∧
        δ < (law b a).real ((fun z => g • z) ⁻¹' K x)) :
    ∀ᶠ x in F, ∀ᵐ y ∂inputs b a (Fin (n+1)), y ∉ W x := by
  filter_upwards [moves,copies_avoid (law b a) _ W w (fun x => (m x).compl) hits] with x hx h
  apply h
  filter_upwards [hx, regional_escape b a hb ha c loss (m x) (sub x)] with y hy e
  intro hy' no
  obtain ⟨i,hi⟩ := e (hy hy')
  exact no i hi

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
