import Formalizations.UniversalNull.ForestStep

/-! Split one finite product probability by Fubini after fixing the forest. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set Filter KeyFiltration DiagonalDensity

open MeasureTheory
variable {ι κ : Type*} {Z : Type*} [TopologicalSpace Z]

def consInput (y : ι → Input) (z : Input) : Option ι → Input :=
  (MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => Input)).symm (y,z)

@[simp] theorem cons_none (y : ι → Input) (z : Input) : consInput y z none = z := rfl
@[simp] theorem cons_some (y : ι → Input) (z : Input) (i : ι) :
    consInput y z (some i) = y i := rfl

theorem cons_rect (y : ι → Input) (z : Input) (C : Option ι → Cell) :
    consInput y z ∈ rectangle C ↔ y ∈ rectangle (fun i => C (some i)) ∧ z ∈ cyl (C none) := by
  refine ⟨fun h => ⟨fun i _ => h (some i) (mem_univ _), h none (mem_univ _)⟩,?_⟩
  rintro ⟨h,k⟩ (_|i) _
  · exact k
  · exact h i (mem_univ _)

theorem cons_smul (g : Move) (y : ι → Input) (z : Input) :
    (fun i => g • consInput y z i) = consInput (fun i => g • y i) (g • z) := by
  funext i
  cases i <;> rfl

def unpack (w : (World Z × (ι → Input)) × Input) :=
  (w.1.1, consInput w.1.2 w.2)

theorem unpack_measurable : Measurable (unpack (ι := ι) (Z := Z)) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => Input)).symm.measurable.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

variable [Fintype ι] [Fintype κ]
    (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]

theorem split_ae {F : Set (World Z × (Option ι → Input))} (hf : MeasurableSet F) :
    (∀ᶠ w in orderFilter Z (inputs b a (Option ι)), w ∈ F) ↔
    ∀ᶠ w in orderFilter Z (inputs b a ι), ∀ᵐ z ∂law b a, (w.1,consInput w.2 z) ∈ F := by
  rw [eventually_curry_iff,eventually_curry_iff]
  apply eventually_congr
  filter_upwards with x
  have eq := Measure.pi_map_piOptionEquivProd (fun _ : Option ι => law b a)
  let e := (MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => Input)).symm
  change (∀ᵐ y ∂Measure.pi (fun _ : Option ι => law b a), (x,y) ∈ F) ↔ _
  rw [← eq,ae_map_iff e.measurable.aemeasurable (show MeasurableSet {y | (x,y) ∈ F} from
    measurable_prodMk_left hf)]
  exact Measure.ae_prod_iff_ae_ae (p := fun w => (x,e w) ∈ F)
    ((measurable_prodMk_left.comp e.measurable) hf)

theorem split_stable {C : Option ι → Cell} {P : Set Input}
    {F : Set (World Z × (Option ι → Input))}
    (h : Stable (inputs b a (Option ι)) C P F) :
    LocalAction (inputs b a ι) (law b a) (fun i => C (some i)) P (C none) (unpack ⁻¹' F) := by
  intro g fix
  apply eventually_curry_iff.mpr
  filter_upwards [eventually_curry_iff.mp (h g fix)] with x hx
  rw [inputs,← Measure.pi_map_piOptionEquivProd (fun _ : Option ι => law b a)] at hx
  have he := Measure.ae_ae_of_ae_prod (ae_of_ae_map
    (MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => Input)).symm.measurable.aemeasurable hx)
  filter_upwards [he] with y hy
  intro h₁ h₂
  filter_upwards [hy] with z hz
  intro h₃ h₄
  have h' : (fun i => g • consInput y z i) ∈ rectangle C := by
    rw [cons_smul]
    exact (cons_rect _ _ _).mpr ⟨h₂,h₄⟩
  have eq : (g • x,fun i => g • consInput y z i) ∈ F ↔ (x,consInput y z) ∈ F :=
    hz ((cons_rect _ _ _).mpr ⟨h₁,h₃⟩) h'
  rw [cons_smul] at eq
  exact eq

theorem split_hit {C : Option ι → Cell} {F : Set (World Z × (Option ι → Input))}
    (hf : MeasurableSet F)
    (hit : ∃ᶠ w in orderFilter Z (inputs b a (Option ι)), w.2 ∈ rectangle C ∧ w ∈ F) :
    ∃ᶠ w in orderFilter Z (inputs b a ι), w.2 ∈ rectangle (fun i => C (some i)) ∧
      ∃ᵐ z ∂law b a, z ∈ cyl (C none) ∧ (w,z) ∈ unpack ⁻¹' F := by
  have mc : MeasurableSet (rectangle C) := MeasurableSet.univ_pi fun i => cyl_measurable _
  intro off
  apply hit
  apply (split_ae b a ((mc.preimage measurable_snd).inter hf).compl).mpr
  filter_upwards [off] with w hw
  by_cases h : w.2 ∈ rectangle (fun i => C (some i))
  · have e := not_frequently.mp (show ¬ ∃ᵐ z ∂law b a, z ∈ cyl (C none) ∧ (w,z) ∈ unpack ⁻¹' F from
      fun p => hw ⟨h,p⟩)
    filter_upwards [e] with z hz
    exact fun p => hz ⟨((cons_rect _ _ _).mp p.1).2,p.2⟩
  exact Eventually.of_forall fun _ p => h ((cons_rect _ _ _).mp p.1).1

variable [CompactSpace Z] [Nonempty Z]

theorem extract_option (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})
    (ih : ∀ (c : ι → Cell) (r : Option κ → Cell), Apart c →
      Disjoint (support r) (support c) → Extract Z (inputs b a ι) c (support r))
    (C : Option ι → Cell) (r : κ → Cell) (hc : Apart C)
    (dis : Disjoint (support r) (support C)) :
    Extract Z (inputs b a (Option ι)) C (support r) := by
  let c := fun i => C (some i)
  let D := C none
  have apart : Apart c := fun i j ne => hc (show some i ≠ some j from fun e => ne (Option.some.inj e))
  have old : support c ⊆ support C := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨some i,hi⟩
  have sep : Disjoint (support r) (cyl D) := dis.mono_right (subset_iUnion (fun i => cyl (C i)) none)
  have space : Disjoint (support r ∪ cyl D) (support c) := by
    apply disjoint_union_left.mpr
    refine ⟨dis.mono_right old,disjoint_left.mpr ?_⟩
    intro z hz e
    obtain ⟨i,hi⟩ := mem_iUnion.mp e
    exact disjoint_left.mp (hc (show none ≠ some i by simp)) hz hi
  have pos : inputs b a ι (rectangle c) ≠ 0 := fun e =>
    (rectangle_pos b a hb ha c).ne' ((measureReal_eq_zero_iff).mpr e)
  have sub (d) (h : cyl d ⊆ cyl D) : Extract Z (inputs b a ι) c (support (addCell r d)) := by
    apply ih _ _ apart
    rw [support_add]
    exact space.mono_left (union_subset_union_right _ h)
  intro F hf stable hit
  obtain ⟨_,⟨p,t,rfl,hp,ht⟩,s,hs,ok⟩ := add_input hb ha apart sep space pos sub
    (unpack_measurable hf) (split_stable b a stable) (split_hit b a hf hit)
  let u : Option ι → Label Z := fun i => Option.elim i s t
  have hu (i) : (u i).val.Nonempty := by cases i with
    | none => exact hs
    | some j => exact ht j
  let W := zone C (support r) p u
  have hw : Basic C (support r) W := ⟨p,u,rfl,hp,hu⟩
  refine ⟨W,hw,?_⟩
  have hm : MeasurableSet {w | w ∈ W → w ∈ F} := by
    simpa only [show {w | w ∈ W → w ∈ F} = Wᶜ ∪ F by ext w; simp [imp_iff_not_or]] using
      hw.measurable.compl.union hf
  apply (split_ae b a hm).mpr
  filter_upwards [ok] with w h
  filter_upwards [h] with z hz
  intro e
  obtain ⟨hy,hd⟩ := (cons_rect w.2 z C).mp e.2.1
  exact hz ⟨e.1,hy,fun i => e.2.2 (some i)⟩ hd (e.2.2 none)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
