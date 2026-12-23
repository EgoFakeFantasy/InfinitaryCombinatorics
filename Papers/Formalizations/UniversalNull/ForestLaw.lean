import Formalizations.UniversalNull.ForestGluing
import Mathlib.Probability.Independence.InfinitePi

/-! Conditional distribution on a cylinder for independent identically
distributed bits and an independent key. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set Filter KeyFiltration DiagonalDensity

open MeasureTheory ProbabilityTheory Synchronous

variable (b : Measure Bool) [IsProbabilityMeasure b]

abbrev bits := Measure.infinitePi (fun _ : ℕ => b)

theorem bits_indep : iIndepFun (fun i : ℕ => fun z : Bits => z i) (bits b) :=
  iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)

theorem bits_map {ι : Type} [Countable ι] {f : ι → ℕ} (hf : Function.Injective f) :
    (bits b).map (fun z i => z (f i)) = Measure.infinitePi (fun _ : ι => b) := by
  have h := (bits_indep b).precomp hf
  rw [h.map_fun_eq_infinitePi_map (fun i => measurable_pi_apply (f i))]
  exact congrArg Measure.infinitePi (funext fun i =>
    Measure.infinitePi_map_eval (fun _ : ℕ => b) (f i))

def firstBits (n : ℕ) (z : Bits) : Fin n → Bool := fun i => z i
def dropBits (n : ℕ) (z : Bits) : Bits := fun i => z (i+n)

theorem split_bits (n : ℕ) : IndepFun (firstBits n) (dropBits n) (bits b) := by
  have h := (bits_indep b).indepFun_set (Iio n) (Ici n)
    (disjoint_left.mpr fun i hi hj => not_lt_of_ge (show n ≤ i from hj) hi) (fun i => measurable_pi_apply i)
  exact h.comp (φ := fun z (i : Fin n) => z ⟨i.val,i.isLt⟩)
    (ψ := fun z (i : ℕ) => z ⟨i+n,Nat.le_add_left ..⟩)
    (Measurable.of_eval fun _ => measurable_pi_apply _)
    (Measurable.of_eval fun _ => measurable_pi_apply _)

variable (a : Measure ℕ) [IsProbabilityMeasure a]

abbrev law := a.prod (bits b)

omit [IsProbabilityMeasure a] in
theorem cylinder_mass (c : Cell) :
    law b a (cyl c) = a {c.2.1} * ∏ i, b {c.2.2 i} := by
  have eq : cyl c = {c.2.1} ×ˢ (firstBits c.1 ⁻¹' {c.2.2}) := by
    ext y
    exact ⟨fun h => ⟨key_of_mem h,congrArg Prod.snd
      (show KeyFiltration.code c.1 y = c.2 from h)⟩,fun h => Prod.ext h.1 h.2⟩
  have hp : Measurable (firstBits c.1) := Measurable.of_eval fun i => measurable_pi_apply i.val
  rw [eq,law,Measure.prod_prod,← Measure.map_apply hp (measurableSet_singleton _)]
  unfold firstBits
  rw [bits_map b (f := fun i : Fin c.1 => i.val) Fin.val_injective,Measure.infinitePi_singleton_of_fintype]

omit [IsProbabilityMeasure a] in
theorem cylinder_factor (c : Cell) (K : Set Input) (hK : MeasurableSet K) :
    law b a (cyl c ∩ K) = law b a (cyl c) * bits b (put c ⁻¹' K) := by
  let P := firstBits c.1 ⁻¹' {c.2.2}
  let D := put c ⁻¹' K
  have eq : cyl c = {c.2.1} ×ˢ P := by
    ext y
    exact ⟨fun h => ⟨key_of_mem h,congrArg Prod.snd
      (show KeyFiltration.code c.1 y = c.2 from h)⟩,fun h => Prod.ext h.1 h.2⟩
  have e : cyl c ∩ K = {c.2.1} ×ˢ (P ∩ dropBits c.1 ⁻¹' D) := by
    ext y
    by_cases h : y ∈ cyl c
    · have hy : y ∈ {c.2.1} ×ˢ P := eq ▸ h
      have ok : put c (dropBits c.1 y.2) = y := put_tail h
      exact ⟨fun k => ⟨hy.1,hy.2,show put c (dropBits c.1 y.2) ∈ K by rw [ok]; exact k.2⟩,
        fun k => ⟨h,ok ▸ (show put c (dropBits c.1 y.2) ∈ K from k.2.2)⟩⟩
    · exact ⟨fun k => False.elim (h k.1),fun k => False.elim (h (eq.symm ▸
        (show y ∈ {c.2.1} ×ˢ P from ⟨k.1,k.2.1⟩)))⟩
  have hd : MeasurableSet D := (measurable_put c) hK
  have md : Measurable (dropBits c.1) := Measurable.of_eval fun i => measurable_pi_apply _
  have td : bits b (dropBits c.1 ⁻¹' D) = bits b D := by
    rw [← Measure.map_apply md hd]
    unfold dropBits
    rw [bits_map b (f := fun i => i+c.1) (fun _ _ h => Nat.add_right_cancel h)]
  rw [e,eq,law,Measure.prod_prod,Measure.prod_prod,mul_assoc]
  exact congrArg (a {c.2.1} * ·) (((split_bits b c.1).measure_inter_preimage_eq_mul
    _ D (measurableSet_singleton c.2.2) hd).trans (congrArg (bits b P * ·) td))


variable (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})
include hb ha

theorem mass_pos (c : Cell) : 0 < (law b a).real (cyl c) := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  rw [cylinder_mass]
  exact mul_ne_zero (ha _).ne' (Finset.prod_ne_zero_iff.mpr fun i _ => (hb _).ne')

theorem conditional (c : Cell) (K : Set Input) (hK : MeasurableSet K) :
    average (law b a) K (cyl c) = (bits b).real (put c ⁻¹' K) := by
  apply (div_eq_iff (mass_pos b a hb ha c).ne').mpr
  rw [Measure.real, cylinder_factor b a c K hK, ENNReal.toReal_mul, mul_comm]
  rfl

theorem carry_average {c d : Cell} {f : Input → Input} (mf : Measurable f)
    (eq : ∀ y ∈ cyl d, f y = put c (tail d y)) (K : Set Input) (hK : MeasurableSet K) :
    average (law b a) (f ⁻¹' K) (cyl d) = average (law b a) K (cyl c) := by
  rw [conditional b a hb ha _ _ (mf hK), conditional b a hb ha _ _ hK]
  have e : put d ⁻¹' (f ⁻¹' K) = put c ⁻¹' K := by
    ext z
    simp only [mem_preimage,eq _ (put_mem d z),tail_put]
  rw [e]

theorem relocation {Z : Type*} [TopologicalSpace Z] : Relocation (law b a) cyl
    (mark (Z := Z)) (fun (g : Move) x => g • x) (fun g y => g • y) := by
  intro t c d
  obtain ⟨g,eq,back⟩ := transport d c
  exact ⟨g, fun x hx y hy => hx _ (back y hy),
    carry_average b a hb ha (measurable_move g) eq⟩

theorem nonsingular (g : Move) :
    Tendsto (fun y : Input => g • y) (ae (law b a)) (ae (law b a)) := by
  let μ := law b a
  refine move_induction (fun f => Tendsto f (ae μ) (ae μ)) tendsto_id ?_
    (fun _ _ u v => u.comp v) g
  intro c d dis U hu
  let K := toMeasurable μ Uᶜ
  have hk : MeasurableSet K := measurableSet_toMeasurable _ _
  have nk : μ K = 0 := (measure_toMeasurable _).trans (mem_ae_iff.mp hu)
  have mf : Measurable (exchange c d) := measurable_move (swap _ _ dis)
  have small (p q : Cell) (eq : ∀ y ∈ cyl p, exchange c d y = put q (tail p y)) :
      μ (cyl p ∩ exchange c d ⁻¹' K) = 0 := by
    have e := carry_average b a hb ha mf eq K hk
    have z : μ.real (cyl q ∩ K) = 0 :=
      (measureReal_eq_zero_iff).mpr (measure_mono_null inter_subset_right nk)
    change μ.real _ / μ.real (cyl p) = μ.real (cyl q ∩ K) / _ at e
    rw [z,zero_div,div_eq_iff (mass_pos b a hb ha p).ne',zero_mul] at e
    exact (measureReal_eq_zero_iff).mp e
  have nc := small c d (fun _ h => exchange_left h)
  have nd := small d c (fun _ h => exchange_right dis h)
  apply mem_ae_iff.mpr
  apply measure_mono_null _ (measure_union_null (measure_union_null nc nd) nk)
  intro x h
  have he : exchange c d x ∈ K := subset_toMeasurable μ Uᶜ h
  by_cases hc : x ∈ cyl c
  · exact Or.inl (Or.inl ⟨hc,he⟩)
  by_cases hd : x ∈ cyl d
  · exact Or.inl (Or.inr ⟨hd,he⟩)
  rw [exchange_out hc hd] at he
  exact Or.inr he

theorem fixed_forest {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {E : Set (World Z × Input)} (hE : MeasurableSet E) :
    (∀ g : Move, ∀ᶠ x in residual (World Z), ∀ᵐ y ∂law b a,
      (g • x,g • y) ∈ E ↔ (x,y) ∈ E) ↔
    Generated (residual (World Z)) (law b a) cyl mark E :=
  fixed_one (G := Move) (law b a) (mass_pos b a hb ha) mark mark_open (basics Z)
    basic_open basic_dense continuous_move open_move measurable_move
    (nonsingular b a hb ha) (relocation b a hb ha) placement mark_refine pieces hE
end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
