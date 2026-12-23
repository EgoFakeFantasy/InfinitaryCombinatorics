import Formalizations.UniversalNull.ForestLaw

/-! A single forest permutation acts on every member of a finite tuple.
Intermediate keys are fresh for both families, even when source and
target cylinders overlap. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set Filter KeyFiltration DiagonalDensity

variable {ι : Type*}

def Apart (c : ι → Cell) := Pairwise fun i j => Disjoint (cyl (c i)) (cyl (c j))

def Carries (g : Move) (d c : ι → Cell) :=
  ∀ i, ∀ z : Bits, g • put (d i) z = put (c i) z

theorem Carries.symm {g : Move} {c d : ι → Cell} (h : Carries g d c) :
    Carries g⁻¹ c d := fun i z => inv_smul_eq_iff.mpr (h i z).symm

theorem Carries.on_cell {g : Move} {c d : ι → Cell} (h : Carries g d c)
    (i : ι) {y : Input} (hy : y ∈ cyl (d i)) : g • y = put (c i) (tail (d i) y) := by
  have e := h i (tail (d i) y)
  rwa [put_tail hy] at e

variable [Fintype ι]

private theorem across {c d : ι → Cell} (hd : Apart d) (hc : Apart c)
    (cross : ∀ i j, Disjoint (cyl (d i)) (cyl (c j))) :
    ∃ g : Move, Carries g d c := by
  classical
  suffices ∀ s : Finset ι, ∃ g : Move,
      (∀ i ∈ s, ∀ z : Bits, g • put (d i) z = put (c i) z) ∧
      ∀ i ∉ s, ∀ z : Bits, g • put (d i) z = put (d i) z by
    obtain ⟨g,h,_⟩ := this Finset.univ
    exact ⟨g,fun i => h i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g,h,k⟩ := ih
    refine ⟨swap _ _ (cross i i) * g, ?_, ?_⟩
    · intro j hj z
      rw [mul_smul,swap_apply]
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [k j hi,exchange_left (put_mem _ _),tail_put]
      have ne : i ≠ j := by rintro rfl; contradiction
      rw [h j hj,exchange_out]
      · exact fun a => disjoint_left.mp (cross i j) a (put_mem _ _)
      · exact fun a => disjoint_left.mp (hc ne) a (put_mem _ _)
    intro j hj z
    simp only [Finset.mem_insert,not_or] at hj
    rw [mul_smul,k j hj.2,swap_apply,exchange_out]
    · exact fun a => disjoint_left.mp (hd (Ne.symm hj.1)) a (put_mem _ _)
    · exact fun a => disjoint_left.mp (cross j i) (put_mem _ _) a

theorem transport_many {d c : ι → Cell} (hd : Apart d) (hc : Apart c) :
    ∃ g : Move, Carries g d c := by
  let m := Finset.univ.sup (fun i => (d i).2.1 + (c i).2.1) + 1
  let a := fun i => root (m + (Fintype.equivFin ι i).val)
  have ha : Apart a := by
    intro i j ne
    apply diff_key
    intro e
    exact ne ((Fintype.equivFin ι).injective (Fin.ext (Nat.add_left_cancel
      (show m + (Fintype.equivFin ι i).val = m + (Fintype.equivFin ι j).val from e))))
  have big (i j : ι) : (d i).2.1 + (c i).2.1 < (a j).2.1 := by
    exact lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup
      (f := fun k => (d k).2.1 + (c k).2.1) (Finset.mem_univ i))) (Nat.le_add_right m _)
  obtain ⟨g,hg⟩ := across hd ha (fun i j => diff_key (by have := big i j; omega))
  obtain ⟨f,hf⟩ := across hc ha (fun i j => diff_key (by have := big i j; omega))
  exact ⟨f⁻¹ * g, fun i z => by rw [mul_smul,hg i z, hf.symm i z]⟩

theorem distinct_cells (y : ι → Input) (inj : Function.Injective y) :
    ∃ d : ι → Cell, Apart d ∧ ∀ i, y i ∈ cyl (d i) := by
  classical
  have sep (i j : ι) : ∃ n, i ≠ j → KeyFiltration.code n (y i) ≠ KeyFiltration.code n (y j) := by
    by_contra! h
    apply (h 0).1
    apply inj
    have e := congrArg Prod.fst (h 0).2
    refine Prod.ext e ?_
    funext n
    exact congrFun (congrArg Prod.snd (h (n+1)).2) ⟨n,by omega⟩
  choose k hk using sep
  let n := Finset.univ.sup (fun i => Finset.univ.sup (k i))
  refine ⟨fun i => slot n (y i), ?_,fun i => rfl⟩
  intro i j ne
  apply disjoint_left.mpr
  intro x hx hy
  have le : k i j ≤ n := le_trans (Finset.le_sup (f := k i) (Finset.mem_univ j))
    (Finset.le_sup (f := fun t => Finset.univ.sup (k t)) (Finset.mem_univ i))
  apply hk i j ne
  exact truncate le ((show KeyFiltration.code n x = KeyFiltration.code n (y i) from hx).symm.trans hy)

theorem move_to_keys (y : ι → Input) (inj : Function.Injective y)
    (keys : ι → ℕ) (hk : Function.Injective keys) :
    ∃ g : Move, ∀ i, (g • y i).1 = keys i := by
  obtain ⟨d,hd,h⟩ := distinct_cells y inj
  have a : Apart (fun i => root (keys i)) := fun _ _ ne => diff_key (hk.ne ne)
  obtain ⟨g,hg⟩ := transport_many hd a
  exact ⟨g,fun i => by rw [hg.on_cell i (h i)]; rfl⟩


open MeasureTheory Synchronous

def rectangle (c : ι → Cell) := Set.pi univ (fun i => cyl (c i))
def labels {Z : Type*} [TopologicalSpace Z] (t : ι → Label Z) (c : ι → Cell) :=
  ⋂ i, mark (t i) (c i)

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]

abbrev inputs (ι : Type*) [Fintype ι] := Measure.pi (fun _ : ι => law b a)
def fill (c : ι → Cell) (z : ι → Bits) := fun i => put (c i) (z i)

omit [Fintype ι] in
theorem measurable_fill (c : ι → Cell) : Measurable (fill c) :=
  Measurable.of_eval fun i => (measurable_put _).comp (measurable_pi_apply i)

theorem restrict_rectangle (c : ι → Cell) :
    (inputs b a ι).restrict (rectangle c) = (inputs b a ι (rectangle c)) •
      (Measure.pi (fun _ : ι => bits b)).map (fill c) := by
  unfold inputs rectangle
  rw [Measure.restrict_pi_pi,Measure.pi_pi]
  apply Measure.pi_eq
  intro s hs
  rw [smul_apply,smul_eq_mul,Measure.map_apply (measurable_fill c)
    (MeasurableSet.univ_pi hs)]
  have e : fill c ⁻¹' Set.pi univ s = Set.pi univ (fun i => put (c i) ⁻¹' s i) := rfl
  rw [e,Measure.pi_pi,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Measure.restrict_apply (hs i),inter_comm,cylinder_factor b a _ _ (hs i)]

variable (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})
include hb ha

theorem rectangle_pos (c : ι → Cell) : 0 < (inputs b a ι).real (rectangle c) := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  rw [inputs,rectangle,Measure.pi_pi]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact fun h => (mass_pos b a hb ha (c i)).ne' ((measureReal_eq_zero_iff).mpr h)

theorem conditional_many (c : ι → Cell) (K : Set (ι → Input)) (hK : MeasurableSet K) :
    average (inputs b a ι) K (rectangle c) =
      (Measure.pi (fun _ : ι => bits b)).real (fill c ⁻¹' K) := by
  apply (div_eq_iff (rectangle_pos b a hb ha c).ne').mpr
  rw [Measure.real,inter_comm,← Measure.restrict_apply hK,restrict_rectangle,
    smul_apply,smul_eq_mul,Measure.map_apply (measurable_fill c) hK,
    ENNReal.toReal_mul,mul_comm]
  rfl

theorem relocation_many {Z : Type*} [TopologicalSpace Z] (t : ι → Label Z)
    {c d : ι → Cell} (hc : Apart c) (hd : Apart d) :
    ∃ g : Move, (∀ x ∈ labels t d, g • x ∈ labels t c) ∧
      ∀ K : Set (ι → Input), MeasurableSet K →
        average (inputs b a ι) ((fun (y : ι → Input) i => g • y i) ⁻¹' K) (rectangle d) =
          average (inputs b a ι) K (rectangle c) := by
  obtain ⟨g,hg⟩ := transport_many hd hc
  refine ⟨g,?_,?_⟩
  · intro x hx
    apply mem_iInter.mpr
    intro i y hy
    apply mem_iInter.mp hx i (g⁻¹ • y)
    rw [hg.symm.on_cell i hy]
    exact put_mem _ _
  intro K hK
  have mg : Measurable (fun (y : ι → Input) i => g • y i) :=
    Measurable.of_eval fun i => (measurable_move g).comp (measurable_pi_apply i)
  rw [conditional_many b a hb ha _ _ (mg hK),conditional_many b a hb ha _ _ hK]
  have e : (fun (y : ι → Input) i => g • y i) ∘ fill d = fill c :=
    funext fun z => funext fun i => hg i (z i)
  rw [← preimage_comp,e]

omit ha in
theorem input_singleton (y : Input) : law b a {y} = 0 := by
  let r := max (b {true}) (b {false})
  have small (i : Bool) : b {i} < 1 := by
    apply lt_of_le_of_ne prob_le_one
    intro e
    have h := (prob_compl_eq_zero_iff (μ := b) (measurableSet_singleton i)).mpr e
    exact (hb (!i)).ne' (measure_mono_null (by cases i <;> simp) h)
  have hr : r < 1 := max_lt (small _) (small _)
  apply nonpos_iff_eq_zero.mp
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr)
  filter_upwards with n
  calc
    _ ≤ law b a (cyl (slot n y)) := measure_mono (singleton_subset_iff.mpr rfl)
    _ = _ := cylinder_mass b a _
    _ ≤ 1 * ∏ _i : Fin n, r := by
      apply mul_le_mul' prob_le_one
      apply Finset.prod_le_prod
      intro i _
      change b {y.2 i} ≤ r
      cases y.2 i
      · exact le_max_right _ _
      · exact le_max_left _ _
    _ = r^n := by simp

omit ha in
theorem collision_free : ∀ᵐ y ∂inputs b a ι, Function.Injective y := by
  have two (i j : ι) : ∀ᵐ y ∂inputs b a ι, i ≠ j → y i ≠ y j := by
    by_cases h : i = j
    · exact Eventually.of_forall fun _ ne => (ne h).elim
    let D : Set (Input × Input) := {p | p.1 = p.2}
    have hd : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
    have nd : (law b a).prod (law b a) D = 0 := by
      apply Measure.measure_prod_null_of_ae_null hd
      filter_upwards with y
      have e : Prod.mk y ⁻¹' D = {y} := by ext z; exact eq_comm
      rw [e]; exact input_singleton b a hb y
    have map : (inputs b a ι).map (fun y => (y i,y j)) = (law b a).prod (law b a) := by
      unfold inputs
      rw [← Measure.infinitePi_eq_pi]
      exact Measure.infinitePi_map_eval_prod h
    rw [← map,Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hd] at nd
    filter_upwards [compl_mem_ae_iff.mpr nd] with y hy
    exact fun _ => hy
  have all := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => two i j
  filter_upwards [all] with y hy
  exact fun i j e => Classical.byContradiction fun ne => hy i j ne e

omit ha in
theorem cover_keys (keys : ι → ℕ) (hk : Function.Injective keys) :
    ∀ᵐ y ∂inputs b a ι, ∃ g : Move, ∀ i, (g • y i).1 = keys i := by
  filter_upwards [collision_free b a hb] with y hy
  exact move_to_keys y hy keys hk

theorem pull_null {d c : ι → Cell} {g : Move} (hg : Carries g d c)
    {K : Set (ι → Input)} (hk : MeasurableSet K)
    (zero : inputs b a ι (rectangle c ∩ K) = 0) :
    ∀ᵐ y ∂inputs b a ι, y ∈ rectangle d → (fun i => g • y i) ∉ K := by
  let f := fun (y : ι → Input) i => g • y i
  have mf : Measurable f :=
    Measurable.of_eval fun i => (measurable_move g).comp (measurable_pi_apply i)
  have z : average (inputs b a ι) (f ⁻¹' K) (rectangle d) = 0 := by
    have e : f ∘ fill d = fill c := funext fun z => funext fun i => hg i (z i)
    rw [conditional_many b a hb ha _ _ (mf hk),← preimage_comp,e,
      ← conditional_many b a hb ha c K hk,Synchronous.average,Measure.real,zero,ENNReal.toReal_zero,zero_div]
  unfold Synchronous.average at z
  have h := (div_eq_zero_iff.mp z).resolve_right (rectangle_pos b a hb ha d).ne'
  have n := (measureReal_eq_zero_iff).mp h
  filter_upwards [compl_mem_ae_iff.mpr n] with y hy
  exact fun e t => hy ⟨e,t⟩

/-- A measurable invariant event null on one disjoint box is null globally. -/
theorem global_null {Z : Type*} [TopologicalSpace Z] {c : ι → Cell} (hc : Apart c)
    {E : Set (World Z × (ι → Input))} (hE : MeasurableSet E)
    (inv : ∀ g : Move, ∀ᶠ x in residual (World Z), ∀ᵐ y ∂inputs b a ι,
      (x,y) ∈ E → (g • x,fun i => g • y i) ∈ E)
    (zero : ∀ᶠ x in residual (World Z), inputs b a ι (rectangle c ∩ Prod.mk x ⁻¹' E) = 0) :
    ∀ᶠ x in residual (World Z), ∀ᵐ y ∂inputs b a ι, (x,y) ∉ E := by
  have each (d : ι → Cell) : ∀ᶠ x in residual (World Z), ∀ᵐ y ∂inputs b a ι,
      Apart d → y ∈ rectangle d → (x,y) ∉ E := by
    by_cases hd : Apart d
    · obtain ⟨g,hg⟩ := transport_many hd hc
      have tr := tendsto_residual_of_isOpenMap (continuous_move (Z := Z) g) (open_move g)
      filter_upwards [inv g,tr.eventually zero] with x hx hz
      have h := pull_null b a hb ha hg (measurable_prodMk_left hE) hz
      filter_upwards [hx,h] with y hy h'
      exact fun _ e t => h' e (hy t)
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ h => (hd h).elim
  filter_upwards [eventually_countable_forall.mpr each] with x hx
  filter_upwards [ae_all_iff.mpr hx,collision_free b a hb] with y hy inj
  obtain ⟨d,hd,h⟩ := distinct_cells y inj
  exact hy d hd (fun i _ => h i)
end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
