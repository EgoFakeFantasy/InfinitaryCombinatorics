import Formalizations.UniversalNull.ForestSuprema
import Formalizations.UniversalNull.FixedSections

/-! Conditional continuity from below, even over non-ccc bases. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open MeasureTheory Filter Set DiagonalDensity
open scoped ENNReal symmDiff

variable {X Ω I : Type*} [TopologicalSpace X] [BaireSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]

def fibre (E : Set (X × Ω)) (x : X) := Prod.mk x ⁻¹' E

omit [TopologicalSpace X] [MeasurableSpace X] [BaireSpace X] [BorelSpace X] in
theorem fibre_mono {s t : Set Ω} (h : ∀ᵐ y ∂ν, y ∈ s → y ∈ t) :
    ν.real s ≤ ν.real t := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

theorem fibre_gap {s t D U : Set Ω} (ms : MeasurableSet s) (mt : MeasurableSet t)
    (hs : ∀ᵐ y ∂ν, y ∈ s → y ∈ U) (ht : ∀ᵐ y ∂ν, y ∈ t → y ∈ U) :
    ν.real s + ν.real (t \ D) ≤ ν.real U + ν.real (D ∆ s) := by
  have le : ν.real (s ∪ (t \ s)) ≤ ν.real U := by
    apply fibre_mono
    filter_upwards [hs,ht] with y a b
    exact fun h => h.elim a (fun k => b k.1)
  rw [measureReal_union disjoint_sdiff_right (mt.diff ms)] at le
  have sub : t \ D ⊆ (t \ s) ∪ (D ∆ s) := by
    intro y h
    by_cases k : y ∈ s
    · exact Or.inr (mem_symmDiff.mpr (Or.inr ⟨k,h.2⟩))
    exact Or.inl ⟨h.1,k⟩
  linarith [(measureReal_mono (μ := ν) sub).trans (measureReal_union_le _ _)]

variable [MeasurableSpace.CountablyGenerated Ω] [Nonempty I]
    (K : I → Set (X × Ω)) (mk : ∀ i, MeasurableSet (K i))
    (dir : ∀ i j, ∃ k, Below (residual X) ν (K i) (K k) ∧ Below (residual X) ν (K j) (K k))
    (r : X → ℝ) (mr : Measurable r)
    (cap : ∀ i, ∀ᶠ x in residual X, ν.real (fibre (K i) x) ≤ r x)
include mk dir mr cap

theorem approximate_cap (δ : ℝ) (pos : 0 < δ) :
    ∃ V : Set (X × Ω), MeasurableSet V ∧
      (∀ᶠ x in residual X, ν.real (fibre V x) ≤ r x + δ) ∧
      ∀ i, ∀ᶠ x in residual X, ν.real (fibre (K i) x \ fibre V x) ≤ 2 * δ := by
  obtain ⟨D,md,dense⟩ := FixedSections.tests ν
  let loss (d : ℕ) (i : I) (x : X) := ν.real (fibre (K i) x \ D d)
  have ml (d i) : Measurable (loss d i) :=
    (measurable_measure_prodMk_left (ν := ν) ((mk i).diff ((md d).preimage measurable_snd))).ennreal_toReal
  choose U op up least using fun d => open_join (fun i => {x | 2 * δ < loss d i x})
    (fun i => measurableSet_lt measurable_const (ml d i))
  let G (d : ℕ) := {x | ν.real (D d) ≤ r x + δ} \ U d
  have mg (d) : MeasurableSet (G d) :=
    (measurableSet_le measurable_const (mr.add_const δ)).diff (op d).measurableSet
  let bad := (⋃ d, G d)ᶜ
  have mb : MeasurableSet bad := (MeasurableSet.iUnion mg).compl
  have mass (i) : Measurable fun x => ν.real (fibre (K i) x) :=
    (measurable_measure_prodMk_left (ν := ν) (mk i)).ennreal_toReal
  have drop (R : ℝ) (h : ∀ i, ∀ᶠ x in residual X, x ∈ bad → ν.real (fibre (K i) x) ≤ R)
      (i : I) : ∀ᶠ x in residual X, x ∈ bad → ν.real (fibre (K i) x) ≤ R - δ := by
    let test (d : ℕ) := {x | x ∈ bad ∧ R - δ < ν.real (fibre (K i) x) ∧
      ν.real (D d ∆ fibre (K i) x) < δ}
    have no (d) : ∀ᶠ x in residual X, x ∈ U d → x ∉ test d := by
      have m : Measurable fun x => ν.real (D d ∆ fibre (K i) x) :=
        (measurable_measure_prodMk_left (ν := ν)
          (((md d).preimage measurable_snd).symmDiff (mk i))).ennreal_toReal
      apply least d (test d)ᶜ (mb.inter ((measurableSet_lt measurable_const (mass i)).inter
        (measurableSet_lt m measurable_const))).compl
      intro j
      obtain ⟨k,ik,jk⟩ := dir i j
      filter_upwards [h k,ik,jk] with x hx hi hj
      change 2 * δ < ν.real (fibre (K j) x \ D d) → x ∉ test d
      rintro gt ⟨xb,xi,xd⟩
      have gap := fibre_gap ν (D := D d) (U := fibre (K k) x)
        ((mk i).preimage measurable_prodMk_left) ((mk j).preimage measurable_prodMk_left) hi hj
      unfold fibre at *
      linarith [hx xb]
    filter_upwards [cap i,eventually_countable_forall.mpr no] with x rx hx
    intro xb
    by_contra! hi
    obtain ⟨d,hd⟩ := dense _ ((mk i).preimage (measurable_prodMk_left (x := x)))
      _ (ENNReal.ofReal_pos.mpr pos)
    have dx : ν.real (D d ∆ fibre (K i) x) < δ := (ENNReal.lt_ofReal_iff_toReal_lt
      (measure_ne_top _ _)).mp hd
    have sub : D d ⊆ fibre (K i) x ∪ (D d ∆ fibre (K i) x) :=
      fun y hy => or_iff_not_imp_left.mpr fun n => mem_symmDiff.mpr (Or.inl ⟨hy,n⟩)
    have bound := (measureReal_mono (μ := ν) sub).trans (measureReal_union_le _ _)
    exact xb (mem_iUnion.mpr ⟨d,by exact ⟨bound.trans (add_le_add rx dx.le),fun u => hx d u ⟨xb,hi,dx⟩⟩⟩)
  have all (n : ℕ) (i : I) : ∀ᶠ x in residual X, x ∈ bad →
      ν.real (fibre (K i) x) ≤ ν.real univ - n * δ := by
    induction n generalizing i with
    | zero => simpa using (Eventually.of_forall (f := residual X) fun x (_ : x ∈ bad) =>
        measureReal_mono (μ := ν) (subset_univ (fibre (K i) x)))
    | succ n ih => simpa [Nat.cast_succ,add_mul,sub_sub] using drop _ ih i
  obtain ⟨n,hn⟩ := exists_nat_gt (ν.real univ / δ)
  have cover : ∀ᶠ x in residual X, x ∈ ⋃ d, G d := by
    filter_upwards [all n (Classical.arbitrary I)] with x hx
    by_contra no
    exact (not_lt.mpr (measureReal_nonneg.trans (hx no))) (sub_neg.mpr ((div_lt_iff₀ pos).mp hn))
  let V := ⋃ d, disjointed G d ×ˢ D d
  have piece (x) (h : x ∈ ⋃ d, G d) : ∃ d, x ∈ G d ∧ fibre V x = D d := by
    rw [← iUnion_disjointed] at h
    obtain ⟨d,hd⟩ := mem_iUnion.mp h
    refine ⟨d,disjointed_le G d hd,?_⟩
    ext y
    constructor
    · intro a
      obtain ⟨j,hj⟩ := mem_iUnion.mp a
      have eq : d = j := by
        by_contra ne
        exact disjoint_left.mp (disjoint_disjointed G ne) hd hj.1
      exact eq.symm ▸ (show y ∈ D j from hj.2)
    exact fun a => mem_iUnion.mpr ⟨d,hd,a⟩
  refine ⟨V,MeasurableSet.iUnion fun d => (MeasurableSet.disjointed mg d).prod (md d),?_,?_⟩
  · filter_upwards [cover] with x hx
    obtain ⟨d,hd,eq⟩ := piece x hx
    rw [eq]
    exact hd.1
  intro i
  filter_upwards [cover,eventually_countable_forall.mpr (fun d => up d i)] with x hx ex
  obtain ⟨d,hd,eq⟩ := piece x hx
  rw [eq]
  exact le_of_not_gt fun h => hd.2 (ex d h)


theorem exact_cap {ε : ℝ} (he : 0 < ε) :
    ∃ W : Set (X × Ω), MeasurableSet W ∧ (∀ i, Below (residual X) ν (K i) W) ∧
      ∀ᶠ x in residual X, ν.real (fibre W x) ≤ r x + ε := by
  obtain ⟨d,hd,sum⟩ := ENNReal.exists_pos_sum_of_countable' (ENNReal.ofReal_pos.mpr he).ne' ℕ
  have small (i) := lt_of_le_of_lt (le_tsum d i) sum
  have fin (i) := (small i).trans ENNReal.ofReal_lt_top
  have pos i := ENNReal.toReal_pos (hd i).ne' (fin i).ne
  choose V mv ub err using fun n => approximate_cap ν K mk dir r mr cap _ (pos n)
  let W := ⋃ k, ⋂ n ≥ k, V n
  refine ⟨W,MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => mv n,?_,?_⟩
  · intro i
    filter_upwards [eventually_countable_forall.mpr (fun n => err n i)] with x hx
    have bd (n) : ν (fibre (K i) x \ fibre (V n) x) ≤ 2 * d n := by
      apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (ENNReal.mul_lt_top (by norm_num) (fin n)).ne).mp
      rw [ENNReal.toReal_mul,ENNReal.toReal_ofNat]
      exact hx n
    have total : (∑' n, ν (fibre (K i) x \ fibre (V n) x)) ≠ ∞ := by
      apply ne_of_lt
      apply lt_of_le_of_lt (tsum_le_tsum bd)
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_lt_top (by norm_num) (sum.trans ENNReal.ofReal_lt_top)
    filter_upwards [ae_eventually_notMem total] with y hy
    intro h
    obtain ⟨k,hk⟩ := eventually_atTop.mp hy
    exact mem_iUnion.mpr ⟨k,mem_iInter₂.mpr fun n hn => Classical.byContradiction fun no => hk n hn ⟨h,no⟩⟩
  filter_upwards [eventually_countable_forall.mpr ub] with x hx
  let T := fun k => ⋂ n ≥ k, fibre (V n) x
  have mono : Monotone T := fun _ _ le _ h => mem_iInter₂.mpr fun n hn =>
    mem_iInter₂.mp h n (le.trans hn)
  have eq : fibre W x = ⋃ k, T k := by ext; simp [T,W,fibre]
  rw [eq,Measure.real,mono.measure_iUnion]
  have up (n) : ν.real (T n) ≤ r x + ε :=
    (measureReal_mono (show T n ⊆ fibre (V n) x from iInter₂_subset n le_rfl)).trans
      ((hx n).trans (add_le_add le_rfl ((ENNReal.lt_ofReal_iff_toReal_lt (fin n).ne).mp (small n)).le))
  have nn := measureReal_nonneg.trans (up 0)
  have le : (⨆ n, ν (T n)) ≤ ENNReal.ofReal (r x + ε) := iSup_le fun n =>
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) nn).mpr (up n)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top le).trans_eq (ENNReal.toReal_ofReal nn)


/-- Conditional section mass preserves directed joins of arbitrary cardinality.
All bounds hold separately modulo the residual filter. -/
theorem directed_cap (V : Set (X × Ω))
    (least : ∀ W, MeasurableSet W → (∀ i, Below (residual X) ν (K i) W) →
      Below (residual X) ν V W) :
    ∀ᶠ x in residual X, ν.real (fibre V x) ≤ r x := by
  have each (n : ℕ) : ∀ᶠ x in residual X, ν.real (fibre V x) ≤ r x + 1 / ((n:ℝ)+1) := by
    obtain ⟨W,mw,up,h⟩ := exact_cap ν K mk dir r mr cap
      (show 0 < 1 / ((n:ℝ)+1) by positivity)
    filter_upwards [least W mw up,h] with x le b
    exact (fibre_mono ν le).trans b
  filter_upwards [eventually_countable_forall.mpr each] with x hx
  by_contra! h
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
  exact (not_lt.mpr (hx n)) (by linarith)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
