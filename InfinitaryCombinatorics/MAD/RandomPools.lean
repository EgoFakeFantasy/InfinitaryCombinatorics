import InfinitaryCombinatorics.MAD.RandomArray
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# One small open pool containing a tail of each small target

For add(𝓝) many targets *strictly below* the threshold, uniform
avoidance must be justified: a closed set disjoint from each old limsup
by itself would only give branchwise eventual avoidance. Here a support
argument on the countable product gives a small open set containing one
entire target from every sequence.
-/

namespace InfinitaryCombinatorics.Forcing.Random.MillerSeparation

open Set MeasureTheory Cardinal SetIdeal Invariants Invariants.Cichon Filter Topology
open scoped ENNReal NNReal
noncomputable section


open TopologicalSpace

theorem full_support {Z : Set Trials} (hz : trialLaw Z = 0) :
    ∃ K : Set Trials, IsClosed K ∧ K.Nonempty ∧ K ⊆ Zᶜ ∧
      ∀ U : Set K, IsOpen U → U.Nonempty → 0 < trialLaw (Subtype.val '' U) := by
  obtain ⟨O,sub,op,sm⟩ := Z.exists_isOpen_lt_of_lt 1 (hz.trans_lt zero_lt_one)
  let ν := trialLaw.restrict Oᶜ
  have nz : ν ≠ 0 := by
    have pos : 0 < ν univ := by
      simp only [ν, Measure.restrict_apply MeasurableSet.univ, univ_inter]
      rw [prob_compl_eq_one_sub op.measurableSet]
      exact tsub_pos_of_lt sm
    intro e
    exact pos.ne' (by rw [e];rfl)
  have contained : ν.support ⊆ Oᶜ := by
    exact Measure.support_subset_of_isClosed op.isClosed_compl
      (ae_restrict_mem op.measurableSet.compl)
  refine ⟨ν.support,Measure.isClosed_support,Measure.nonempty_support nz,
    contained.trans (compl_subset_compl.mpr sub),?_⟩
  intro U hU hu
  obtain ⟨V,hv,rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨x,hx⟩ := hu
  have hvpos : 0 < ν V := (Measure.mem_support_iff_forall x.val).mp x.property V
    (hv.mem_nhds hx)
  have eq : ν (V ∩ ν.support) = ν V := by
    apply measure_congr
    filter_upwards [Measure.support_mem_ae (μ := ν)] with z hz
    exact propext ⟨fun h => h.1,fun h => ⟨h,hz⟩⟩
  rw [← eq] at hvpos
  refine hvpos.trans_le (le_trans (Measure.restrict_le_self _)
    (measure_mono ?_))
  intro y hy
  exact ⟨⟨y,hy.2⟩,hy.1,rfl⟩

theorem null_frequent {U : ℕ → Set (ℕ → Bool)} (op : ∀ n, IsOpen (U n))
    (sm : (∑' n, law (U n)) ≠ ∞) :
    trialLaw {y : Trials | ∃ᶠ n in atTop, y n ∈ U n} = 0 := by
  let W (n : ℕ) : Set Trials := {y | y n ∈ U n}
  have eq : ∀ n, trialLaw (W n) = law (U n) := by
    intro n
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => law) n).measure_preimage
      (op n).measurableSet.nullMeasurableSet
  have e : {y : Trials | ∃ᶠ n in atTop, y n ∈ U n} = limsup W atTop := by
    ext y
    change (∃ᶠ n in atTop, y ∈ W n) ↔ y ∈ limsup W atTop
    exact mem_limsup_iff_frequently_mem.symm
  rw [e]
  exact measure_limsup_atTop_eq_zero (by simp_rw [eq];exact sm)

/-- A basis open piece of a *positive support* is needed, not merely
a nonempty open piece of an arbitrary positive closed set. -/
theorem paid {K : Set Trials} (closed : IsClosed K) (nonempty : K.Nonempty)
    (U : ℕ → Set (ℕ → Bool)) (op : ∀ n, IsOpen (U n))
    (safe : ∀ y ∈ K, ¬ ∃ᶠ n in atTop, y n ∈ U n) :
    ∃ t : (countableBasis K) × ℕ,
      ∀ y ∈ t.1.val, ∀ n ≥ t.2, (y : K).val n ∉ U n := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp closed.isCompact
  haveI : Nonempty K := nonempty.to_subtype
  let F (m : ℕ) : Set K := ⋂ n ≥ m, {y : K | y.val n ∈ U n}ᶜ
  have hf (m) : IsClosed (F m) := by
    apply isClosed_iInter
    intro n
    apply isClosed_iInter
    intro _
    exact ((op n).preimage ((continuous_apply n).comp continuous_subtype_val)).isClosed_compl
  have full : ⋃ m, F m = Set.univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨m,hm⟩ := eventually_atTop.1 (not_frequently.mp (safe _ y.property))
    exact mem_iUnion.mpr ⟨m,mem_iInter₂.mpr hm⟩
  obtain ⟨m,y,hy⟩ := nonempty_interior_of_iUnion_of_closed hf full
  obtain ⟨V,hv,_,sub⟩ := (isBasis_countableBasis K).exists_subset_of_mem_open hy isOpen_interior
  exact ⟨(⟨V,hv⟩,m),fun z hz n le => mem_iInter₂.mp (interior_subset (sub hz)) n le⟩

/-- Uniformly select one whole open target for each old set. -/
theorem pool {ι : Type} (small : #ι < additivity nullIdeal)
    (U : ι → ℕ → Set (ℕ → Bool)) (op : ∀ i n, IsOpen (U i n))
    (sm : ∀ i, (∑' n, law (U i n)) ≠ ∞) {ε : ℝ≥0∞} (pos : ε ≠ 0) :
    ∃ O : Set (ℕ → Bool), IsOpen O ∧ law O < ε ∧ ∀ i, ∃ n, U i n ⊆ O := by
  classical
  have bad := trials_null small (fun i => null_frequent (op i) (sm i))
  obtain ⟨K,cl,ne,sub,rich⟩ := full_support bad
  choose t ht using fun i => paid cl ne (U i) (op i)
    (fun y hy f => sub hy (mem_iUnion.mpr ⟨i,f⟩))
  let T := (countableBasis K) × ℕ
  let V (b : T) (n : ℕ) := ⋃ i : ι, ⋃ (_ : t i = b), U i n
  have vo (b : T) (n) : IsOpen (V b n) :=
    isOpen_iUnion fun i => isOpen_iUnion fun _ => op i n
  have pay (b : T) (y) (hy : y ∈ Subtype.val '' b.1.val) (n) (l : b.2 ≤ n) :
      y n ∉ V b n := by
    obtain ⟨z,hz,rfl⟩ := hy
    intro hit
    obtain ⟨i,eq,u⟩ := mem_iUnion₂.mp hit
    subst b
    exact ht i z hz n l u
  obtain ⟨δ,hδ,sum⟩ := ENNReal.exists_pos_sum_of_countable pos T
  choose m _ low using fun b : T => small_trial
    (rich b.1.val (isOpen_of_mem_countableBasis b.1.property)
      (nonempty_of_mem_countableBasis b.1.property))
    (vo b) (pay b) (show 0 < (δ b : ℝ≥0∞) by exact_mod_cast hδ b)
  refine ⟨⋃ b, V b (m b),isOpen_iUnion fun b => vo _ _,?_,fun i => ⟨m (t i),?_⟩⟩
  · exact (measure_iUnion_le _).trans_lt
      ((ENNReal.tsum_le_tsum fun b => (low b).le).trans_lt sum)
  · intro x hx
    exact mem_iUnion.mpr ⟨t i,mem_iUnion₂.mpr ⟨i,rfl,hx⟩⟩

end
end InfinitaryCombinatorics.Forcing.Random.MillerSeparation
