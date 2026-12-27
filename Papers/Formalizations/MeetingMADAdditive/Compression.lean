import Formalizations.MeetingMADAdditive.Bands
import InfinitaryCombinatorics.MAD.Katetov

namespace Formalizations.MeetingMADAdditive
open Set Cardinal Finset
open InfinitaryCombinatorics InfinitaryCombinatorics.SetIdeal PcfProject.Ideal
open Formalizations.MeetingMAD
open scoped NNReal ENNReal

theorem tagWeight_tail_lt (M : ℝ≥0) (L : ℕ → ℕ) {ε : ℝ≥0} (he : 0 < ε) :
    ∃ N : ℕ, ∀ i ≥ N, tagWeight M L i < ε := by
  classical
  obtain ⟨J,hJ⟩ := threshold_tail_lt M he
  obtain ⟨R,hR⟩ := threshold_tail_lt 1 he
  let E : Set (ℕ × ℕ) := ⋃ j ∈ Set.Iio J, (fun k => (j,k)) '' Set.Iio (L j)
  have hE : E.Finite := by
    dsimp [E]
    exact (finite_lt_nat J).biUnion (fun j _ => (finite_lt_nat (L j)).image _)
  obtain ⟨B,hB⟩ := (hE.image (fun z => Nat.pair z.1 z.2 + 1)).bddAbove
  let N := max (B+1) (max R 1)
  refine ⟨N,fun i hi => ?_⟩
  have hBlt : B < i := lt_of_lt_of_le (Nat.lt_succ_self B) ((le_max_left _ _).trans hi)
  have hRi : R ≤ i := (le_max_left _ _).trans ((le_max_right _ _).trans hi)
  have h1 : 1 ≤ i := (le_max_right _ _).trans ((le_max_right _ _).trans hi)
  cases i with
  | zero => omega
  | succ k =>
    let q := Nat.unpair k
    have heq : Nat.pair q.1 q.2 = k := Nat.pair_unpair k
    change (if q.2 < L q.1 then threshold M q.1 else threshold 1 (k+1)) < ε
    by_cases hq : q.2 < L q.1
    · rw [ite_eq_left hq]
      have hj : J ≤ q.1 := by
        by_contra! hn
        have hm : q ∈ E := mem_iUnion₂.mpr ⟨q.1,hn,⟨q.2,hq,Prod.mk.eta⟩⟩
        have hbound := hB (mem_image_of_mem (fun z => Nat.pair z.1 z.2+1) hm)
        rw [heq] at hbound
        exact hBlt.not_ge hbound
      exact hJ _ hj
    · rw [ite_eq_right hq]
      exact hR _ hRi

theorem tagWeight_summable_tall (M : ℝ≥0) (L : ℕ → ℕ) :
    Tall (summableIdeal (tagWeight M L)) := by
  apply (summable_tall_iff _).mpr
  intro ε he
  by_cases h : ε = ∞
  · exact ⟨0,fun _ _ => h.symm ▸ le_top⟩
  · have hpos : 0 < ε.toNNReal := ENNReal.toNNReal_pos he.ne' h
    obtain ⟨N,hN⟩ := tagWeight_tail_lt M L hpos
    refine ⟨N,fun n hn => ?_⟩
    have hle := ENNReal.coe_le_coe.mpr (hN n hn).le
    rwa [ENNReal.coe_toNNReal h] at hle

variable {C : RowSystem} {w : Point C → ℝ≥0} {M : ℝ≥0}

/-- The key finite row inequality. Reusing a label between different
rows is harmless, but within one row the positive labels are injective.
No assertion that the global map is finite-to-one is used. -/
theorem BandPlan.rowMass_le_weight (P : BandPlan C w M) (X : Set ℕ) (n : ℕ) :
    (rowMass C w (P.label ⁻¹' X) n : ℝ≥0∞) ≤ weight (tagWeight M P.L) X := by
  classical
  let Q := rowPart C (P.label ⁻¹' X) n
  let R := Q.filter (fun x => 0 < w (tag x))
  have hRsub : R ⊆ Q := Finset.filter_subset _ _
  have hsum : rowMass C w (P.label ⁻¹' X) n = ∑ x ∈ R, w (tag x) := by
    rw [rowMass_eq_part]
    symm
    apply Finset.sum_subset hRsub
    intro x hx hnot
    exact le_antisymm (le_of_not_gt (fun h => hnot (Finset.mem_filter.mpr ⟨hx,h⟩))) zero_le
  let g (x : Row C n) := P.label (tag x)
  let v := tagWeight M P.L
  have hinj : InjOn g (↑R : Set (Row C n)) :=
    P.label_inj_row n |>.mono (fun x hx => (Finset.mem_filter.mp hx).2)
  have hmem : ∀ i ∈ R.image g, i ∈ X := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    exact mem_rowPart.mp (hRsub hx)
  calc
    _ = ∑ x ∈ R, (w (tag x) : ℝ≥0∞) := by rw [hsum]; norm_cast
    _ ≤ ∑ x ∈ R, (v (g x) : ℝ≥0∞) :=
      Finset.sum_le_sum (fun x _ => ENNReal.coe_le_coe.mpr (P.point_le_label (tag x)))
    _ = ∑ i ∈ R.image g, (v i : ℝ≥0∞) := (Finset.sum_image (f := fun i : ℕ => (v i : ℝ≥0∞)) hinj).symm
    _ = ∑ i ∈ R.image g, X.indicator (fun j => (v j : ℝ≥0∞)) i :=
      Finset.sum_congr rfl (fun i hi => by simp [hmem i hi])
    _ ≤ weight v X := sum_le_tsum _

theorem BandPlan.katetov_map (P : BandPlan C w M) :
    KatetovMap (summableIdeal (tagWeight M P.L)) (additiveIdeal C w) P.label := by
  intro X hX
  have hfin : weight (tagWeight M P.L) X ≠ ∞ :=
    (summable_small _ _).mp hX
  refine ⟨(weight (tagWeight M P.L) X).toNNReal,fun n => ?_⟩
  apply ENNReal.coe_le_coe.mp
  rw [ENNReal.coe_toNNReal hfin]
  exact P.rowMass_le_weight X n

theorem BandPlan.summable_proper (P : BandPlan C w M)
    (hp : (additiveIdeal C w).IsProper) : (summableIdeal (tagWeight M P.L)).IsProper := by
  intro h
  apply hp
  have e := P.katetov_map univ h
  simpa only [preimage_univ,Set.mem_univ] using e

/-- If every positive high band is J-small, there is one actual positive,
proper tall summable sequence whose ideal reduces to the WHOLE additive
fragmented ideal. -/
theorem small_highs_summable_below {C : RowSystem} {w : Point C → ℝ≥0}
    (hp : (additiveIdeal C w).IsProper)
    (hw : ∃ M : ℝ≥0, ∀ p, w p ≤ M)
    (h : ∀ ε : ℝ≥0, 0 < ε → (additiveIdeal C w).Small (· ∈ high C w ε)) :
    ∃ v : ℕ → ℝ≥0, (∀ n, 0 < v n) ∧
      (summableIdeal v).IsProper ∧ Tall (summableIdeal v) ∧
      Katetov (summableIdeal v) (additiveIdeal C w) := by
  obtain ⟨M,hM⟩ := hw
  let V := M+1
  have hV : 0 < V := by dsimp [V]; positivity
  obtain ⟨P⟩ := bandPlan_exists hV (fun p => (hM p).trans (by dsimp [V]; exact le_add_right le_rfl)) h
  refine ⟨tagWeight V P.L,tagWeight_pos hV P.L,P.summable_proper hp,tagWeight_summable_tall V P.L,?_⟩
  exact ⟨P.label,P.katetov_map⟩

end Formalizations.MeetingMADAdditive