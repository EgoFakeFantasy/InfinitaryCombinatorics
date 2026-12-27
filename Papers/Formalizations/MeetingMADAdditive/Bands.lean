import Formalizations.MeetingMADAdditive.Rows

namespace Formalizations.MeetingMADAdditive
open Set Cardinal Finset
open InfinitaryCombinatorics InfinitaryCombinatorics.SetIdeal PcfProject.Ideal
open Formalizations.MeetingMAD
open scoped NNReal ENNReal

/-- A reciprocal band system instead of dyadic bands. Its thresholds
are positive and decrease to zero, which is all the compression uses. -/
noncomputable def threshold (M : ℝ≥0) (j : ℕ) : ℝ≥0 := M / ((j : ℝ≥0)+1)

theorem threshold_pos {M : ℝ≥0} (hM : 0 < M) (j : ℕ) :
    0 < threshold M j := by
  unfold threshold
  positivity

theorem threshold_tail_lt (M : ℝ≥0) {ε : ℝ≥0} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, threshold M n < ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (M/ε)
  refine ⟨N,fun n hn => ?_⟩
  have h : M < (N : ℝ≥0) * ε := (div_lt_iff₀ he).mp hN
  unfold threshold
  apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ≥0)+1)).mpr
  calc
    M < (N : ℝ≥0)*ε := h
    _ = ε*(N : ℝ≥0) := mul_comm _ _
    _ ≤ ε*((n : ℝ≥0)+1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast (show N ≤ n+1 by omega)

def band (C : RowSystem) (w : Point C → ℝ≥0) (M : ℝ≥0) (j : ℕ) : Set (Point C) :=
  {p | threshold M (j+1) < w p ∧ w p ≤ threshold M j}

theorem band_exists {C : RowSystem} {w : Point C → ℝ≥0} {M : ℝ≥0}
    (hw : ∀ p, w p ≤ M) {p : Point C} (hp : 0 < w p) :
    ∃ j, p ∈ band C w M j := by
  classical
  obtain ⟨N,hN⟩ := threshold_tail_lt M hp
  have hex : ∃ j, threshold M (j+1) < w p := ⟨N,hN (N+1) (by omega)⟩
  let j := Nat.find hex
  refine ⟨j,Nat.find_spec hex,?_⟩
  cases hj : j with
  | zero =>
    simpa [hj,threshold] using hw p
  | succ k =>
    by_contra! bad
    have hb : threshold M (k+1) < w p := by simpa only [hj] using bad
    have hl := Nat.find_min' hex hb
    change j ≤ k at hl
    omega

theorem small_bands_row_bound {C : RowSystem} {w : Point C → ℝ≥0} {M : ℝ≥0}
    (hM : 0 < M)
    (h : ∀ ε : ℝ≥0, 0 < ε → (additiveIdeal C w).Small (· ∈ high C w ε))
    (j : ℕ) :
    ∃ L : ℕ, ∀ n, (rowPart C (band C w M j) n).card ≤ L := by
  have he := threshold_pos hM (j+1)
  have hs : (additiveIdeal C w).Small (· ∈ band C w M j) :=
    (additiveIdeal C w).subset_small (h _ he) (fun p hp => hp.1.le)
  obtain ⟨V,hV⟩ := hs
  obtain ⟨L,hL⟩ := exists_nat_gt (V / threshold M (j+1))
  refine ⟨L,fun n => ?_⟩
  have hh : ((rowPart C (band C w M j) n).card : ℝ≥0) * threshold M (j+1) ≤ V :=
    (rowMass_lower (w := w) (X := band C w M j) (fun p hp => hp.1.le) n).trans (hV n)
  have hc := (le_div_iff₀ he).mpr hh
  exact_mod_cast hc.trans hL.le

/-- The genuine finite labels in one band are reused across different
rows, but are injective within each individual row. -/
structure BandPlan (C : RowSystem) (w : Point C → ℝ≥0) (M : ℝ≥0) where
  scalePos : 0 < M
  upper : ∀ p, w p ≤ M
  bandOf : Point C → ℕ
  bandProp : ∀ p, 0 < w p → p ∈ band C w M (bandOf p)
  L : ℕ → ℕ
  slot : ℕ → (n : ℕ) → Row C n → ℕ
  slotBound : ∀ j n x, x ∈ rowPart C (band C w M j) n → slot j n x < L j
  slotInj : ∀ j n, InjOn (slot j n) (↑(rowPart C (band C w M j) n) : Set (Row C n))

theorem bandPlan_exists {C : RowSystem} {w : Point C → ℝ≥0} {M : ℝ≥0}
    (hM : 0 < M) (hw : ∀ p, w p ≤ M)
    (h : ∀ ε : ℝ≥0, 0 < ε → (additiveIdeal C w).Small (· ∈ high C w ε)) :
    Nonempty (BandPlan C w M) := by
  classical
  let b (p : Point C) : ℕ :=
    if hp : 0 < w p then (band_exists hw hp).choose else 0
  have hb (p : Point C) (hp : 0 < w p) : p ∈ band C w M (b p) := by
    simp only [b,dite_eq_left hp]
    exact (band_exists hw hp).choose_spec
  choose L hL using small_bands_row_bound hM h
  have embed (j n : ℕ) :
      Nonempty (↥(rowPart C (band C w M j) n) ↪ Fin (L j)) := by
    apply (Cardinal.le_def _ _).mp
    have hc : #↥(rowPart C (band C w M j) n) = ((rowPart C (band C w M j) n).card : Cardinal) := by
      rw [Cardinal.mk_fintype]
      exact_mod_cast Fintype.card_coe (rowPart C (band C w M j) n)
    rw [hc,mk_fin]
    exact_mod_cast hL j n
  let e (j n : ℕ) := Classical.choice (embed j n)
  let slot (j n : ℕ) (x : Row C n) := if hx : x ∈ rowPart C (band C w M j) n then
    (e j n ⟨x,hx⟩).val else 0
  refine ⟨⟨hM,hw,b,hb,L,slot,?_,?_⟩⟩
  · intro j n x hx
    simp only [slot,dite_eq_left hx]
    exact (e j n ⟨x,hx⟩).isLt
  · intro j n x hx y hy eq
    change x ∈ rowPart C (band C w M j) n at hx
    change y ∈ rowPart C (band C w M j) n at hy
    simp only [slot,dite_eq_left hx,dite_eq_left hy] at eq
    exact congrArg Subtype.val ((e j n).injective (Fin.ext eq))

def rowVertex {C : RowSystem} (p : Point C) : Row C p.val.1 := ⟨p.val.2,p.property⟩

@[simp] theorem tag_rowVertex {C : RowSystem} (p : Point C) : tag (rowVertex p) = p :=
  Subtype.ext rfl

variable {C : RowSystem} {w : Point C → ℝ≥0} {M : ℝ≥0}

/-- Positive weight points use valid paired labels, zero weight points
use one dummy label. No finite-to-one claim is made across rows. -/
noncomputable def BandPlan.label (P : BandPlan C w M) (p : Point C) : ℕ := by
  classical
  exact if 0 < w p then Nat.pair (P.bandOf p) (P.slot (P.bandOf p) p.val.1 (rowVertex p)) + 1 else 0

theorem BandPlan.slot_valid (P : BandPlan C w M) {p : Point C} (hp : 0 < w p) :
    P.slot (P.bandOf p) p.val.1 (rowVertex p) < P.L (P.bandOf p) :=
  P.slotBound _ _ _ (mem_rowPart.mpr (by simpa using P.bandProp p hp))

theorem BandPlan.label_inj_row (P : BandPlan C w M) (n : ℕ) :
    InjOn (fun x : Row C n => P.label (tag x)) {x | 0 < w (tag x)} := by
  classical
  intro x hx y hy he
  change 0 < w (tag x) at hx
  change 0 < w (tag y) at hy
  simp only [BandPlan.label,ite_eq_left hx,ite_eq_left hy,Nat.add_right_cancel_iff] at he
  have e : (P.bandOf (tag x),P.slot (P.bandOf (tag x)) n x) =
      (P.bandOf (tag y),P.slot (P.bandOf (tag y)) n y) :=
    Nat.pairEquiv.injective he
  have hj : P.bandOf (tag x) = P.bandOf (tag y) := congrArg Prod.fst e
  have hv : P.slot (P.bandOf (tag x)) n x = P.slot (P.bandOf (tag y)) n y := congrArg Prod.snd e
  have hxb : x ∈ rowPart C (band C w M (P.bandOf (tag x))) n :=
    mem_rowPart.mpr (P.bandProp (tag x) hx)
  have hyb : y ∈ rowPart C (band C w M (P.bandOf (tag x))) n := by
    rw [hj]
    exact mem_rowPart.mpr (P.bandProp (tag y) hy)
  apply P.slotInj _ n hxb hyb
  simpa only [← hj] using hv

/-- A positive weight on every natural, including unused label numbers.
Valid paired labels carry the upper endpoint of their band; unused
labels get harmless reciprocal weights. -/
noncomputable def tagWeight (M : ℝ≥0) (L : ℕ → ℕ) : ℕ → ℝ≥0
  | 0 => 1
  | k+1 => if (Nat.unpair k).2 < L (Nat.unpair k).1 then
      threshold M (Nat.unpair k).1 else threshold 1 (k+1)

theorem tagWeight_pos {M : ℝ≥0} (hM : 0 < M) (L : ℕ → ℕ) (i : ℕ) :
    0 < tagWeight M L i := by
  cases i with
  | zero => simp [tagWeight]
  | succ k =>
    change 0 < (if (Nat.unpair k).2 < L (Nat.unpair k).1 then threshold M (Nat.unpair k).1 else threshold 1 (k+1))
    split
    · exact threshold_pos hM _
    · exact threshold_pos (by norm_num : 0 < (1 : ℝ≥0)) _

theorem BandPlan.point_le_label (P : BandPlan C w M) (p : Point C) :
    w p ≤ tagWeight M P.L (P.label p) := by
  classical
  by_cases hp : 0 < w p
  · have hslot := P.slot_valid hp
    simp only [BandPlan.label,ite_eq_left hp,tagWeight,Nat.unpair_pair,ite_eq_left hslot]
    exact (P.bandProp p hp).2
  · have h0 : w p = 0 := le_antisymm (le_of_not_gt hp) zero_le
    simp [h0,tagWeight]

end Formalizations.MeetingMADAdditive