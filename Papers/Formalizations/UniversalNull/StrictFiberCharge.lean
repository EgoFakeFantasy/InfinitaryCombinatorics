import Formalizations.UniversalNull.ChargeIntegral
import Formalizations.UniversalNull.StateSupports
import InfinitaryCombinatorics.Forcing.Completion
import Mathlib.Analysis.SpecificLimits.Basic

/-! A strict probability on the completion of the surviving old classes. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.SamplerState
open InfinitaryCombinatorics.Forcing
open scoped ENNReal InfinitaryCombinatorics.Forcing

variable {A : Type*} [BooleanAlgebra A]

abbrev Survives (keep : A → Prop) := {a : A // keep a}

open Classical in
def classValue (keep : A → Prop) (a : A) : Completion (Survives keep) :=
  if h : keep a then cone ⟨a,h⟩ else ⊥

theorem class_cone {keep : A → Prop} (a : Survives keep) : classValue keep a.val = cone a := by
  simp [classValue,a.property]

theorem strict_quotient {p : A → ℝ≥0∞} (hp : Charge p) (keep : A → Prop)
    (kernel : ∀ a, keep a ↔ 0 < p a) :
    ∃ q : Completion (Survives keep) → ℝ≥0∞, Charge q ∧
      (∀ a, q (classValue keep a) = p a) ∧ ∀ x, x ≠ ⊥ → 0 < q x := by
  classical
  have mono : Monotone (classValue keep) := by
    intro a b h
    by_cases ha : keep a
    · have hb := (kernel b).mpr (((kernel a).mp ha).trans_le (hp.mono h))
      simp only [classValue,ha,hb,dite_true]
      exact cone_mono h
    simp [classValue,ha]
  have dis (a b) (d : Disjoint a b) : Disjoint (classValue keep a) (classValue keep b) := by
    by_cases ha : keep a
    · by_cases hb : keep b
      · rw [disjoint_iff]
        by_contra ne
        simp only [classValue,ha,hb,dite_true] at ne
        obtain ⟨z,za,zb⟩ := cone_compat.mp ne
        have eq : z.val = ⊥ := bot_unique (d za zb)
        have gt := (kernel _).mp z.property
        rw [eq,hp.1] at gt
        exact lt_irrefl _ gt
      simp [classValue,hb]
    simp [classValue,ha]
  have nz (a) (e : classValue keep a = ⊥) : p a = 0 := by
    by_contra h
    have ha := (kernel _).mpr (pos_iff_ne_zero.mpr h)
    exact cone_pos (⟨a,ha⟩ : Survives keep) (by simpa [classValue,ha] using e)
  obtain ⟨q,hq,eq⟩ := hp.descend _ mono dis nz
  refine ⟨q,hq,eq,fun x hx => ?_⟩
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := cone_dense.2 x hx
  have good := (kernel _).mp t.property
  rw [← eq,class_cone] at good
  exact good.trans_le (hq.mono ht)

theorem countable_weights (I : Type*) [Countable I] [Nonempty I] :
    ∃ w : I → ℝ≥0∞, (∀ i, 0 < w i) ∧ ∑' i, w i = 1 := by
  obtain ⟨v,hv,fin⟩ := ENNReal.exists_pos_sum_of_countable' (one_ne_zero) I
  have pos := (hv (Classical.arbitrary I)).trans_le (le_tsum v _)
  have ne := (fin.trans ENNReal.one_lt_top).ne
  refine ⟨fun i => v i * (∑' j, v j)⁻¹,fun i =>
    ENNReal.mul_pos_iff.mpr ⟨hv i,ENNReal.inv_pos.mpr ne⟩,?_⟩
  rw [ENNReal.tsum_mul_right,ENNReal.mul_inv_cancel pos.ne' ne]

theorem strict_mix {I : Type*} [Countable I] [Nonempty I]
    (p : I → A → ℝ≥0∞) (hp : ∀ i, Charge (p i))
    (keep : A → Prop) (hit : ∀ a, keep a ↔ ∃ i, 0 < p i a) :
    ∃ q : Completion (Survives keep) → ℝ≥0∞, Charge q ∧ ∀ x, x ≠ ⊥ → 0 < q x := by
  obtain ⟨w,hw,sum⟩ := countable_weights I
  obtain ⟨q,hq,_,pos⟩ := strict_quotient (mix w sum p hp) keep
    (fun a => (hit a).trans (mix_positive w hw p a).symm)
  exact ⟨q,hq,pos⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.SamplerState
