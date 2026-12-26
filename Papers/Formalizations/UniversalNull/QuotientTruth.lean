import Formalizations.UniversalNull.StrictFiberCharge

/-! Positivity on the old quotient conditions, tested by refinements.
No countably complete ultrafilter is required. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.SamplerState
open scoped ENNReal
variable {A B I : Type*} [BooleanAlgebra A] [CompleteBooleanAlgebra B]

def localTruth (P : Point B → Prop) : Prop :=
  ∀ b : B, b ≠ ⊥ → ∃ c, c ≠ ⊥ ∧ c ≤ b ∧ ∀ x : Point B, x c → P x

theorem point_mono (x : Point B) {a b : B} (h : a ≤ b) (v : x a) : x b := by
  have le : x a ≤ x b := inf_eq_left.mp (by rw [← map_inf,inf_eq_left.mpr h])
  exact le v

theorem local_join (f : I → B) :
    localTruth (fun x => x (⨆ i, f i) ↔ ∃ i, x (f i)) := by
  intro b hb
  by_cases h : Disjoint b (⨆ i, f i)
  · refine ⟨b,hb,le_rfl,fun x hx => ?_⟩
    have no : ¬ x (⨆ i, f i) := by
      intro k
      have z : x (b ⊓ ⨆ i, f i) := by rw [map_inf]; exact ⟨hx,k⟩
      rw [disjoint_iff.mp h,map_bot] at z
      exact z
    exact ⟨fun a => (no a).elim,by rintro ⟨i,hi⟩; exact point_mono x (le_iSup f i) hi⟩
  rw [disjoint_iSup_iff] at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  refine ⟨b ⊓ f i,fun e => hi (disjoint_iff.mpr e),inf_le_left,fun x hx => ?_⟩
  have yes := point_mono x inf_le_right hx
  exact iff_of_true (point_mono x (le_iSup f i) yes) ⟨i,yes⟩

open Classical in
def bitCharge (x : Point A) (a : A) : ℝ≥0∞ := if x a then 1 else 0

theorem bit_charge (x : Point A) : Charge (bitCharge x) := by
  classical
  refine ⟨by simp [bitCharge],by simp [bitCharge],fun a b d => ?_⟩
  have no : ¬(x a ∧ x b) := by simpa using congrArg x d
  by_cases h : x a
  · have k : ¬x b := fun hb => no ⟨h,hb⟩
    simp [bitCharge,h,k]
  by_cases k : x b <;> simp [bitCharge,h,k]

theorem mixed_truth [Countable I] [Nonempty I] (f : I → BoundedLatticeHom A B)
    (proj : A → B) (support : ∀ a, (⨆ i, f i a) = proj a) :
    ∃ p : Point B → A → ℝ≥0∞, (∀ x, Charge (p x)) ∧
      ∀ a, localTruth (fun x => x (proj a) ↔ 0 < p x a) := by
  obtain ⟨w,hw,sum⟩ := countable_weights I
  let v (x : Point B) (i : I) := bitCharge (x.comp (f i))
  refine ⟨fun x a => ∑' i, w i * v x i a, fun x => mix w sum (v x) (fun _ => bit_charge _),?_⟩
  intro a b hb
  obtain ⟨c,hc,le,all⟩ := local_join (fun i => f i a) b hb
  refine ⟨c,hc,le,fun x hx => ?_⟩
  change x (proj a) ↔ 0 < ∑' i, w i * v x i a
  rw [← support a,mix_positive w hw (v x) a]
  refine (all x hx).trans ?_
  apply exists_congr
  intro i
  by_cases h : x (f i a) <;> simp [v,bitCharge,h]

variable {G : Type*} [Group G] [Countable G]

theorem double_mix (s : BoundedLatticeHom A B) (α : G → A ≃o A)
    (β : G → B ≃o B) (proj : A → B)
    (support : ∀ a, (⨆ h, β h (⨆ g, s (α g a))) = proj a) :
    ∃ p : Point B → A → ℝ≥0∞, (∀ x, Charge (p x)) ∧
      ∀ a, localTruth (fun x => x (proj a) ↔ 0 < p x a) := by
  let f : G × G → BoundedLatticeHom A B := fun i =>
    (BoundedLatticeHom.ofClass (β i.1)).comp (s.comp (.ofClass (α i.2)))
  apply mixed_truth f proj
  intro a
  rw [← support a,iSup_prod]
  simp only [map_iSup]
  rfl

end InfinitaryCombinatorics.Formalizations.UniversalNull.SamplerState
