import InfinitaryCombinatorics.Invariants.MAD
import InfinitaryCombinatorics.Invariants.Splitting
import Mathlib.SetTheory.Cardinal.Continuum

namespace InfinitaryCombinatorics.Invariants
open Set Cardinal MADTheory
universe u

/-- Minimum size of a witness. Every use of attainment requires existence. -/
noncomputable def minimumSize {X : Type u} (P : Set X → Prop) : Cardinal.{u} :=
  sInf {κ | ∃ s, P s ∧ #s = κ}

theorem minimumSize_le {X : Type u} {P : Set X → Prop} {s} (hs : P s) :
    minimumSize P ≤ #s := csInf_le' ⟨s, hs, rfl⟩

theorem minimumSize_attained {X : Type u} {P : Set X → Prop} (h : ∃ s, P s) :
    ∃ s, P s ∧ #s = minimumSize P := by
  obtain ⟨s, hs⟩ := h
  exact csInf_mem (show {κ | ∃ t, P t ∧ #t = κ}.Nonempty from ⟨#s,s,hs,rfl⟩)

theorem EventuallyLE.trans {f g h : ℕ → ℕ} (hfg : EventuallyLE f g) (hgh : EventuallyLE g h) :
    EventuallyLE f h := by
  obtain ⟨m,hm⟩ := hfg
  obtain ⟨n,hn⟩ := hgh
  exact ⟨max m n, fun k hk => (hm k (le_max_left _ _ |>.trans hk)).trans
    (hn k (le_max_right _ _ |>.trans hk))⟩

def Dominating (D : Set (ℕ → ℕ)) : Prop := ∀ g, ∃ f ∈ D, EventuallyLE g f
noncomputable def dominatingNumber : Cardinal := minimumSize Dominating

theorem dominating_univ : Dominating univ :=
  fun g => ⟨g, mem_univ _, 0, fun _ _ => le_rfl⟩

theorem exists_minimum_dominating : ∃ D, Dominating D ∧ #D = dominatingNumber :=
  minimumSize_attained ⟨_, dominating_univ⟩

theorem bounding_le_dominating : boundingNumber ≤ dominatingNumber := by
  obtain ⟨D, hD, he⟩ := exists_minimum_dominating
  rw [← he]
  apply csInf_le'
  refine ⟨D, ?_, rfl⟩
  rintro ⟨g, hg⟩
  obtain ⟨f,hf,h⟩ := hD (fun n => g n + 1)
  obtain ⟨n,hn⟩ := h.trans (hg f hf)
  exact Nat.not_succ_le_self _ (hn n le_rfl)

theorem dominating_le_continuum : dominatingNumber ≤ 𝔠 := by
  have h := minimumSize_le dominating_univ
  simpa only [mk_univ, mk_arrow, lift_id, mk_nat, aleph0_power_aleph0, dominatingNumber] using h

theorem small_not_dominating {D : Set (ℕ → ℕ)} (h : #D < dominatingNumber) :
    ∃ g, ∀ f ∈ D, ¬ EventuallyLE g f := by
  by_contra! hn
  exact h.not_ge (minimumSize_le (show Dominating D from hn))

def Unreaped (A : Set (Set ℕ)) : Prop :=
  (∀ a ∈ A, a.Infinite) ∧ ∀ s, ∃ a ∈ A, ¬ R0.Splits s a

noncomputable def reapingNumber : Cardinal := minimumSize Unreaped

theorem all_infinite_unreaped : Unreaped {s : Set ℕ | s.Infinite} := by
  refine ⟨fun _ h => h, fun s => ?_⟩
  by_cases h : s.Infinite
  · exact ⟨s, h, fun hs => hs.2 (by simp)⟩
  · exact ⟨univ, infinite_univ, fun hs => hs.1 (by simpa using not_infinite.mp h)⟩

theorem exists_minimum_unreaped : ∃ A, Unreaped A ∧ #A = reapingNumber :=
  minimumSize_attained ⟨_, all_infinite_unreaped⟩

theorem reaping_le_continuum : reapingNumber ≤ 𝔠 := by
  have h := (minimumSize_le all_infinite_unreaped).trans (Cardinal.mk_set_le _)
  simpa only [mk_set, mk_nat, two_power_aleph0, reapingNumber] using h

theorem aleph0_lt_reaping : ℵ₀ < reapingNumber := by
  obtain ⟨A, hA, he⟩ := exists_minimum_unreaped
  rw [← he]
  by_contra h
  have hc := le_aleph0_iff_set_countable.mp (le_of_not_gt h)
  obtain ⟨a,ha,_⟩ := hA.2 ∅
  obtain ⟨f,hf⟩ := hc.exists_eq_range ⟨a,ha⟩
  obtain ⟨s,hs⟩ := exists_simultaneous_splitter f (fun n => hA.1 _ (by rw [hf]; exact mem_range_self n))
  obtain ⟨b,hb,hn⟩ := hA.2 s
  rw [hf] at hb
  obtain ⟨n,rfl⟩ := hb
  exact hn (hs n)

theorem almostDisjointness_bounds :
    ℵ₁ ≤ boundingNumber ∧ boundingNumber ≤ almostDisjointnessNumber ∧
      almostDisjointnessNumber ≤ 𝔠 := by
  obtain ⟨M, _, hm⟩ := exists_minimum_mad_nat
  exact ⟨aleph_one_le_iff.mpr aleph0_lt_boundingNumber, boundingNumber_le_almostDisjointnessNumber,
    hm ▸ (by simpa only [mk_set, mk_nat, two_power_aleph0] using Cardinal.mk_set_le M)⟩

end InfinitaryCombinatorics.Invariants
