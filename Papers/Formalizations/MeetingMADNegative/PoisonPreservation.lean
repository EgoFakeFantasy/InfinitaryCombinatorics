import Formalizations.MeetingMADNegative.Budget
import Mathlib.Data.Set.Finite.Basic

/-!
# The actual finite-slalom preservation receiver

This file pays the combinatorial and summability implication of the
permanent menu poison. Forcing localization and the construction of the
poison poset are clearly named hypotheses; the theorem itself concerns
actual packets, actual target sets and a fixed weighted source.
-/
namespace Formalizations.MeetingMADNegative

open scoped ENNReal

/-- Menus on the finite source coordinates are obtained from literal target
menus by pulling each finite set back on the row. -/
noncomputable def pullMenu {k : ℕ → ℕ} (f : (Σ n, Fin (k n)) → ℕ)
    (n : ℕ) (M : Finset (Finset ℕ)) : Finset (Finset (Fin (k n))) := by
  classical
  exact M.image (fun B => Finset.univ.filter (fun i => f ⟨n,i⟩ ∈ B))

theorem pullMenu_card_le {k : ℕ → ℕ} (f : (Σ n, Fin (k n)) → ℕ)
    (n : ℕ) (M : Finset (Finset ℕ)) :
    (pullMenu f n M).card ≤ M.card := by
  classical
  unfold pullMenu
  exact Finset.card_image_le

/-- A captured actual target intersection captures the actual preimage row. -/
theorem hits_mem_pullMenu {k : ℕ → ℕ} (f : (Σ n, Fin (k n)) → ℕ)
    (X : Set ℕ) (n : ℕ) (M : Finset (Finset ℕ))
    (B : Finset ℕ) (hB : B ∈ M)
    (hexact : ∀ i : Fin (k n), f ⟨n,i⟩ ∈ X ↔ f ⟨n,i⟩ ∈ B) :
    hitIndices f X n ∈ pullMenu f n M := by
  classical
  unfold pullMenu
  apply Finset.mem_image.mpr
  refine ⟨B,hB,?_⟩
  ext i
  simpa using (hexact i).symm

/-- Literal poison: every ground-width menu has one old actor which hits
every later high member in a target point above its level. -/
def PacketPoison {k : ℕ → ℕ} (E : Set (Set ℕ))
    (f : (Σ n, Fin (k n)) → ℕ) (h : ℕ → ℕ) : Prop :=
  ∀ M : (n : ℕ) → Finset (Finset (Fin (k n))), (∀ n, (M n).card ≤ h n) →
    ∃ a ∈ E, ∃ N : ℕ, ∀ n ≥ N, ∀ B ∈ M n, h n < B.card →
      ∃ i ∈ B, n < f ⟨n,i⟩ ∧ f ⟨n,i⟩ ∈ a

/-- The tail-localization hypothesis is an eventual capture of the ACTUAL
source row intersection, with the same prescribed finite width. -/
def LocalizedHits {k : ℕ → ℕ} (f : (Σ n, Fin (k n)) → ℕ)
    (X : Set ℕ) (h : ℕ → ℕ) : Prop :=
  ∃ M : (n : ℕ) → Finset (Finset (Fin (k n))),
    (∀ n, (M n).card ≤ h n) ∧ ∃ N : ℕ, ∀ n ≥ N, hitIndices f X n ∈ M n

/-- No new almost-disjoint actor can have high captured row intersections
infinitely often: the one old poison actor has bounded physical intersection. -/
theorem eventual_hits_le_of_poison {k : ℕ → ℕ} (E : Set (Set ℕ))
    (f : (Σ n, Fin (k n)) → ℕ) (X : Set ℕ) (h : ℕ → ℕ)
    (hp : PacketPoison E f h) (hl : LocalizedHits f X h)
    (hAD : ∀ a ∈ E, (X ∩ a).Finite) :
    ∃ N : ℕ, ∀ n ≥ N, (hitIndices f X n).card ≤ h n := by
  obtain ⟨M, hM, N₀, hc⟩ := hl
  obtain ⟨a,ha,N₁,hp'⟩ := hp M hM
  obtain ⟨K,hK⟩ := (hAD a ha).bddAbove
  refine ⟨max K (max N₀ N₁),?_⟩
  intro n hn
  have h0 : N₀ ≤ n := (le_max_left N₀ N₁).trans ((le_max_right K _).trans hn)
  have h1 : N₁ ≤ n := (le_max_right N₀ N₁).trans ((le_max_right K _).trans hn)
  have hk : K ≤ n := (le_max_left K _).trans hn
  by_contra! hh
  obtain ⟨i,hi,hni,hia⟩ := hp' n h1 _ (hc n h0) hh
  have hiX : f ⟨n,i⟩ ∈ X := (mem_hitIndices f X n i).mp hi
  exact (not_lt_of_ge ((hK ⟨hiX,hia⟩).trans hk)) hni

/-- The budgeted poison and actual tail capture give finite weighted preimage
for every old-family-orthogonal target set. -/
theorem finite_preimageCost_of_poison {k : ℕ → ℕ} (E : Set (Set ℕ))
    (v : (Σ n, Fin (k n)) → ℝ≥0∞) (f : (Σ n, Fin (k n)) → ℕ)
    (X : Set ℕ) (m : ℕ → ℝ≥0∞) (h : ℕ → ℕ)
    (hm : ∀ n, m n < ∞) (hv : ∀ n i, v ⟨n,i⟩ ≤ m n)
    (hh : (∑' n, (h n : ℝ≥0∞) * m n) < ∞)
    (hp : PacketPoison E f h) (hl : LocalizedHits f X h)
    (hAD : ∀ a ∈ E, (X ∩ a).Finite) :
    preimageCost v f X < ∞ := by
  obtain ⟨N,hN⟩ := eventual_hits_le_of_poison E f X h hp hl hAD
  exact finite_preimageCost_of_eventual_hits v f X m h hm hv hh N hN

/-- The weighted conclusion for all final actors, making the old-actor
budget and the new-actor localization hypotheses explicit. -/
theorem final_actor_preimageCost {k : ℕ → ℕ} (E A : Set (Set ℕ))
    (v : (Σ n, Fin (k n)) → ℝ≥0∞) (f : (Σ n, Fin (k n)) → ℕ)
    (m : ℕ → ℝ≥0∞) (r h : ℕ → ℕ)
    (hm : ∀ n, m n < ∞) (hv : ∀ n i, v ⟨n,i⟩ ≤ m n)
    (hr : (∑' n, (r n : ℝ≥0∞) * m n) < ∞)
    (hh : (∑' n, (h n : ℝ≥0∞) * m n) < ∞)
    (hEA : E ⊆ A)
    (hAD : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a ∩ b).Finite)
    (hOld : ∀ a ∈ E, ∃ N : ℕ, ∀ n ≥ N, (hitIndices f a n).card ≤ r n)
    (hp : PacketPoison E f h)
    (hLoc : ∀ a ∈ A, a ∉ E → LocalizedHits f a h) :
    ∀ a ∈ A, preimageCost v f a < ∞ := by
  classical
  intro a ha
  by_cases he : a ∈ E
  · obtain ⟨N,hN⟩ := hOld a he
    exact finite_preimageCost_of_eventual_hits v f a m r hm hv hr N hN
  · apply finite_preimageCost_of_poison E v f a m h hm hv hh hp (hLoc a ha he)
    intro b hb
    exact hAD a ha b (hEA hb) (fun eq => he (eq.symm ▸ hb))

#print axioms hits_mem_pullMenu
#print axioms eventual_hits_le_of_poison
#print axioms finite_preimageCost_of_poison
#print axioms final_actor_preimageCost

end Formalizations.MeetingMADNegative
