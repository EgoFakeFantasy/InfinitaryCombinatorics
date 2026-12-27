import Formalizations.MeetingMADNegative.PoisonPreservation
import Mathlib.Tactic

/-!
# Name-specific budgeted poison preservation

The actual theorem uses a different summable old cost bound for each
ground-model menu; the later tail only supplies a captured intersection.
There is no illicit quantification over new menus in the ground model.
-/
namespace Formalizations.MeetingMADNegative
open scoped ENNReal BigOperators

/-- A single actual menu family, its old actor, its summable menu-specific
threshold, and its permanent high-membership receipt. -/
def MenuPoisonReceipt {k : ℕ → ℕ} (E : Set (Set ℕ))
    (f : (Σ n, Fin (k n)) → ℕ) (h : ℕ → ℕ)
    (m : ℕ → ℝ≥0∞) (M : ∀ n, Finset (Finset (Fin (k n)))) : Prop :=
  ∃ a ∈ E, ∃ r : ℕ → ℕ, (∑' n, (r n : ℝ≥0∞)*m n) < ∞ ∧
    ∃ N : ℕ, ∀ n ≥ N, ∀ B ∈ M n, r n+h n < B.card →
      ∃ i ∈ B, n < f ⟨n,i⟩ ∧ f ⟨n,i⟩ ∈ a

/-- Literal captured row intersection plus a name-specific poison receipt
gives a finite weighted preimage. This is the exact preservation step
used for arbitrary later AD actors. -/
theorem finite_preimageCost_of_menu_receipt {k : ℕ → ℕ}
    (E : Set (Set ℕ)) (v : (Σ n, Fin (k n)) → ℝ≥0∞)
    (f : (Σ n, Fin (k n)) → ℕ) (X : Set ℕ)
    (h : ℕ → ℕ) (m : ℕ → ℝ≥0∞)
    (M : ∀ n, Finset (Finset (Fin (k n))))
    (hm : ∀ n, m n < ∞) (hv : ∀ n i, v ⟨n,i⟩ ≤ m n)
    (hh : (∑' n, (h n : ℝ≥0∞)*m n) < ∞)
    (receipt : MenuPoisonReceipt E f h m M)
    (capture : ∃ N : ℕ, ∀ n ≥ N, hitIndices f X n ∈ M n)
    (hAD : ∀ a ∈ E, (X∩a).Finite) :
    preimageCost v f X < ∞ := by
  obtain ⟨a,ha,r,hr,N,hM⟩ := receipt
  obtain ⟨N',hcap⟩ := capture
  obtain ⟨K,hK⟩ := (hAD a ha).bddAbove
  let W := max (max N N') K
  have hsum : (∑' n, ((r n+h n : ℕ) : ℝ≥0∞)*m n) < ∞ :=
    anchor_budget_add m r h (fun n => r n+h n) hr hh (fun n => le_rfl)
  apply finite_preimageCost_of_eventual_hits v f X m (fun n => r n+h n)
    hm hv hsum W
  intro n hn
  by_contra! hhigh
  have hN : N ≤ n := (le_max_left N N').trans ((le_max_left _ K).trans hn)
  have hN' : N' ≤ n := (le_max_right N N').trans ((le_max_left _ K).trans hn)
  have hKn : K ≤ n := (le_max_right (max N N') K).trans hn
  obtain ⟨i,hi,hni,hia⟩ := hM n hN _ (hcap n hN') hhigh
  have hx : f ⟨n,i⟩ ∈ X := (mem_hitIndices f X n i).mp hi
  exact (not_lt_of_ge ((hK ⟨hx,hia⟩).trans hKn)) hni

/-- Every final actor has summable preimage, using its own old or new
receipt. No common budget for all actors is assumed. -/
theorem final_actors_menu_receipts {k : ℕ → ℕ}
    (E A : Set (Set ℕ)) (v : (Σ n, Fin (k n)) → ℝ≥0∞)
    (f : (Σ n, Fin (k n)) → ℕ)
    (h : ℕ → ℕ) (m : ℕ → ℝ≥0∞)
    (hm : ∀ n, m n < ∞) (hv : ∀ n i, v ⟨n,i⟩ ≤ m n)
    (hh : (∑' n, (h n : ℝ≥0∞)*m n) < ∞)
    (hEA : E ⊆ A)
    (hAD : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a∩b).Finite)
    (old : ∀ a ∈ E, ∃ r : ℕ → ℕ, (∑' n, (r n : ℝ≥0∞)*m n) < ∞ ∧
      ∃ N : ℕ, ∀ n ≥ N, (hitIndices f a n).card ≤ r n)
    (new : ∀ a ∈ A, a ∉ E →
      ∃ M : ∀ n, Finset (Finset (Fin (k n))),
        MenuPoisonReceipt E f h m M ∧
        ∃ N : ℕ, ∀ n ≥ N, hitIndices f a n ∈ M n) :
    ∀ a ∈ A, preimageCost v f a < ∞ := by
  intro a ha
  by_cases hE : a ∈ E
  · obtain ⟨r,hr,N,hN⟩ := old a hE
    exact finite_preimageCost_of_eventual_hits v f a m r hm hv hr N hN
  · obtain ⟨M,hM,hcap⟩ := new a ha hE
    apply finite_preimageCost_of_menu_receipt E v f a h m M hm hv hh hM hcap
    intro b hb
    exact hAD a ha b (hEA hb) (fun eq => hE (eq.symm ▸ hb))

theorem preimageCost_mono {k : ℕ → ℕ}
    (v : (Σ n, Fin (k n)) → ℝ≥0∞) (f : (Σ n, Fin (k n)) → ℕ)
    {X Y : Set ℕ} (sub : X ⊆ Y) :
    preimageCost v f X ≤ preimageCost v f Y := by
  classical
  unfold preimageCost
  apply tsum_le_tsum
  intro x
  by_cases hx : f x ∈ X
  · simp [hx,sub hx]
  · simp [hx]

theorem preimageCost_union_le {k : ℕ → ℕ}
    (v : (Σ n, Fin (k n)) → ℝ≥0∞) (f : (Σ n, Fin (k n)) → ℕ)
    (X Y : Set ℕ) :
    preimageCost v f (X∪Y) ≤ preimageCost v f X + preimageCost v f Y := by
  classical
  unfold preimageCost
  rw [← tsum_add]
  apply tsum_le_tsum
  intro x
  by_cases hx : f x ∈ X <;> by_cases hy : f x ∈ Y <;> simp [hx,hy]

theorem finite_preimageCost_sUnion {k : ℕ → ℕ}
    (v : (Σ n, Fin (k n)) → ℝ≥0∞) (f : (Σ n, Fin (k n)) → ℕ)
    (A : Set (Set ℕ)) (hA : A.Finite)
    (h : ∀ a ∈ A, preimageCost v f a < ∞) :
    preimageCost v f (⋃₀ A) < ∞ := by
  classical
  induction A,hA using Set.Finite.induction_on with
  | empty => simp [preimageCost]
  | @insert a B ha hB ih =>
      rw [Set.sUnion_insert]
      exact (preimageCost_union_le v f a (⋃₀ B)).trans_lt
        (ENNReal.add_lt_top.mpr ⟨h a (Set.mem_insert _ _),
          ih (fun b hb => h b (Set.mem_insert_of_mem _ hb))⟩)

/-- Finite singletons are handled explicitly; actor containment alone
would not pay the finite part of the generated ideal. -/
theorem finite_preimageCost_of_finite {k : ℕ → ℕ}
    (v : (Σ n, Fin (k n)) → ℝ≥0∞) (f : (Σ n, Fin (k n)) → ℕ)
    (X : Set ℕ) (hX : X.Finite)
    (single : ∀ x : ℕ, preimageCost v f {x} < ∞) :
    preimageCost v f X < ∞ := by
  classical
  induction X,hX using Set.Finite.induction_on with
  | empty => simp [preimageCost]
  | @insert a B ha hB ih =>
      have he : insert a B = {a} ∪ B := by ext x; simp
      rw [he]
      exact (preimageCost_union_le v f {a} B).trans_lt
        (ENNReal.add_lt_top.mpr ⟨single a,ih⟩)

/-- Every member of the literal ideal generated by the final AD family
and finite sets has finite weighted preimage under one fixed map. -/
theorem generated_ideal_preimageCost {k : ℕ → ℕ}
    (v : (Σ n, Fin (k n)) → ℝ≥0∞) (f : (Σ n, Fin (k n)) → ℕ)
    (A : Set (Set ℕ))
    (actors : ∀ a ∈ A, preimageCost v f a < ∞)
    (single : ∀ x : ℕ, preimageCost v f {x} < ∞)
    (X : Set ℕ) (F : Set (Set ℕ)) (hF : F.Finite) (sub : F ⊆ A)
    (hX : (X \ ⋃₀ F).Finite) :
    preimageCost v f X < ∞ := by
  have hsmall := finite_preimageCost_of_finite v f (X \ ⋃₀ F) hX single
  have hcover := finite_preimageCost_sUnion v f F hF (fun a ha => actors a (sub ha))
  have hs : X ⊆ (X \ ⋃₀ F) ∪ ⋃₀ F := by intro x hx; by_cases h : x ∈ ⋃₀ F <;> simp [hx,h]
  exact (preimageCost_mono v f hs).trans_lt
    ((preimageCost_union_le v f (X \ ⋃₀ F) (⋃₀ F)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hsmall,hcover⟩))

#print axioms finite_preimageCost_of_menu_receipt
#print axioms final_actors_menu_receipts
#print axioms generated_ideal_preimageCost

end Formalizations.MeetingMADNegative
