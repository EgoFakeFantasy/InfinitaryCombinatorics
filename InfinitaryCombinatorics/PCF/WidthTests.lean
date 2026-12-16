import InfinitaryCombinatorics.PCF.LowCutOuter

/-!
# Selecting each inner height separately, with variable finite width
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X : Type u} {J : Ideal I} {U : Ideal X} {E : Set I} {D : I → Ideal X}
  {π : X → I} {g : X → ℕ} {M : I → ℕ} {τ : Cardinal.{u}}
  {A : I × ℕ → Cardinal.{u}} {B : ℕ → X → Cardinal.{u}}
  {s : ∀ i r, Point (A (i,r)) → Section (B r)}

/-- hwidth is one finite bound *per outer site*. It does not give
a graph on those sites; even within a fibre the selector can vary. -/
theorem SplitLaw.width_test (w : SplitLaw J D E π)
    (hle : (J.fubini D).Le U) (hwidth : U.Eventually fun x => g x ≤ M (π x))
    {P : I → ℕ → X → Prop} (h : ∀ i ∈ E, ∀ r, (D i).Eventually (P i r)) :
    U.Eventually fun x => P (π x) (g x) x := by
  have ho (i) (hi : i ∈ E) (m : ℕ) : (D i).Eventually fun x => ∀ r ≤ m, P i r x := by
    induction m with
    | zero =>
      exact (D i).eventually_mono (h i hi 0) fun _ hx r hr =>
        (Nat.eq_zero_of_le_zero hr).symm ▸ hx
    | succ m ih =>
      apply (D i).eventually_mono ((D i).eventually_and ih (h i hi (m+1)))
      intro x hx r hr
      rcases lt_or_eq_of_le hr with hl|rfl
      · exact hx.1 _ (Nat.le_of_lt_succ hl)
      exact hx.2
  have hp : (J.fubini D).Eventually fun x => ∀ r ≤ M (π x), P (π x) r x := by
    apply J.eventually_mono w.large
    intro i hi
    apply (D i).eventually_mono ((D i).eventually_and (w.cells i hi) (ho i hi (M i)))
    intro x hx
    rw [hx.1]
    exact hx.2
  exact U.eventually_mono (U.eventually_and (hle _ hp) hwidth) fun _ h => h.1 _ h.2

theorem RowScale.sign_iff {a : X → Cardinal.{u}} {f : Point τ → Section a}
    (p : RowScale U f) (y z : Point τ) :
    U.Eventually fun x => (y < z ↔ f y x < f z x) := by
  rcases lt_trichotomy y z with h|h|h
  · exact U.eventually_mono (p.inc h) fun _ h' => iff_of_true h h'
  · subst z
    exact U.eventually_of_forall fun _ => iff_of_false (lt_irrefl _) (lt_irrefl _)
  exact U.eventually_mono (p.inc h) fun _ h' => iff_of_false (not_lt_of_ge h.le) (not_lt_of_ge h'.le)

end InfinitaryCombinatorics.PCF
