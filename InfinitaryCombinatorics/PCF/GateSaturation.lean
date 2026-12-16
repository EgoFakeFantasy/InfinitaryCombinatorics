import InfinitaryCombinatorics.PCF.EscapingOwners

/-!
# Uniform control of every row of a capped table
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {X I : Type u} {D : Ideal X} {Z : X → ℕ}
  {τ : Cardinal.{u}} {a : X → Cardinal.{u}}

/-- A fixed-row test and its diagonal version for every escaping choice
on every extension imply simultaneous tests all the way up to the cap. -/
theorem capped_saturation {P : ℕ → X → Prop}
    (h : ∀ n, D.Eventually (P n))
    (hs : ∀ V : Ideal X, V.IsUltrafilterDual → D.Le V → ∀ g, HeightDiverges V g →
      (V.Eventually fun x => g x ≤ Z x) → V.Eventually fun x => P (g x) x) :
    D.Eventually fun x => ∀ n ≤ Z x, P n x := by
  classical
  by_contra hn
  let B := {x | ¬ ∀ n ≤ Z x, P n x}
  obtain ⟨V,hv,hd,hb⟩ := (SetIdeal.positive_iff_ultra D B).mp hn
  have ht (x : X) (hx : x ∈ B) : ∃ n, n ≤ Z x ∧ ¬ P n x := by
    by_contra! h'
    exact hx h'
  choose! g hg using ht
  have hy : V.Eventually fun x => g x ≤ Z x ∧ ¬ P (g x) x :=
    V.eventually_mono hb hg
  have hm (m : ℕ) : D.Eventually fun x => ∀ r ≤ m, P r x := by
    induction m with
    | zero =>
      exact D.eventually_mono (h 0) fun x hx r hr =>
        (Nat.eq_zero_of_le_zero hr).symm ▸ hx
    | succ m ih =>
      apply D.eventually_mono (D.eventually_and ih (h (m+1)))
      intro x hx r hr
      rcases lt_or_eq_of_le hr with hl|rfl
      · exact hx.1 _ (Nat.le_of_lt_succ hl)
      exact hx.2
  have he : HeightDiverges V g := by
    intro m
    exact V.eventually_mono (V.eventually_and hy (show V.Eventually fun x => ∀ r ≤ m, P r x from hd _ (hm m)))
      fun _ hx => lt_of_not_ge fun h' => hx.1.2 (hx.2 _ h')
  exact hv.1.not_eventually_false (V.eventually_mono (V.eventually_and hy
    (hs V hv hd g he (V.eventually_mono hy fun _ h' => h'.1))) fun _ hp => hp.1.2 hp.2)

end InfinitaryCombinatorics.PCF
