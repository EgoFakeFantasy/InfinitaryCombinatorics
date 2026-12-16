import InfinitaryCombinatorics.PCF.WidthCofinal

/-!
# Variable finite selectors over arbitrary proper extensions
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X : Type u} {J : Ideal I} {U : Ideal X} {E : Set I} {D : I → Ideal X}
  {π : X → I} {g : X → ℕ} {M : I → ℕ} {τ : Cardinal.{u}}
  {A : I × ℕ → Cardinal.{u}} {B : ℕ → X → Cardinal.{u}}
  {s : ∀ i r, Point (A (i,r)) → Section (B r)}

/-- The extension itself need not be a Fubini law. The comparison
uses the exact pushforward of U on pairs, not a second choice of U. -/
theorem SplitLaw.width_tcf (w : SplitLaw J D E π)
    (hu : U.IsProper) (hle : (J.fubini D).Le U)
    (hwidth : U.Eventually fun x => g x ≤ M (π x))
    (ha : ∀ p, (A p).IsRegular) (hb : ∀ r x, (B r x).IsRegular)
    (ht : ∀ i ∈ E, ∀ r, HasTrueCofinality (frame (B r) (D i)) (length (A (i,r)))) :
    HasTrueCofinality (frame A (U.pushforward fun x => (π x,g x))) (length τ) ↔
      HasTrueCofinality (frame (fun x => B (g x) x) U) (length τ) := by
  classical
  have h (i r) : ∃ s : Point (A (i,r)) → Section (B r), i ∈ E → RowScale (D i) s := by
    by_cases hi : i ∈ E
    · obtain ⟨s,hs⟩ := row_scale_exists (hb r) (w.inner i hi) (ht _ hi r)
      exact ⟨s,fun _ => hs⟩
    exact ⟨fun _ x => Classical.choice (point_nonempty (hb r x)),fun he => (hi he).elim⟩
  choose s hs using h
  have hx : SplitOrder (U.pushforward fun x => (π x,g x)) U A
      (fun x => B (g x) x) (widthImage π g s) :=
    ⟨w.width_strict hle hwidth hs,w.width_cofinal hle hwidth ha hb hs⟩
  exact hx.tcf (hu.pushforward _) hu ha (fun x => hb (g x) x)

end InfinitaryCombinatorics.PCF
