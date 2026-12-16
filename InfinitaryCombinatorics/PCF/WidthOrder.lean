import InfinitaryCombinatorics.PCF.WidthTests

/-!
# Preservation and reflection of the strict order on varying cells
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X : Type u} {J : Ideal I} {U : Ideal X} {E : Set I} {D : I → Ideal X}
  {π : X → I} {g : X → ℕ} {M : I → ℕ} {τ : Cardinal.{u}}
  {A : I × ℕ → Cardinal.{u}} {B : ℕ → X → Cardinal.{u}}
  {s : ∀ i r, Point (A (i,r)) → Section (B r)}

def widthImage (π : X → I) (g : X → ℕ)
    (s : ∀ i r, Point (A (i,r)) → Section (B r)) (y : Section A) :
    Section (fun x => B (g x) x) :=
  fun x => s (π x) (g x) (y (π x,g x)) x

theorem SplitLaw.width_strict (w : SplitLaw J D E π)
    (hle : (J.fubini D).Le U) (hwidth : U.Eventually fun x => g x ≤ M (π x))
    (hs : ∀ i r, i ∈ E → RowScale (D i) (s i r)) (y z : Section A) :
    ((U.pushforward fun x => (π x,g x)).Eventually fun p => y p < z p) ↔
      U.Eventually fun x => widthImage π g s y x < widthImage π g s z x := by
  have hp := w.width_test hle hwidth
    (P := fun i r x => y (i,r) < z (i,r) ↔ s i r (y (i,r)) x < s i r (z (i,r)) x)
    (fun i hi r => (hs i r hi).sign_iff _ _)
  exact ⟨fun h => U.eventually_mono (U.eventually_and hp h) fun _ h => h.1.mp h.2,
    fun h => U.eventually_mono (U.eventually_and hp h) fun _ h => h.1.mpr h.2⟩

end InfinitaryCombinatorics.PCF
