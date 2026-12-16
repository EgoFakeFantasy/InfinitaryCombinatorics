import InfinitaryCombinatorics.PCF.WidthOrder

/-!
# Cofinal image without selecting a representative in each fibre
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X : Type u} {J : Ideal I} {U : Ideal X} {E : Set I} {D : I → Ideal X}
  {π : X → I} {g : X → ℕ} {M : I → ℕ} {τ : Cardinal.{u}}
  {A : I × ℕ → Cardinal.{u}} {B : ℕ → X → Cardinal.{u}}
  {s : ∀ i r, Point (A (i,r)) → Section (B r)}

theorem SplitLaw.width_cofinal (w : SplitLaw J D E π)
    (hle : (J.fubini D).Le U) (hwidth : U.Eventually fun x => g x ≤ M (π x))
    (ha : ∀ p, (A p).IsRegular) (hb : ∀ r x, (B r x).IsRegular)
    (hs : ∀ i r, i ∈ E → RowScale (D i) (s i r))
    (z : Section (fun x => B (g x) x)) :
    ∃ y : Section A, U.Eventually fun x => z x < widthImage π g s y x := by
  classical
  let piece (r : ℕ) : Section (B r) := fun x =>
    if h : g x = r then h ▸ z x else Classical.choice (point_nonempty (hb r x))
  have h (i r) : ∃ y : Point (A (i,r)), i ∈ E →
      (D i).Eventually fun x => piece r x < s i r y x := by
    by_cases hi : i ∈ E
    · obtain ⟨y,hy⟩ := (hs i r hi).cofinal (piece r)
      exact ⟨y,fun _ => hy⟩
    exact ⟨Classical.choice (point_nonempty (ha _)),fun he => (hi he).elim⟩
  choose y hy using h
  have ht := w.width_test hle hwidth
    (P := fun i r x => piece r x < s i r (y i r) x) (fun i hi r => hy i r hi)
  refine ⟨fun p => y p.1 p.2,U.eventually_mono ht ?_⟩
  intro x hx
  simpa only [piece,dif_pos rfl,widthImage] using hx

end InfinitaryCombinatorics.PCF
