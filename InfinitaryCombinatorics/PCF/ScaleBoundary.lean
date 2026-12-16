import InfinitaryCombinatorics.PCF.OrderedIntervalScale

/-!
# The first term not strictly below an ordinal endpoint
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I X : Type u} {J : Ideal I} {D : I → Ideal X} {E : Set I} {π : X → I}
  {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {s : ∀ i, Point (a i) → Section b} {τ ν χ : Cardinal.{u}}
  {f : Point τ → Section a} {α : Point τ} {z : Section a} {g : X → Ordinal.{u}}

/-- A genuine boundary in a given strict scale. The law may have
incomparabilities; failure of strict domination is the right test. -/
theorem RowScale.first_failure {L : Ideal X} {u : Point ν → Section b}
    (p : RowScale L u) (hl : L.IsProper) {t : Point ν}
    (ht : L.Eventually fun x => g x ≤ ordinalRows u t x) :
    ∃ w, ∀ y, y < w ↔ LtMod L (ordinalRows u y) g := by
  classical
  let A := {y | ¬ LtMod L (ordinalRows u y) g}
  have hA : t ∈ A := fun h => hl.not_eventually_false
    (L.eventually_mono (L.eventually_and ht h) fun _ h' => h'.2.not_ge h'.1)
  obtain ⟨w,hw,hm⟩ := wellFounded_lt.has_min A ⟨t,hA⟩
  refine ⟨w,fun y => ⟨fun hy => Classical.byContradiction fun h => hm _ h hy,?_⟩⟩
  intro h
  rcases lt_trichotomy y w with h'|rfl|h'
  · exact h'
  · exact (hw h).elim
  exact (hw ((p.ord_inc h').trans h)).elim

theorem RowScale.index_lt {L : Ideal X} {u : Point ν → Section b}
    (p : RowScale L u) (hl : L.IsProper) {y t : Point ν}
    (h : LtMod L (ordinalRows u y) (ordinalRows u t)) : y < t := by
  rcases lt_trichotomy y t with h'|rfl|h'
  · exact h'
  · exact (hl.not_eventually_false (L.eventually_mono h fun _ h => lt_irrefl _ h)).elim
  exact (hl.not_eventually_false (L.eventually_mono (h.trans (p.ord_inc h'))
    fun _ h => lt_irrefl _ h)).elim

end InfinitaryCombinatorics.PCF
