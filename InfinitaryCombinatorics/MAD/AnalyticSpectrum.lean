import InfinitaryCombinatorics.MAD.AnalyticTraceAvoidance

/-!
# Analytic predecessors of a generated ideal

If the base embeds into every positive restriction, localizing the map
and then composing with that injection removes all the generators.
This works for any analytic source and preserves finite-to-one maps.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal MeasureTheory

variable {J K : SetIdeal ℕ} {C : ℕ → Set ℕ} {B : ℕ → ℕ → Set ℕ → Prop}
  {A : Set (Set ℕ)} {Z : Set ℕ} {f : ℕ → ℕ}

/-- Retain the original map on an embedded copy inside the prescribed
restriction. The embedding can depend on the map. -/
theorem ADMod.pull_analytic_map (ha : ADMod J A)
    (h : BlockPresentation J C B) (hj : Admissible J)
    (embed : ∀ Y, Positive J Y → ∃ e : ℕ ↪ ℕ, (∀ i, e i ∈ Y) ∧ KatetovMap J J e)
    (hz : Positive (generatedMod J A) Z) (an : AnalyticSet K.codes)
    (hf : KatetovMap K ((generatedMod J A).localize (· ∈ Z)) f) :
    ∃ e : ℕ ↪ ℕ, (∀ i, e i ∈ Z) ∧ KatetovMap K J (f ∘ e) := by
  obtain ⟨Y,sub,pos,loc⟩ := ha.localize_analytic_map h hj hz an hf
  obtain ⟨e,inside,pull⟩ := embed Y (fun hs => pos (le_generatedMod _ _ _ hs))
  refine ⟨e,fun i => sub (inside i),fun s hs => ?_⟩
  apply J.subset_small (pull ((f ⁻¹' s) ∩ Y) (loc s hs))
  exact fun i m => ⟨m,inside i⟩

/-- Both equivalences use the same restriction, which need only be
positive for the full generated ideal. -/
theorem ADMod.analytic_spectrum_local (ha : ADMod J A)
    (h : BlockPresentation J C B) (hj : Admissible J)
    (embed : ∀ Y, Positive J Y → ∃ e : ℕ ↪ ℕ, (∀ i, e i ∈ Y) ∧ KatetovMap J J e)
    (hz : Positive (generatedMod J A) Z) (an : AnalyticSet K.codes) :
    (Katetov K ((generatedMod J A).localize (· ∈ Z)) ↔ Katetov K J) ∧
    (KatetovBlass K ((generatedMod J A).localize (· ∈ Z)) ↔ KatetovBlass K J) := by
  have inc : KatetovBlass J ((generatedMod J A).localize (· ∈ Z)) :=
    ⟨id,fun _ m => m,fun s m => (generatedMod J A).subset_small (le_generatedMod J A _ m)
      (fun _ t => t.1)⟩
  refine ⟨⟨?_,fun red => red.trans inc.katetov⟩,⟨?_,fun red => red.trans inc⟩⟩
  · rintro ⟨g,m⟩
    obtain ⟨e,_,pull⟩ := ha.pull_analytic_map h hj embed hz an (f := g) m
    exact ⟨g ∘ e,pull⟩
  · rintro ⟨g,fin,m⟩
    obtain ⟨e,_,pull⟩ := ha.pull_analytic_map h hj embed hz an (f := g) m
    exact ⟨g ∘ e,fin.comp (fun _ hs => hs.preimage e.injective.injOn),pull⟩

theorem ADMod.analytic_spectrum (ha : ADMod J A)
    (h : BlockPresentation J C B) (hj : Admissible J)
    (embed : ∀ Y, Positive J Y → ∃ e : ℕ ↪ ℕ, (∀ i, e i ∈ Y) ∧ KatetovMap J J e)
    (proper : (generatedMod J A).IsProper) (an : AnalyticSet K.codes) :
    (Katetov K (generatedMod J A) ↔ Katetov K J) ∧
    (KatetovBlass K (generatedMod J A) ↔ KatetovBlass K J) := by
  have eq : (generatedMod J A).localize (· ∈ (univ : Set ℕ)) = generatedMod J A :=
    PcfProject.Ideal.localize_true _
  have res := ha.analytic_spectrum_local h hj embed (Z := univ) proper an
  rwa [eq] at res

end InfinitaryCombinatorics.MADTheory
