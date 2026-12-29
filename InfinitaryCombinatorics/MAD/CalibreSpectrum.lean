import InfinitaryCombinatorics.MAD.CalibreLocalization
import InfinitaryCombinatorics.MAD.BlockPresentation

/-!
# Lower spectra from local reductions

An individual reduction can be tested on a dense collection of positive
subdomains. To pass from these subdomains to the lower spectrum of the
base, it suffices that every positive restriction reduces back to the
base by a finite-to-one map.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Invariants MeasureTheory Cardinal

variable {J : SetIdeal ℕ} {A : Set (Set ℕ)} {Z : Set ℕ}
  {Y : Type} {K : SetIdeal Y} {g : ℕ → Y}

private theorem map_iff_dense_restrictions
    (thin : ∀ W : Set ℕ, Positive (generatedMod J A) W →
      KatetovMap K ((generatedMod J A).localize (· ∈ W)) g →
      ∃ U ⊆ W, Positive (generatedMod J A) U ∧ KatetovMap K (J.localize (· ∈ U)) g) :
    KatetovMap K ((generatedMod J A).localize (· ∈ Z)) g ↔
      ∀ W ⊆ Z, Positive (generatedMod J A) W →
        ∃ U ⊆ W, Positive (generatedMod J A) U ∧ KatetovMap K (J.localize (· ∈ U)) g := by
  constructor
  · intro hm W sub hp
    exact thin W hp fun s hs => (generatedMod J A).subset_small (hm s hs)
      (fun _ m => ⟨m.1,sub m.2⟩)
  intro h s hs
  by_contra pos
  obtain ⟨U,sub,hu,hm⟩ := h ((g ⁻¹' s) ∩ Z) inter_subset_right pos
  exact hu (le_generatedMod J A _ (J.subset_small (hm s hs) fun _ m => ⟨(sub m).1,m⟩))

theorem ADMod.calibre_map_iff (ha : ADMod J A) (hj : Admissible J)
    (hp : PositivePseudointersections J) (cal : ModFinCalibre K ℵ₁) :
    KatetovMap K ((generatedMod J A).localize (· ∈ Z)) g ↔
      ∀ W ⊆ Z, Positive (generatedMod J A) W →
        ∃ U ⊆ W, Positive (generatedMod J A) U ∧ KatetovMap K (J.localize (· ∈ U)) g :=
  map_iff_dense_restrictions fun _ hw => ha.localize_calibre_map hj hp hw cal

private theorem spectrum_of_localization
    (back : ∀ W : Set ℕ, Positive J W → KatetovBlass (J.localize (· ∈ W)) J)
    (thin : ∀ f : ℕ → Y, KatetovMap K ((generatedMod J A).localize (· ∈ Z)) f →
      ∃ W ⊆ Z, Positive (generatedMod J A) W ∧ KatetovMap K (J.localize (· ∈ W)) f) :
    (Katetov K ((generatedMod J A).localize (· ∈ Z)) ↔ Katetov K J) ∧
    (KatetovBlass K ((generatedMod J A).localize (· ∈ Z)) ↔ KatetovBlass K J) := by
  have inc : KatetovBlass J ((generatedMod J A).localize (· ∈ Z)) :=
    ⟨id,fun _ h => h,fun _ h => (generatedMod J A).subset_small (le_generatedMod J A _ h)
      (fun _ m => m.1)⟩
  have pull (W : Set ℕ) (pos : Positive (generatedMod J A) W) :
      KatetovBlass (J.localize (· ∈ W)) J :=
    back W fun h => pos (le_generatedMod J A _ h)
  refine ⟨⟨?_,fun r => r.trans inc.katetov⟩,⟨?_,fun r => r.trans inc⟩⟩
  · rintro ⟨f,h⟩
    obtain ⟨W,_,pos,m⟩ := thin f h
    exact (show Katetov K (J.localize (· ∈ W)) from ⟨f,m⟩).trans (pull W pos).katetov
  rintro ⟨f,fin,h⟩
  obtain ⟨W,_,pos,m⟩ := thin f h
  exact (show KatetovBlass K (J.localize (· ∈ W)) from ⟨f,fin,m⟩).trans (pull W pos)

theorem ADMod.calibre_spectrum_local (ha : ADMod J A) (hj : Admissible J)
    (hp : PositivePseudointersections J)
    (back : ∀ W : Set ℕ, Positive J W → KatetovBlass (J.localize (· ∈ W)) J)
    (hz : Positive (generatedMod J A) Z) (cal : ModFinCalibre K ℵ₁) :
    (Katetov K ((generatedMod J A).localize (· ∈ Z)) ↔ Katetov K J) ∧
    (KatetovBlass K ((generatedMod J A).localize (· ∈ Z)) ↔ KatetovBlass K J) :=
  spectrum_of_localization back fun _ => ha.localize_calibre_map hj hp hz cal

theorem ADMod.calibre_spectrum (ha : ADMod J A) (hj : Admissible J)
    (hp : PositivePseudointersections J)
    (back : ∀ W : Set ℕ, Positive J W → KatetovBlass (J.localize (· ∈ W)) J)
    (proper : (generatedMod J A).IsProper) (cal : ModFinCalibre K ℵ₁) :
    (Katetov K (generatedMod J A) ↔ Katetov K J) ∧
    (KatetovBlass K (generatedMod J A) ↔ KatetovBlass K J) := by
  have h := ha.calibre_spectrum_local hj hp back (Z := univ) proper cal
  have eq : (generatedMod J A).localize (· ∈ (univ : Set ℕ)) = generatedMod J A :=
    PcfProject.Ideal.localize_true _
  rwa [eq] at h

variable {I : SetIdeal ℕ} {f : ℕ → ℕ}

theorem ADMod.analytic_calibre_map_iff (ha : ADMod J A) (hj : Admissible J)
    (hf : FSigma J) (an : AnalyticSet I.codes) (cal : ModFinCalibre I compactPartitionNumber) :
    KatetovMap I ((generatedMod J A).localize (· ∈ Z)) f ↔
      ∀ W ⊆ Z, Positive (generatedMod J A) W →
        ∃ U ⊆ W, Positive (generatedMod J A) U ∧ KatetovMap I (J.localize (· ∈ U)) f :=
  map_iff_dense_restrictions fun _ hw => ha.localize_analytic_calibre_map hj hf hw an cal

theorem ADMod.analytic_calibre_spectrum_local (ha : ADMod J A) (hj : Admissible J)
    (hf : FSigma J)
    (back : ∀ W : Set ℕ, Positive J W → KatetovBlass (J.localize (· ∈ W)) J)
    (hz : Positive (generatedMod J A) Z) (an : AnalyticSet I.codes)
    (cal : ModFinCalibre I compactPartitionNumber) :
    (Katetov I ((generatedMod J A).localize (· ∈ Z)) ↔ Katetov I J) ∧
    (KatetovBlass I ((generatedMod J A).localize (· ∈ Z)) ↔ KatetovBlass I J) :=
  spectrum_of_localization back fun _ => ha.localize_analytic_calibre_map hj hf hz an cal

theorem ADMod.analytic_calibre_spectrum (ha : ADMod J A) (hj : Admissible J)
    (hf : FSigma J)
    (back : ∀ W : Set ℕ, Positive J W → KatetovBlass (J.localize (· ∈ W)) J)
    (proper : (generatedMod J A).IsProper) (an : AnalyticSet I.codes)
    (cal : ModFinCalibre I compactPartitionNumber) :
    (Katetov I (generatedMod J A) ↔ Katetov I J) ∧
    (KatetovBlass I (generatedMod J A) ↔ KatetovBlass I J) := by
  have h := ha.analytic_calibre_spectrum_local hj hf back (Z := univ) proper an cal
  have eq : (generatedMod J A).localize (· ∈ (univ : Set ℕ)) = generatedMod J A :=
    PcfProject.Ideal.localize_true _
  rwa [eq] at h

/-- In the ordinary AD case, calibre at ω₁ replaces definability of the source. -/
theorem calibre_predecessors_of_ad (ha : ADFamily A) (hz : ¬ InIdeal A Z)
    (hi : Admissible I) (cal : ModFinCalibre I ℵ₁) :
    (Katetov I ((generatedIdeal A).localize (· ∈ Z)) ↔ ¬ Tall I) ∧
    (KatetovBlass I ((generatedIdeal A).localize (· ∈ Z)) ↔ ¬ Tall I) := by
  let F := PcfProject.Ideal.finiteSet ℕ
  have hj : Admissible F := ⟨PcfProject.Ideal.finiteSet_isProper,fun _ => finite_singleton _⟩
  have back (W : Set ℕ) (hw : Positive F W) : KatetovBlass (F.localize (· ∈ W)) F := by
    let e := (show W.Infinite from hw).natEmbedding _
    let u (i : ℕ) := (e i).val
    have inj : Function.Injective u := Subtype.val_injective.comp e.injective
    refine ⟨u,fun _ hs => hs.preimage inj.injOn,fun s hs => ?_⟩
    exact ((show (s ∩ W).Finite from hs).preimage inj.injOn).subset fun i m =>
      ⟨m,(e i).property⟩
  have pos : Positive (generatedMod (PcfProject.Ideal.finiteSet ℕ) A) Z := by
    rw [generatedMod_fin]
    exact hz
  have h := ((adMod_fin _).mpr ha).calibre_spectrum_local hj
    finiteSet_presentation.fsigma.positivePseudointersections back pos cal
  rw [generatedMod_fin] at h
  exact ⟨h.1.trans (by rw [tall_iff_not_katetov_fin hi,not_not]),
    h.2.trans (by rw [tall_iff_not_kb_fin hi,not_not])⟩

end InfinitaryCombinatorics.MADTheory
