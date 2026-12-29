import Formalizations.KatetovMaximalMADSplitting.RowChoice
import Formalizations.KatetovMaximalMADSplitting.StageRowExtension
import Formalizations.KatetovMaximalMADSplitting.FinalRecursionSchedule

namespace InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
open Set Cardinal MADTheory SetIdeal Invariants

variable {E : SIndex → Set ℕ}

theorem rowStep_from_read {a : Stage E} {X : ℕ → Set ℕ} (b : RowRead a X)
    (hsb : R0.splittingNumber ≤ boundingNumber)
    (hreg : (R0.splittingNumber : Cardinal.{0}).IsRegular)
    (hu : ℵ₀ < R0.splittingNumber)
    (single : ∀ Y, ¬ InIdeal a.family Y → Nonempty (SingleChoice a Y)) :
    ∃ c : Stage E, a.RowStep c X ∧ c.CardAddedLT a R0.splittingNumber := by
  obtain ⟨Y,hInf,hOrth,hself,hHit,R,hR,hfresh,hIdeal,hBook⟩ :=
    row_seed_from_read b hsb hreg hu single
  obtain ⟨c,hc,_,hp,hSeeds,hSmall⟩ :=
    Stage.rowStep_of_extension a Y hInf hOrth hself R hR hfresh hIdeal hBook X hHit
  refine ⟨c,hc,?_⟩
  unfold Stage.CardAddedLT
  exact ⟨hSeeds.trans_lt (one_le_aleph0.trans_lt hu),
    by simp [hp,aleph0_pos.trans hu],hSmall.trans_lt hR⟩

theorem Stage.cardAddedLE_of_lt {a b : Stage E} {κ : Cardinal}
    (h : b.CardAddedLT a κ) : b.CardAddedLE a κ :=
  ⟨h.1.le,h.2.1.le,h.2.2.le⟩

theorem Stage.cardAddedLE_of_lt_omega1 {a b : Stage E}
    (h : b.CardAddedLT a ℵ₁) : b.CardAddedLE a ℵ₀ :=
  ⟨lt_aleph_one_iff.mp h.1,lt_aleph_one_iff.mp h.2.1,lt_aleph_one_iff.mp h.2.2⟩

/-- Actual countable-label construction. No extension lemma is presumed. -/
theorem countableStepInterface (hs : R0.splittingNumber = ℵ₁)
    (Epos : PositiveSplitters (range E)) (Ecol : ColumnSplitting (range E)) :
    StepInterface E (fun b a => b.CardAddedLE a ℵ₀) where
  refl a := Stage.cardAddedLE_refl a _
  setStep a X ha _ hX := by
    obtain ⟨s⟩ := singleChoice_exists a hs ha Epos X hX
    obtain ⟨b,hb,hseed,hsmall,hp⟩ := s.single_setStep hs
    exact ⟨b,hb,by simp [Stage.CardAddedLE,hseed,hsmall,hp]⟩
  rowStep a X ha _ hX := by
    obtain ⟨b⟩ := rowRead_exists a hs ha Epos Ecol X hX
    have hsb : R0.splittingNumber ≤ boundingNumber := by rw [hs]; exact aleph_one_le_iff.mpr aleph0_lt_boundingNumber
    have hreg : (R0.splittingNumber : Cardinal.{0}).IsRegular := by rw [hs]; exact isRegular_aleph_one
    have hu : ℵ₀ < R0.splittingNumber := by rw [hs]; exact aleph0_lt_aleph_one
    obtain ⟨c,hc,hAdded⟩ := rowStep_from_read b hsb hreg hu (fun Y hY => singleChoice_exists a hs ha Epos Y hY)
    exact ⟨c,hc,Stage.cardAddedLE_of_lt_omega1 (hs ▸ hAdded)⟩

/-- The fully common extraction and algebraic construction, taking only the
explicit high (or countable) readers as inputs. -/
theorem smallStepInterface
    (hsb : R0.splittingNumber ≤ boundingNumber)
    (hreg : (R0.splittingNumber : Cardinal.{0}).IsRegular)
    (hu : ℵ₀ < R0.splittingNumber)
    (single : ∀ (a : Stage E), a.Small → ∀ X, ¬ InIdeal a.family X → Nonempty (SingleChoice a X))
    (rows : ∀ (a : Stage E), a.Small → ∀ X : ℕ → Set ℕ,
      (∀ n, ¬ InIdeal a.family (X n)) → Nonempty (RowRead a X)) :
    StepInterface E (fun b a => b.CardAddedLT a R0.splittingNumber) where
  refl a := Stage.cardAddedLT_refl a (aleph0_pos.trans hu)
  setStep a X ha _ hX := by
    obtain ⟨s⟩ := single a ha X hX
    obtain ⟨b,hb,hseed,hsmall,hp⟩ := s.single_setStep_small
    refine ⟨b,hb,?_⟩
    unfold Stage.CardAddedLT
    exact ⟨by simp [hseed,aleph0_pos.trans hu],hp,by simp [hsmall,aleph0_pos.trans hu]⟩
  rowStep a X ha _ hX := by
    obtain ⟨b⟩ := rows a ha X hX
    exact rowStep_from_read b hsb hreg hu (fun Y hY => single a ha Y hY)

theorem smallStepInterface_LE
    (hsb : R0.splittingNumber ≤ boundingNumber)
    (hreg : (R0.splittingNumber : Cardinal.{0}).IsRegular)
    (hu : ℵ₀ < R0.splittingNumber)
    (single : ∀ (a : Stage E), a.Small → ∀ X, ¬ InIdeal a.family X → Nonempty (SingleChoice a X))
    (rows : ∀ (a : Stage E), a.Small → ∀ X : ℕ → Set ℕ,
      (∀ n, ¬ InIdeal a.family (X n)) → Nonempty (RowRead a X)) :
    StepInterface E (fun b a => b.CardAddedLE a R0.splittingNumber) where
  refl a := Stage.cardAddedLE_refl a _
  setStep a X ha hi hX := by
    obtain ⟨b,hb,hc⟩ := (smallStepInterface hsb hreg hu single rows).setStep a X ha hi hX
    exact ⟨b,hb,Stage.cardAddedLE_of_lt hc⟩
  rowStep a X ha hi hX := by
    obtain ⟨b,hb,hc⟩ := (smallStepInterface hsb hreg hu single rows).rowStep a X ha hi hX
    exact ⟨b,hb,Stage.cardAddedLE_of_lt hc⟩

end InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
