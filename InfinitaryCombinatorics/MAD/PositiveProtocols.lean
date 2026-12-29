import InfinitaryCombinatorics.MAD.PositiveProducts
import InfinitaryCombinatorics.MAD.HistorySelection

/-!
# Positive solutions of compact protocols and the ω₁ product threshold

The adaptive selection principle acts directly on the answers. No
bound on 𝔟 or restriction on how a question depends on its history
enters the implication to the compact product threshold.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Cardinal Invariants TopologicalSpace
universe u

variable {J : SetIdeal ℕ} {A : Set (Set ℕ)}

namespace History.Protocol

variable {Q : Type u} {D : Q → Test .compact} {I : Type} [LinearOrder I] [WellFoundedLT I]
    (P : Protocol D I)

/-- For compact, first countable Hausdorff questions the entire
transcript is realized on one set avoiding the old family. -/
theorem select_orthogonal (sel : OrthogonalSelection J A I)
    (ha : ADMod J A) (hj : Admissible J) :
    ∃ S : Set ℕ, Positive J S ∧ (∀ a ∈ A, (S ∩ a).Finite) ∧ ∃ h, P.Solves S h := by
  let : ∀ q, TopologicalSpace (D q).X := fun q => (D q).top
  let : ∀ q, T2Space (D q).X := fun q => (D q).fits.separated
  let : ∀ q, FirstCountableTopology (D q).X := fun q => (D q).fits.first
  let : ∀ q, CompactSpace (D q).X := fun q => (D q).fits.compact (by decide)
  exact sel.adaptive_limits (X := fun q => (D q).X) ha hj
    (fun _ => Or.inl bisequential_of_firstCountable.countableUltraApprox)
    (fun q => (D q).seq) P.ask

theorem select_positive_of_lt_p (ha : ADMod J A) (hj : Admissible J)
    (hf : FSigma J) {Y : Set ℕ} (hy : Positive (generatedMod J A) Y)
    (size : #I < pseudoIntersectionNumber) :
    ∃ S ⊆ Y, Positive (generatedMod J A) S ∧ ∃ h, P.Solves S h := by
  let : ∀ q, TopologicalSpace (D q).X := fun q => (D q).top
  let : ∀ q, T2Space (D q).X := fun q => (D q).fits.separated
  let : ∀ q, FirstCountableTopology (D q).X := fun q => (D q).fits.first
  let : ∀ q, CompactSpace (D q).X := fun q => (D q).fits.compact (by decide)
  exact ha.positive_adaptive_limits_of_lt_p (X := fun q => (D q).X) hj hf hy size
    (fun _ => Or.inl bisequential_of_firstCountable.countableUltraApprox)
    (fun q => (D q).seq) P.ask

end History.Protocol

open History

theorem OrthogonalSelection.selectsOmegaOne (sel : OrthogonalSelection J A OmegaOne)
    (ha : ADMod J A) (hj : Admissible J) : SelectsOmegaOne .compact := by
  intro Q D P
  obtain ⟨S,pos,_,run⟩ := P.select_orthogonal sel ha hj
  exact ⟨S,pos.infinite hj,run⟩

/-- A single instance of orthogonal selection at length ω₁ suffices. -/
theorem OrthogonalSelection.aleph_one_lt_sigmaK (sel : OrthogonalSelection J A OmegaOne)
    (ha : ADMod J A) (hj : Admissible J) : ℵ₁ < sigmaK := by
  have eq : Fits .compact = FirstCountableCompactT2 :=
    funext fun X => funext fun T => propext (fits_compact X T)
  have prod := (sel.selectsOmegaOne ha hj).products
  rw [eq,smallProductsSeqCompact_iff_le_sigmaK,Order.succ_le_iff] at prod
  exact prod

theorem OrthogonalSelection.aleph_one_lt_splitting (sel : OrthogonalSelection J A OmegaOne)
    (ha : ADMod J A) (hj : Admissible J) : ℵ₁ < R0.splittingNumber :=
  (sel.aleph_one_lt_sigmaK ha hj).trans_le sigma_bounds.2.2

theorem OrthogonalSelection.not_maximalMod {I : Type} [LinearOrder I]
    (sel : OrthogonalSelection J A I) (hj : Admissible J) : ¬ MaximalMod J A := by
  intro hm
  obtain ⟨_,_,S,pos,thin,_⟩ := sel.run hj (fun _ _ => {Set.univ})
    (fun _ _ _ _ _ proper => ⟨Set.univ,mem_singleton _,proper⟩)
  obtain ⟨a,mem,hit⟩ := hm.2 S pos
  exact hit (hj.finite_small (thin a mem))

end InfinitaryCombinatorics.MADTheory
