import Formalizations.MeetingMADNamed.MatrixUniform

/-!
# Hereditary CDE transport to actual named matrix sources

This transfer requires both an actual positive-range map and finite
preimages of finite sets: arbitrary Katětov monotonicity alone would
not suffice for directedness modulo finite.
-/

namespace Formalizations.MeetingMAD

open Set InfinitaryCombinatorics
open InfinitaryCombinatorics.SetIdeal

universe u

theorem directed_escape_via_square {α : Type u} {D : Bank α}
    (J : SetIdeal (Tagged D)) (R : Set (Tagged D))
    (f : SquarePoint → Tagged D)
    (hfR : ∀ p, f p ∈ R) (hfFin : FinitePullbacks f)
    (hfSmall : ∀ S : Set (Tagged D), J.Small (· ∈ S) →
      squareIdeal.Small (· ∈ f ⁻¹' S))
    (F : Set (Set (Tagged D))) (hF : ActualDirected F)
    (hs : ∀ A ∈ F, J.Small (· ∈ A)) :
    ∃ T ⊆ R, J.Positive T ∧ ∀ A ∈ F, (T ∩ A).Finite := by
  classical
  let PF : Set (Set SquarePoint) := (fun A : Set (Tagged D) => f ⁻¹' A) '' F
  have hPF : ActualDirected PF := by
    intro g hg
    choose A hA he using hg
    obtain ⟨U,hU,hUp⟩ := hF A hA
    refine ⟨f ⁻¹' U,⟨U,hU,rfl⟩,?_⟩
    intro i
    rw [← he i]
    exact hfFin _ (hUp i)
  have hsmall : ∀ A ∈ PF, squareIdeal.Small (· ∈ A) := by
    rintro _ ⟨A,hA,rfl⟩
    exact hfSmall A (hs A hA)
  have hpos : squareIdeal.Positive Set.univ := squareIdeal_proper
  obtain ⟨S,hS,hP,hdis⟩ := actual_square_robust_escape Set.univ hpos PF hPF hsmall
  let T := f '' S
  refine ⟨T,?_ ,?_ ,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact hfR p
  · intro h
    exact hP (squareIdeal.subset_small (hfSmall T h) (fun p hp => ⟨p,hp,rfl⟩))
  · intro A hA
    apply ((hdis (f ⁻¹' A) ⟨A,hA,rfl⟩).image f).subset
    rintro _ ⟨⟨p,hp,rfl⟩,hA'⟩
    exact ⟨p,⟨hp,hA'⟩,rfl⟩

theorem squareToMatrix_preimage_small (r : ℕ) (S : Set (MatrixPoint r))
    (hS : (matrixIdeal r).Small (· ∈ S)) :
    squareIdeal.Small (· ∈ (squareToMatrix r ⁻¹' S)) := by
  by_contra h
  have hp := squareToMatrix_positive r (squareToMatrix r ⁻¹' S) h
  exact hp ((matrixIdeal r).subset_small hS (by
    rintro _ ⟨p,hp,rfl⟩
    exact hp))

theorem squareToMatrix_finPullbacks (r : ℕ) : FinitePullbacks (squareToMatrix r) :=
  finitePullbacks_of_tag_le squareDomain_finite _ (fun p => by
    rw [squareToMatrix_tag]
    omega)

theorem squareToMatrixOmega_preimage_small (S : Set MatrixOmegaPoint)
    (hS : matrixOmegaIdeal.Small (· ∈ S)) :
    squareIdeal.Small (· ∈ (squareToMatrixOmega ⁻¹' S)) := by
  by_contra h
  have hp := squareToMatrixOmega_positive (squareToMatrixOmega ⁻¹' S) h
  exact hp (matrixOmegaIdeal.subset_small hS (by
    rintro _ ⟨p,hp,rfl⟩
    exact hp))

theorem squareToMatrixOmega_finPullbacks : FinitePullbacks squareToMatrixOmega :=
  finitePullbacks_of_tag_le squareDomain_finite _ (fun p => by
    rw [squareToMatrixOmega_tag]
    omega)

/-- The fixed matrix source has a genuine cardinal-free hereditary
directed receiver, obtained by range-preserving finite-to-one maps. -/
theorem matrix_actual_escape (r : ℕ) (hr : 0 < r) (R : Set (MatrixPoint r))
    (hR : (matrixIdeal r).Positive R) (F : Set (Set (MatrixPoint r)))
    (hF : ActualDirected F) (hs : ∀ A ∈ F, (matrixIdeal r).Small (· ∈ A)) :
    ∃ T ⊆ R, (matrixIdeal r).Positive T ∧ ∀ A ∈ F, (T ∩ A).Finite := by
  obtain ⟨f,hf,hfin,hsmall⟩ := matrix_Kuniform hr R hR
  apply directed_escape_via_square (matrixIdeal r) R (f ∘ squareToMatrix r)
    (fun p => hf _) ((squareToMatrix_finPullbacks r).comp hfin) ?_ F hF hs
  intro S hS
  exact squareToMatrix_preimage_small r _ (hsmall S hS)

/-- The same receiver holds for the diagonal unbounded-depth prefix
matrix source, with actual leaf extensions in each positive restriction. -/
theorem matrixOmega_actual_escape (R : Set MatrixOmegaPoint)
    (hR : matrixOmegaIdeal.Positive R) (F : Set (Set MatrixOmegaPoint))
    (hF : ActualDirected F) (hs : ∀ A ∈ F, matrixOmegaIdeal.Small (· ∈ A)) :
    ∃ T ⊆ R, matrixOmegaIdeal.Positive T ∧ ∀ A ∈ F, (T ∩ A).Finite := by
  obtain ⟨f,hf,hfin,hsmall⟩ := matrixOmega_Kuniform R hR
  apply directed_escape_via_square matrixOmegaIdeal R (f ∘ squareToMatrixOmega)
    (fun p => hf _) (squareToMatrixOmega_finPullbacks.comp hfin) ?_ F hF hs
  intro S hS
  exact squareToMatrixOmega_preimage_small _ (hsmall S hS)

end Formalizations.MeetingMAD

