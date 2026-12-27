import Formalizations.MeetingMAD.GlobalDetectorAdapter

/-!
# Hereditary transfer of the complete meeting receiver

This theorem does not identify the local construction interface with
mere Katětov domination. The latter suffices for a final MAD existence
consequence; to transfer the actual prefix receiver on every positive
raw we use hereditary domination and positive pseudointersections.
-/
namespace Formalizations.MeetingMAD

open Set Cardinal
open InfinitaryCombinatorics Invariants MADTheory MADTheory.ShelahPlate
open SetIdeal

structure SquareUniformSource {Z : Type} (J : SetIdeal Z) : Prop where
  diagonal : ∀ A : ℕ → Set Z, (∀ n, J.Positive (A n)) →
    (∀ i j, i ≤ j → (A j \ A i).Finite) →
    ∃ T ⊆ A 0, J.Positive T ∧ ∀ n, (T \ A n).Finite
  hereditaryMap : ∀ Q : Set Z, J.Positive Q →
    ∃ h : SquarePoint → Z, (∀ p, h p ∈ Q) ∧
      ∀ U : Set Z, J.Small (· ∈ U) → squareIdeal.Small (· ∈ h ⁻¹' U)

/-- Ordinary Katětov uniformity combines with one square reduction and
source P+ to yield the complete hereditary transfer hypothesis. -/
theorem SquareUniformSource.of_katetov_uniform {Z : Type} (J : SetIdeal Z)
    (red : Katetov J squareIdeal)
    (uniform : ∀ Q : Set Z, J.Positive Q → ∃ h : Z → Z, (∀ z, h z ∈ Q) ∧
      ∀ U : Set Z, J.Small (· ∈ U) → J.Small (· ∈ h ⁻¹' U))
    (pp : ∀ A : ℕ → Set Z, (∀ n, J.Positive (A n)) →
      (∀ i j, i ≤ j → (A j \ A i).Finite) → ∃ T ⊆ A 0, J.Positive T ∧ ∀ n, (T \ A n).Finite) :
    SquareUniformSource J := by
  obtain ⟨f,hf⟩ := red
  refine ⟨pp,fun Q hQ => ?_⟩
  obtain ⟨h,hh,hred⟩ := uniform Q hQ
  exact ⟨h ∘ f,fun p => hh _,fun U hU => hf _ (hred U hU)⟩

theorem SquareUniformSource.mapPPlus {Z : Type} {J : SetIdeal Z}
    (S : SquareUniformSource J) (f : Z → ℕ) : GlobalPPlus (globalMapIdeal J f) := by
  intro X anti pos
  obtain ⟨T,_,hT,hsub⟩ := S.diagonal (fun j => f ⁻¹' X j) pos
    (fun i j hij => Set.Finite.subset Set.finite_empty (fun z h => (h.2 (anti hij h.1)).elim))
  refine ⟨f '' T,?_,fun n => ?_⟩
  · intro hbad
    exact hT (J.subset_small hbad (fun z hz => ⟨z,hz,rfl⟩))
  · apply ((hsub n).image f).subset
    rintro x ⟨⟨z,hz,rfl⟩,hn⟩
    exact ⟨z,⟨hz,hn⟩,rfl⟩

/-- A positive target raw is handled by one genuine map of the full
square carrier into its source preimage. All target smallness statements
then pull back literally. -/
theorem SquareUniformSource.raw_map {Z : Type} {J : SetIdeal Z}
    (S : SquareUniformSource J) (f : Z → ℕ) (X : Set ℕ)
    (hX : (globalMapIdeal J f).Positive X) :
    ∃ h : SquarePoint → Z, (∀ p, f (h p) ∈ X) ∧
      squareIdeal.Positive ((f ∘ h) ⁻¹' X) ∧
      ∀ W : Set ℕ, (globalMapIdeal J f).Small (· ∈ W) → squareIdeal.Small (· ∈ (f ∘ h) ⁻¹' W) := by
  obtain ⟨h,hh,hred⟩ := S.hereditaryMap (f ⁻¹' X) hX
  refine ⟨h,hh,?_,fun W hW => hred (f ⁻¹' W) hW⟩
  intro bad
  exact squareIdeal_proper (squareIdeal.subset_small bad (fun p _ => hh p))

theorem SquareUniformSource.mapSmallEscape {Z : Type} {J : SetIdeal Z}
    (S : SquareUniformSource J) (f : Z → ℕ) : GlobalSmallFamilyEscape (globalMapIdeal J f) := by
  intro X hX G hG hs
  obtain ⟨h,_,hp,hred⟩ := S.raw_map f X hX
  obtain ⟨Y,hY,hy,ha⟩ := square_map_small_escape (f ∘ h) X hp G
    (hG.trans_le (min_le_left _ _)) (hG.trans_le (min_le_right _ _))
    (fun W hW => hred _ (hs W hW))
  exact ⟨Y,hY,fun hbad => hy (hred Y hbad),ha⟩

theorem SquareUniformSource.mapDirectedEscape {Z : Type} {J : SetIdeal Z}
    (S : SquareUniformSource J) (f : Z → ℕ) (fib : ∀ x, J.Small (fun z => f z = x)) :
    GlobalDirectedEscape (globalMapIdeal J f) := by
  intro X hX G hG hs
  obtain ⟨h,_,hp,hred⟩ := S.raw_map f X hX
  obtain ⟨Y,hY,hy,ha⟩ := square_map_directed_escape (f ∘ h) X hp
    (fun x => hred {x} (fib x)) G hG (fun W hW => hred _ (hs W hW))
  exact ⟨Y,hY,fun hbad => hy (hred Y hbad),ha⟩

theorem SquareUniformSource.mapHeadCapture {Z : Type} {J : SetIdeal Z}
    (S : SquareUniformSource J) (f : Z → ℕ) (F : BIndex → ℕ → ℕ)
    (unb : ShelahPlate.Unbounded F) : GlobalHeadCapture (globalMapIdeal J f) F := by
  intro R X sep hp hs
  obtain ⟨h,_,hpos,hred⟩ := S.raw_map f (X ∩ ⋃ n, R n) hp
  obtain ⟨k,hk⟩ := square_map_head_capture (f ∘ h) F unb R X hpos (fun n => hred _ (hs n))
  exact ⟨k,fun hbad => hk (hred _ hbad)⟩

/-- The actual full-branch cell detector transfers to a hereditary
square source by using the very same canonical address, actual cuts,
and terminal sets of the original target ideal. -/
theorem SquareUniformSource.cellFullSplit {Z : Type} {J : SetIdeal Z}
    (U : SquareUniformSource J) (S : GlobalSchedule)
    (F : GIndex → Set ℕ) (spl : R0.Splitting (range F))
    (base : ∀ k, ∃ i, S.job i = .base (F k))
    (tables : S.CellCover F) {H : Set Tag} {A : Set (Set ℕ)}
    (v : GlobalSound S.toBook A H) (f : Z → ℕ) (fib : ∀ x, J.Small (fun z => f z = x))
    (small : ∀ a ∈ A, GlobalSmall (globalMapIdeal J f) a) :
    S.toBook.FullSplit (globalMapIdeal J f) H := by
  classical
  intro X hX
  let I := globalMapIdeal J f
  let D := globalAddress S.toBook H I X
  have hD : S.toBook.Signed H D := globalAddress_signed S.toBook H I X
  obtain ⟨h,_,hp,hred⟩ := U.raw_map f X hX
  let Q := (f ∘ h) ⁻¹' X
  have hsmall (x : ℕ) : squareIdeal.Small (fun p => p ∈ squarePull Q (f ∘ h) {x}) :=
    squareIdeal.subset_small (hred {x} (fib x)) (fun p h => h.2)
  obtain ⟨W,hW,hpos⟩ := square_full_detector (S.actualDetectorTables F spl base tables H D hD) Q (f ∘ h) hp hsmall
  obtain ⟨i,rfl⟩ := hW
  refine ⟨i,?_⟩
  by_contra bad
  have hcomp : GlobalSmall I (X \ D i) := by
    change GlobalSmall I (X \ globalAddress S.toBook H I X i)
    rw [globalAddress_at]
    exact globalPick_small bad
  apply hpos
  have ht := globalTerminal_small v small D i
  exact squareIdeal.subset_small (squareIdeal.union_small (hred _ hcomp) (hred _ ht)) (fun p h => by
    rcases h.2 with e | e
    · exact Or.inl ⟨h.1,e⟩
    · exact Or.inr e)

/-- Main structural closure: all actual meeting hypotheses transfer,
including the full-branch detector and proper-prefix extraction.
No independent schedule is created for the new source. -/
theorem GlobalSchedule.receiver_of_square_uniform {Z : Type} {J : SetIdeal Z}
    (U : SquareUniformSource J) (S : GlobalSchedule)
    (F : BIndex → ℕ → ℕ) (unb : ShelahPlate.Unbounded F)
    (G : GIndex → Set ℕ) (spl : R0.Splitting (range G))
    (base : ∀ k, ∃ i, S.job i = .base (G k))
    (tables : S.CellCover G ∨ S.HeadCover F)
    (chunks : S.PrefixChunks F) {B : Set (Set ℕ)} (hB : B.Countable) :
    GlobalSourceReceiver S.toBook J B := by
  intro H f sound _ red
  obtain ⟨fib,small⟩ := katetovMap_generated_iff.mp red
  let I := globalMapIdeal J f
  have fin : GlobalFiniteSmall I := globalMap_fin fib
  have pp : GlobalPPlus I := U.mapPPlus f
  have cap : GlobalHeadCapture I F := U.mapHeadCapture f F unb
  have sm : GlobalSmallFamilyEscape I := U.mapSmallEscape f
  have dir : GlobalDirectedEscape I := U.mapDirectedEscape f fib
  have split : S.toBook.FullSplit I H := by
    rcases tables with cell | head
    · exact U.cellFullSplit S G spl base cell sound f fib small
    · exact S.headFullSplit I F G spl base head fin cap dir sound small
  exact ⟨pp,split,globalPrefixEscape_of_chunks S I F B H chunks hB fin pp cap sm dir⟩

end Formalizations.MeetingMAD