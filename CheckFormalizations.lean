import InfinitaryCombinatorics
import Formalizations
import Checks.Statements.UniversalNull
import Checks.Statements.CHBracket
import Checks.Print
import Checks.Names.RandomColumn
import Checks.Names.RandomExtension
import Checks.Names.UniversalNull

/-! Statement checks: restates the main formalization results with their definitions unfolded, so
the checked meaning does not rest on project abbreviations. -/

open Set Cardinal R0

/-- Existence on the actual natural numbers, with the predicates unfolded.
In particular, all infinite retained traces participate in every nonempty
finite intersection test; no predetermined witness family is assumed. -/
example : ∃ A : Set (Set ℕ),
    (A.Infinite ∧ (∀ a ∈ A, a.Infinite) ∧
      ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a ∩ b).Finite) ∧
    ¬ (∀ C : FinSequence ℕ, ∃ i : Set ℕ, i.Infinite ∧
      ∀ F : Set (Set ℕ),
        (∀ t ∈ F, t.Infinite ∧ ∃ a ∈ A, t = i ∩ {n | (a ∩ C.block n).Nonempty}) →
        F.Finite → F.Nonempty → (⋂ t ∈ F, t).Infinite) ∧
    #A = splittingNumber := by
  simpa only [AlmostDisjoint, FinIntersecting, Centered, retainedTraces,
    trace, Set.subset_def, Set.mem_setOf_eq] using
    InfinitaryCombinatorics.Formalizations.R0.exists_counterexample_of_size_s

example (A : Set (Set ℕ)) (hA : #A < splittingNumber) : FinIntersecting A :=
  InfinitaryCombinatorics.Formalizations.R0.small_families_are_finIntersecting A hA

example : IsLeast {κ : Cardinal | ∃ A : Set (Set ℕ),
    AlmostDisjoint A ∧ ¬ FinIntersecting A ∧ #A = κ} splittingNumber :=
  InfinitaryCombinatorics.Formalizations.R0.least_counterexample_cardinal

example : nonFinIntersectingNumber = splittingNumber :=
  InfinitaryCombinatorics.Formalizations.R0.nonFinIntersectingNumber_eq_splittingNumber

#print axioms InfinitaryCombinatorics.Formalizations.R0.exists_counterexample_of_size_s
#print axioms InfinitaryCombinatorics.Formalizations.R0.nonFinIntersectingNumber_eq_splittingNumber

namespace A1Acceptance
open InfinitaryCombinatorics InfinitaryCombinatorics.Formalizations.A1

example (C : LadderSystem) (h : TypeGuessingOnPoints C widthSeq typeSeqW) :
    ∀ D : Set Point, IsClub D → ∃ β : LimitBelow omegaOne, ∀ m ≥ 1,
      ∃ x ∈ D, (C β).seq (3 * m) ≤ x.val ∧ x.val < (C β).seq (3 * m + 3) := by
  intro D hD
  simpa only [Hits, thin_seq, Nat.mul_add, Nat.mul_one] using
    typeGuessing_implies_hits_thin C ((typeGuessing_iff_allPoints C widthSeq typeSeqW).mpr h) D hD

#print axioms typeGuessing_implies_K_thin
#print axioms antiColoring_on_omegaOne
#print axioms BDTG_implies_KA
#print axioms Diamond_implies_ClubGuessing
#print axioms KA_implies_KAomegaOne
end A1Acceptance

namespace R0PaperAcceptance
open InfinitaryCombinatorics (ADFamily MAD)
open InfinitaryCombinatorics.Formalizations.R0

-- The global construction includes maximality and the actual continuum size.
example : ∃ K : Set (Set ℕ),
    (K.Infinite ∧ (∀ a ∈ K, a.Infinite) ∧
      ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Finite) ∧
    (∀ Y : Set ℕ, Y.Infinite → ∃ a ∈ K, (Y ∩ a).Infinite) ∧
    #K = 2 ^ ℵ₀ ∧ ¬ FinIntersecting K := by
  obtain ⟨K, hK, hc, hn⟩ := uniform_nonFinIntersecting_mad
  exact ⟨K, hK.1, hK.2, hc, hn⟩

example (κ : Cardinal) :
    (∃ A : Set (Set ℕ), AlmostDisjoint A ∧ ¬ FinIntersecting A ∧ #A = κ) ↔
    splittingNumber ≤ κ ∧ κ ≤ 2 ^ ℵ₀ := nonFinIntersecting_cardinal_spectrum κ

-- Local maximality permits finite families; exact inclusion is retained.
example {F : Set (Set ℕ)} (hF : ADFamily F) (hc : F.Countable) :
    ∃ K : Set (Set ℕ), F ⊆ K ∧ ADFamily K ∧
      (∀ Y : Set ℕ, Y.Infinite → ∃ a ∈ K, (Y ∩ a).Infinite) ∧
      #K ≤ almostDisjointnessNumber := by
  obtain ⟨K, hFK, hK, hcard⟩ := countable_completion hF hc
  exact ⟨K, hFK, hK.1, fun Y hY => hK.2.2 Y (subset_univ _) hY, hcard⟩

-- The incidence hypothesis is about the original indexed members of E.
example {E N : Set (Set ℕ)} (hE : AlmostDisjoint E)
    (hEc : #E ≤ almostDisjointnessNumber) (hN : MAD N)
    (hNc : #N = almostDisjointnessNumber)
    (hi : ∀ n ∈ N, {a | a ∈ E ∧ (a ∩ n).Infinite}.Countable)
    (hn : ¬ FinIntersecting E) :
    ∃ K, E ⊆ K ∧ MAD K ∧ #K = almostDisjointnessNumber ∧ ¬ FinIntersecting K :=
  nonFinIntersecting_countable_incidence_transfer hE hEc hN hNc hi hn

-- The assignment S is fixed before the quantifier over every infinite I.
example {M D : Set (Set ℕ)} (hM : MAD M) (hD : D ⊆ M)
    (C : FinSequence ℕ) (S : Set ℕ → Set ℕ)
    (h : ∀ I : Set ℕ, I.Infinite → ∃ a ∈ D,
      (I ∩ ({n | (a ∩ C.block n).Nonempty} ∩ S a)).Infinite ∧
      (I ∩ ({n | (a ∩ C.block n).Nonempty} \ S a)).Infinite) :
    ∃ K : Set (Set ℕ), MAD K ∧ #K = #M ∧ ¬ FinIntersecting K :=
  trace_splitting_replacement hM hD C S h

example {E : Set (Set ℕ)} (hE : AlmostDisjoint E) :
    placementNumber E = max #E (extensionCost E Set.univ) := placement_formula hE

example {H : Type} (C : FinSequence ℕ)
    (hg : ∀ k, ∃ N, ∀ n, N ≤ n → k ≤ blockSize C n)
    (hH : #H ≤ 2 ^ ℵ₀) (U : H → Set (Set ℕ)) (hU : ∀ h, ADFamily (U h)) :
    ∃ A : ((h : H) × U h) → Set ℕ, Function.Injective A ∧ ADFamily (range A) ∧
      ∀ p, trace C (A p) = p.2.val ∧ A p ⊆ ⋃ n, C.block n ∧
        ∀ n, (A p ∩ C.block n).Subsingleton := exact_trace_realization C hg hH U hU

-- These zero-cost instances also guard the finite-local convention.
example {F : Set (Set ℕ)} (hF : MaximalOn F Set.univ) :
    extensionCost F Set.univ = 0 := extensionCost_eq_zero_of_maximal hF

#print axioms exact_trace_realization
#print axioms uniform_nonFinIntersecting_mad
#print axioms countable_completion
#print axioms local_to_global_extension_bounds
#print axioms nonFinIntersecting_countable_incidence_transfer
#print axioms placement_formula
#print axioms trace_splitting_replacement
#print axioms triangle_counterexample
end R0PaperAcceptance

namespace A2PaperAcceptance
open InfinitaryCombinatorics
open InfinitaryCombinatorics.Formalizations.A2
universe u

-- Arbitrary ordinal length: the colour is finite, and all four points lie in the zero cone.
example (κ : Ordinal.{u}) (hκ : Ordinal.omega0 < κ)
    (c : PairColoring (Set.Iio κ → Bool) (Set.Iio κ))
    (hc : ∀ x y (hxy : x ≠ y), 0 < (delta x y hxy).val →
      (c.color x y).val < (delta x y hxy).val) :
    ∃ k : Set.Iio κ, k.val < Ordinal.omega0 ∧ ∃ e : Fin 4 ↪ (Set.Iio κ → Bool),
      (∀ i, e i ⟨0, zero_lt_of_omega_lt hκ⟩ = false) ∧
      ∀ i j, i ≠ j → c.color (e i) (e j) = k := theorem_2_2 κ hκ c hc

-- The sharp example lives on omega + 1 and has exactly the advertised clique bounds.
example : ∃ c : PairColoring (Set.Iio (Ordinal.omega0.{u} + 1) → Bool)
    (Set.Iio (Ordinal.omega0.{u} + 1)),
    (∀ x y (hxy : x ≠ y), 0 < (delta x y hxy).val →
      (c.color x y).val < (delta x y hxy).val) ∧
    (¬ ∃ e : Fin 5 ↪ (Set.Iio (Ordinal.omega0.{u} + 1) → Bool),
      ∃ k, ∀ i j, i ≠ j → c.color (e i) (e j) = k) ∧
    (∃ e : Fin 4 ↪ (Set.Iio (Ordinal.omega0.{u} + 1) → Bool),
      ∃ k, ∀ i j, i ≠ j → c.color (e i) (e j) = k) := theorem_2_3

-- The advertised explicit four-clique has colour zero, not only an unspecified colour.
example (i j : Fin 4) (hij : i ≠ j) :
    (sharpColoringC : PairColoring (Branch (Ordinal.omega0.{u} + 1))
      (Set.Iio (Ordinal.omega0.{u} + 1))).color (fourEmbedding i) (fourEmbedding j) =
        ⟨0, zero_lt_omega_add_one⟩ := fourEmbedding_colour_zero i j hij

-- The triangle conclusion retains the original ordinal domain and colour set.
example (c : PairColoring (Set.Iio Ordinal.omega0.{u} → Bool) (Set.Iio Ordinal.omega0.{u}))
    (hc : ∀ x y (hxy : x ≠ y), 0 < (delta x y hxy).val →
      (c.color x y).val < (delta x y hxy).val) :
    ∃ e : Fin 3 ↪ (Set.Iio Ordinal.omega0.{u} → Bool),
      ∃ k, ∀ i j, i ≠ j → c.color (e i) (e j) = k := theorem_2_4 c hc

-- The maximality lemma is a conclusion, not a premise of the triangle theorem.
example (d : (ℕ → Bool) → ℕ) :
    ∃ x y : ℕ → Bool, ∃ hxy : x ≠ y,
      d x = delta x y hxy ∧ d y = delta x y hxy := delta_maximal d

-- Adding one colour changes the conclusion; the domain remains omega.
example : ∃ c : PairColoring (Set.Iio Ordinal.omega0.{u} → Bool)
    (Set.Iio (Ordinal.omega0.{u} + 1)),
    (∀ x y (hxy : x ≠ y), 0 < (delta x y hxy).val →
      (c.color x y).val < (delta x y hxy).val) ∧
    ¬ (∃ e : Fin 3 ↪ (Set.Iio Ordinal.omega0.{u} → Bool),
      ∃ k, ∀ i j, i ≠ j → c.color (e i) (e j) = k) := proposition_5_3

-- Proposition 4.2 concerns the canonical copy, not the whole longer space.
example {κ : Ordinal.{u}} (hκ : Ordinal.omega0 + 1 ≤ κ) :
    DeltaRegressive κ (canonicalColoring hκ) ∧
    ¬ ((canonicalColoring hκ).pullback (zeroExtend hκ)).HasClique 5 :=
  ⟨canonicalColoring_regressive hκ, canonicalColoring_no_five_on_copy hκ⟩

#print axioms theorem_2_2
#print axioms theorem_2_3
#print axioms theorem_2_4
#print axioms delta_maximal
#print axioms proposition_5_3
#print axioms normalizedPullback_on_zero_cone
#print axioms observation_counterexample
end A2PaperAcceptance

namespace Q410PaperAcceptance
open Set Cardinal InfinitaryCombinatorics InfinitaryCombinatorics.Formalizations.R0

-- The target is an infinite ordinary MAD family on all natural numbers, of exact size a.
-- Non-FI has the original universal fin-sequence definition, without an added oracle.
example (h : _root_.R0.splittingNumber ≤ almostDisjointnessNumber) :
    ∃ M : Set (Set ℕ),
      (M.Infinite ∧ (∀ a ∈ M, a.Infinite) ∧
        ∀ a ∈ M, ∀ b ∈ M, a ≠ b → (a ∩ b).Finite) ∧
      (∀ Y : Set ℕ, Y.Infinite → ∃ a ∈ M, (Y ∩ a).Infinite) ∧
      #M = almostDisjointnessNumber ∧
      ¬ (∀ C : _root_.R0.FinSequence ℕ, ∃ I : Set ℕ, I.Infinite ∧
        _root_.R0.Centered (_root_.R0.retainedTraces C M I)) := by
  simpa only [MAD, _root_.R0.AlmostDisjoint, _root_.R0.FinIntersecting, and_assoc] using
    exists_nonFinIntersecting_mad_size_a h

example : (∃ M : Set (Set ℕ), MAD M ∧ #M = almostDisjointnessNumber ∧
    ¬ _root_.R0.FinIntersecting M) ↔ _root_.R0.splittingNumber ≤ almostDisjointnessNumber :=
  nonFinIntersecting_mad_size_a_iff

#print axioms cell_finite_relative_completion
#print axioms predecessor_completion_triangle
#print axioms exists_nonFinIntersecting_mad_size_a
#print axioms nonFinIntersecting_mad_size_a_iff
end Q410PaperAcceptance

namespace FIMADAcceptance
open InfinitaryCombinatorics InfinitaryCombinatorics.Formalizations.FIMAD

-- All candidate families on the actual natural numbers are quantified here.
example (hsep : R0.splittingNumber < almostDisjointSeparationNumber) :
    ¬ ∃ M : Set (Set ℕ),
      (M.Infinite ∧ (∀ a ∈ M, a.Infinite) ∧
        ∀ a ∈ M, ∀ b ∈ M, a ≠ b → (a ∩ b).Finite) ∧
      (∀ Y : Set ℕ, Y.Infinite → ∃ a ∈ M, (Y ∩ a).Infinite) ∧
      R0.FinIntersecting M := by
  rintro ⟨M,hAD,hmax,hFI⟩
  exact no_fi_mad_of_s_lt_ap hsep ⟨M,⟨hAD,hmax⟩,hFI⟩

example {A : Set (Set ℕ)} (hA : ADFamily A)
    (hs : R0.splittingNumber < almostDisjointSeparationNumber) :
    R0.FinIntersecting A ↔ #A < R0.splittingNumber :=
  finIntersecting_iff_card_lt_of_s_lt_ap hA hs

example (U : Set (Set ℕ)) (hc : #U < boundingNumber)
    (S : U → Set ℕ) (X : ℕ → Set ℕ) (hX : ∀ n, (X n).Infinite)
    (ht : ∀ a : U, ∀ n, (a.val ∩ X n).Infinite ↔ n ∈ S a) :
    ∃ C : R0.FinSequence ℕ, ∀ a : U, ∃ N, ∀ n ≥ N,
      (a.val ∩ C.block n).Nonempty ↔ n ∈ S a :=
  uniform_trace_coding U (bounding_of_card_lt hc) S X hX ht

#print axioms uniform_trace_coding
#print axioms no_fi_mad_of_s_lt_ap_and_b
#print axioms almostDisjointSeparationNumber_le_boundingNumber
#print axioms exists_fi_mad_of_CH
#print axioms exists_fi_mad_size_aleph_one_of_CH

-- CH is the only hypothesis. In particular, no recursion, positive-extension,
-- maximal-family existence, or FI-preservation result is assumed here.
example (hCH : (2 : Cardinal.{0}) ^ Cardinal.aleph0 = Cardinal.aleph 1) :
    ∃ M : Set (Set ℕ),
      (M.Infinite ∧ (∀ a ∈ M, a.Infinite) ∧
        ∀ a ∈ M, ∀ b ∈ M, a ≠ b → (a ∩ b).Finite) ∧
      (∀ Y : Set ℕ, Y.Infinite → ∃ a ∈ M, (Y ∩ a).Infinite) ∧
      (∀ C : R0.FinSequence ℕ, ∃ I : Set ℕ, I.Infinite ∧
        R0.Centered {t : Set ℕ | t.Infinite ∧ ∃ a ∈ M, t = I ∩ R0.trace C a}) ∧
      #M = Cardinal.aleph 1 := by
  obtain ⟨M, hM, hFI, hcard⟩ := exists_fi_mad_size_aleph_one_of_CH hCH
  exact ⟨M, hM.1, hM.2, hFI, hcard⟩

#print axioms Metatheory.relative_independence

-- This is the actual first-order sentence, with a proved membership semantics.
example {M : YesMetaZFC.SetTheory.Structure}
    (hExt : YesMetaZFC.SetTheory.Extensional M)
    (env : YesMetaZFC.Logic.FirstOrder.Env (Internal.FirstOrderBridge.toFirstOrder M) [] []) :
    YesMetaZFC.Logic.FirstOrder.Formula.satisfies env ModelInterface.existenceSentence ↔
      ∃ w A, Internal.Omega M.mem w ∧ Internal.MAD M.mem w A ∧ Internal.FI M.mem w A :=
  Internal.FirstOrderBridge.satisfies_fimad_sentence hExt env

-- BMZ's configuration is still an explicit input, not a model-existence claim.
example (hs : omegaSplittingNumber = Cardinal.aleph 1)
    (hd : dowNumber = (2 : Cardinal.{0}) ^ Cardinal.aleph0)
    (hc : (2 : Cardinal.{0}) ^ Cardinal.aleph0 = Cardinal.aleph 2) :
    ¬ ∃ A : Set (Set ℕ), MAD A ∧ R0.FinIntersecting A :=
  (consequences_of_bmz_configuration hs hd hc).2.2.2.2

#print axioms Internal.FirstOrderBridge.satisfies_fimad_sentence
#print axioms ModelInterface.independent_of_models
#print axioms finIntersecting_iff_memberwise
#print axioms consequences_of_bmz_configuration
#print axioms exists_fi_mad_of_a_lt_s
end FIMADAcceptance

section GuzmanChecks
open InfinitaryCombinatorics

/-- The branch has positive range, not merely infinitely many distinct
values or a range meeting one or several members infinitely often. -/
example : ∃ A : Set (Set ℕ), MAD A ∧ ∀ T : Set (List ℕ),
    [] ∈ T → (∀ ⦃s t⦄, t ∈ T → s <:+ t → s ∈ T) →
    (∀ s ∈ T, ¬ InIdeal A {n | n :: s ∈ T}) →
    ∃ x : ℕ → ℕ, (∀ n, Forcing.MadMiller.path x n ∈ T) ∧
      ∀ F : Set (Set ℕ), F.Finite → F ⊆ A → (range x \ ⋃ a ∈ F, a).Infinite := by
  obtain ⟨A,hA,h⟩ := Formalizations.Classics.Guzman.plus_ramsey_mad
  refine ⟨A,hA,fun T h0 down succ => ?_⟩
  obtain ⟨x,hx,ok⟩ := h.2 T ⟨h0,down,succ⟩
  exact ⟨x,hx,fun F fin sub bad => ok ⟨F,fin,sub,bad⟩⟩

example {D : Set (Set ℕ)}
    (sa : R0.splittingNumber ≤ MADTheory.almostDisjointnessNumber)
    (ha : R0.AlmostDisjoint D) (hc : D.Countable) :
    ∃ A, D ⊆ A ∧ MAD A ∧ #A = 𝔠 ∧
      (∀ s, ¬ InIdeal A s → ∃ a ∈ A, a ⊆ s) ∧
      ∀ T, MADTheory.PositiveBranching A T →
        ∃ x : ℕ → ℕ, (∀ n, Forcing.MadMiller.path x n ∈ T) ∧
          #{a ∈ A | a ⊆ range x} = 𝔠 := by
  obtain ⟨A,sub,hA,e,cs,pr⟩ := Formalizations.Classics.Guzman.extend_countable sa ha hc
  exact ⟨A,sub,hA,e,cs.2,fun _ => MADTheory.PlusRamsey.continuum_branch cs pr⟩

end GuzmanChecks

section GuzmanSeparationChecks
open InfinitaryCombinatorics

open Forcing in
example (sa : _root_.R0.splittingNumber ≤ MADTheory.almostDisjointnessNumber) :
    ∃ A : Set (Set ℕ), MAD A ∧ MADTheory.PlusRamsey A ∧
      (∃ w : ℕ → Sacks.Algebra, (⊤ : Sacks.Algebra) ≤ infiniteValue w ∧
        ∀ a ∈ A, (⊤ : Sacks.Algebra) ≤ finiteOn w a) ∧
      ¬ MADTheory.Laflamme A ∧ ¬ MADTheory.WeaklyTight A := by
  obtain ⟨A,ha,_,_,ram,_,⟨w,inf,miss⟩,lf,wt⟩ :=
    Formalizations.Classics.Guzman.simultaneous_separation sa
  exact ⟨A,ha,ram,⟨w,inf,fun a h => miss a (inIdeal_of_mem h)⟩,lf,wt⟩

end GuzmanSeparationChecks

section ClassicalChecks
open InfinitaryCombinatorics InfinitaryCombinatorics.Invariants
open InfinitaryCombinatorics.Formalizations.Classics
example : boundingNumber.IsRegular := bounding_regular
example : boundingNumber ≤ dominatingNumber.ord.cof := bounding_le_cof_dominating
example : boundingNumber ≤ reapingNumber := bounding_le_reaping
example : omegaSplittingNumber ≤ dominatingNumber := omegaSplitting_le_dominating
example : R0.splittingNumber ≤ dominatingNumber := splitting_le_dominating
example {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A) :
    InfinitaryCombinatorics.MAD A ↔
      ∀ U : ℕ → Set (ℕ ⊕ A), (∀ i, Psi.Open (U i)) → (∀ i, (U i).Nonempty) →
        ∃ p, ∀ V, Psi.Open V → p ∈ V → {i | (U i ∩ V).Nonempty}.Infinite :=
  Psi.mad_iff_pseudocompact ha
end ClassicalChecks

section RoitmanChecks
open InfinitaryCombinatorics.Invariants InfinitaryCombinatorics.MADTheory
open InfinitaryCombinatorics.Formalizations.Roitman

example (D : Set (ℕ → ℕ)) (hd : ∀ f : ℕ → ℕ, ∃ g ∈ D, ∃ N, ∀ n ≥ N, f n ≤ g n) (hs : #D = ℵ₁) :
    ∃ A : Set (Set ℕ), ((A.Infinite ∧ (∀ a ∈ A, a.Infinite) ∧
      ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a ∩ b).Finite) ∧
      ∀ x : Set ℕ, x.Infinite → ∃ a ∈ A, (x ∩ a).Infinite) ∧ #A = ℵ₁ :=
  dominating_to_mad hd hs

example (h : dominatingNumber = ℵ₁) : almostDisjointnessNumber = ℵ₁ :=
  a_eq_aleph_one_of_d_eq_aleph_one h

example (h : dominatingNumber = ℵ₁) :
    ∃ A : Set (Set ℕ), InfinitaryCombinatorics.MAD A ∧ #A = ℵ₁ ∧ ¬ R0.FinIntersecting A :=
  exists_nonFI_mad_of_d_eq_aleph_one h

#print axioms exists_nonFI_mad_of_d_eq_aleph_one
end RoitmanChecks

/-! Exercise the opt-in paper theorem on an actual original row scale. -/

namespace InfinitaryCombinatorics.PCF
open Set Cardinal PcfProject
universe u

example {I : Type u} {δ τ : Cardinal.{u}} [Nonempty (Point δ)]
    {a : I → Cardinal.{u}} {s : I → Point δ} {F : Point τ → Section a}
    (p : RowScale (stationBounded s) F) (hd : ℵ₀ ≤ δ) (ht : τ.IsRegular) (hl : δ < τ)
    (hr : ∀ i, (a i).IsRegular) (ha : ∀ i, δ < a i) :
    ∃ e, ∀ X : Set I, X ⊆ {i | e < s i} →
      ∀ g : Section (fun i : X => a i.val),
        PcfProject.Stationary {α | ∀ i : X, g i < F α i.val} := by
  obtain ⟨e, he⟩ := p.stationary_projection hd ht hl hr ha
  exact ⟨e, he⟩

end InfinitaryCombinatorics.PCF

namespace InfinitaryCombinatorics.Formalizations.CHBracket
open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project Cubical

-- 陈述见 Checks.Statements.CHBracket。以下短名在论文原命名空间解析。

#print axioms Cubical.MeasureAt.two
#print axioms Object.measurable_consistent
#print axioms Object.ProductModel.consistent
#print axioms Object.independence
#print axioms Object.question_undecided

#print axioms Object.LargeModels.complete
#print axioms Object.all_finite
#print axioms Object.measurable_full
#print axioms Object.finite_imp_zf
#print axioms Object.continuum_imp
#print axioms Object.measurable_finite_splits

#print axioms Plan.next_commutes
#print axioms Plan.limit_projects
#print axioms CS.charts
#print axioms CS.compatibleIso
#print axioms Object.iteration_exists
#print axioms Object.iteration_result

#print axioms Object.ch_homogeneous
#print axioms Object.strong_imp_notCH
#print axioms Object.ch_imp_finite
#print axioms Object.native_ch_zf
#print axioms Object.native_notCH_splits
#print axioms Object.question_iff_equivalence
#print axioms Object.equivalence_splits
#print axioms Object.binary_iff_notCH
#print axioms Object.measurable_sharp
#print axioms Object.IterationConclusion.binary
#print axioms Object.IterationConclusion.residues

#print axioms Object.over_zfc
#print axioms Object.positive_background
#print axioms Object.positive_question

#print axioms Object.Unordered.conversions
#print axioms Object.Unordered.independence
#print axioms Object.Unordered.sharp
#print axioms Object.Unordered.iteration

#print axioms Native.literal
#print axioms Native.literal_finite
#print axioms Native.literal_binary
#print axioms Native.binary_threshold
#print axioms Native.measurable_iff
#print axioms Native.independence

#print axioms Object.Unordered.finite_imp_class
#print axioms Object.Unordered.class_imp_negative
#print axioms Object.Unordered.reverse_ch
#print axioms Object.Unordered.threshold
#print axioms Object.Unordered.counterexample
#print axioms Object.Unordered.iteration_class
#print axioms Native.literal_residues

#print axioms Cubical.Ramsey.graphs
#print axioms Cubical.Ramsey.Measured.Prepared.trace
#print axioms Cubical.IsStronglyRamsey.hasHulls
#print axioms Object.ramsey_two
#print axioms Object.ramsey_independence
#print axioms Object.ramsey_undecided

#print axioms Object.ramsey_full
#print axioms Object.ramsey_finite_splits

#print axioms Object.ramsey_iteration

#print axioms Object.ramsey_equivalence
#print axioms Object.ramsey_sharp
#print axioms Object.ramsey_native

#print axioms Object.Unordered.ramsey_independence
#print axioms Object.Unordered.ramsey_counterexample
#print axioms Object.Unordered.ramsey_iteration

#print axioms Cubical.Ramsey.Reflection.Frame.los
#print axioms Cubical.MeasureAt.reflect
#print axioms Cubical.IsMeasurable.stronglyRamsey

#print axioms Cubical.Ramsey.SectionNine.hasHulls
#print axioms Cubical.Ramsey.LocalMeasures.hasHulls
#print axioms Object.Unordered.local_iteration
#print axioms Object.Unordered.sectionNine_independence

#print axioms Cubical.Ramsey.omegaOne_iff_filter
#print axioms Cubical.Ramsey.InternalPower.Source.los
#print axioms Cubical.Ramsey.sectionNine_of_strong
#print axioms Cubical.Ramsey.OmegaOneRamsey.sectionNine
#print axioms Cubical.IsMeasurable.all_sources
#print axioms Native.all_sources
#print axioms Object.Unordered.omegaOne_iteration
#print axioms Object.Unordered.omegaOne_independence
#print axioms Object.Unordered.filter_independence

#print axioms EdgeImages.uncountable_iff
#print axioms EdgeImages.question_on_pairs
#print axioms EdgeImages.strong_on_uncountable
#print axioms EdgeImages.finite_on_pairs
#print axioms EdgeImages.binary_on_pairs
#print axioms EdgeImages.residues_on_pairs
#print axioms Object.Joint.every_point
#print axioms Object.Joint.all_presentations
#print axioms Object.Joint.measurable
#print axioms Object.Joint.answer

-- One source and two actual set-generic extensions with the same ordinals.
section
open CountableModels CountableModels.SetForcing Cubical.Ramsey
open Cubical.Ramsey.Axiomatization Object

example {κ : Cardinal.{0}} : IsStronglyRamsey κ ↔ StrongMeasure κ :=
  stronglyRamsey_iff_measure

example {κ : Cardinal.{0}} : IsStronglyRamsey κ ↔ Supply κ (ClosedBelow κ) :=
  stronglyRamsey_iff_supply

example (U : ZFSet.{0}) : Model_d CountableModels.sets U ↔ ∃ W : World, W.U = U :=
  model_iff U

example : InfinitaryCombinatorics.Constructible.Universe.V.{0}.SatisfiesSentence
    hasStronglyRamsey ↔ ∃ κ : Cardinal.{0}, IsStronglyRamsey κ := Joint.stronglyRamsey_sentence

example {κ : Cardinal.{0}} (h : IsStronglyRamsey κ) :
    ∃ G M N : TransitiveModel, G.model.Models ZFC ∧
      G.model.Models (add hasStronglyRamsey ZFC) ∧
      Extends G M ∧ Extends G N ∧ Over G M ∧ Over G N ∧
      M.model.Models Joint.positive ∧ N.model.Models Joint.negative ∧
      ∀ x : ZFSet.{0}, x.IsOrdinal → (x ∈ M.V ↔ x ∈ N.V) := Joint.ground_and_extensions h

example {κ : Cardinal.{0}} (h : IsStronglyRamsey κ) :
    Consistent Joint.positive ∧ Consistent Joint.negative ∧
      Object.Splits Joint.common Unordered.strong ∧ Object.Splits ZFC Unordered.question := Joint.stronglyRamsey h

example {κ : Cardinal.{0}} (h : SectionNine κ) :
    Joint.Extensions ZFC := Joint.generic_sectionNine h

open Forcing.Boolean in
example {κ : Cardinal.{0}} [OrderBot (Stage κ)] (m : IsStronglyRamsey κ)
    (T : System.{0} (WithTop (Stage κ))) (it : CS.Iterates T (@Chip (Stage κ) _)) :
    Unordered.Bound κ (T.BA ⊤) ∧ (∀ φ, Joint.negative φ → Forcing.Boolean.sentence (T.BA ⊤) φ = ⊤) ∧
      ∀ b : T.BA ⊤, b ≠ ⊥ →
        ∃ U : Point (T.BA ⊤), U.holds b ∧ U.model.Models Joint.negative :=
  Joint.stronglyRamsey_presentations T it m

#print axioms InternalPower.Source.diagram
#print axioms InternalPower.Source.product_los
#print axioms InternalPower.Source.transfer
#print axioms Realized.stages
#print axioms Supply.shared
#print axioms CountableModels.SetForcing.Linked.extends_ground
#print axioms Joint.stronglyRamsey_sentence
#print axioms Joint.ground_and_extensions
#print axioms Joint.strong_answer
end

-- The forcing relation, order witnesses and syntactic transfers.
section
open CountableModels CountableModels.SetForcing Cubical.Ramsey
open Cubical.Ramsey.Axiomatization Object Forcing.Boolean

example {A : Type} [CompleteBooleanAlgebra A] (s : Sentence) (p : A) (n : p ≠ ⊥) :
    YesMetaZFC.Model.Forcing.Internal.Forces_d CountableModels.sets
      (SetForcing.carrier A) (SetForcing.order A) (SetForcing.carrier A) s.formula
      ⟨Fin.elim0,fun _ => SetForcing.carrier A⟩ (labels A p) ↔ p ≤ Forcing.Boolean.sentence A s :=
  force_iff s n

example (s : Sentence) : Consistent (add (forceable s) ZFC) → Consistent (add s ZFC) :=
  SetForcing.consistency

example : InfinitaryCombinatorics.Constructible.Universe.V.{0}.SatisfiesSentence
    (implies hasStronglyRamsey (Joint.both
      (forceable (Joint.both continuumTwo Unordered.strong))
      (forceable (Joint.both continuumTwo Unordered.finite)))) := Joint.strong_forces

example (h : Consistent (add (forceable (Joint.both continuumTwo Unordered.finite)) ZFC)) :
    Consistent Joint.positive ∧ Consistent Joint.negative ∧
      Object.Splits Joint.common Unordered.strong ∧ Object.Splits ZFC Unordered.question :=
  Joint.syntactic h

example {κ : Cardinal.{0}} (h : IsStronglyRamsey κ) :
    Consistent (add Joint.alternatives Joint.strongTheory) ∧
    (∃ G Y N : Structure.{1}, (∃ e : ℕ → G.Domain, Function.Surjective e) ∧
      G.Models Joint.strongTheory ∧ G.Models ZFC ∧ GenericExtension G Y ∧ GenericExtension G N ∧
      Y.Models Joint.positive ∧ N.Models Joint.negative) ∧ Joint.Separation :=
  Joint.strong_fork h

#print axioms SetForcing.Poset.comparison
#print axioms SetForcing.force_iff
#print axioms SetForcing.consistency
#print axioms Joint.strong_forces
#print axioms Joint.syntactic
#print axioms Joint.strong_fork
end

-- Arbitrary ground models and the pure source hypotheses.
section
open Cubical.Ramsey Cubical.Ramsey.Axiomatization Cubical.Ramsey.Relative
open Object CountableModels CountableModels.SetForcing

example : Derives ZFC Relative.inaccessibleConsequence := derive_inaccessible
example : Derives ZFC Relative.reduction := derive_reduction
example : Derives (add hasStronglyRamsey ZFC) hasSupply := Joint.derive_supply
example : Consistent (add hasStronglyRamsey ZFC) → Consistent (add hasSupply ZFC) :=
  Joint.consistent_supply

example {M : Structure.{1}} (z : M.Models ZFC) {k : M.Domain} (s : StrongAt_d M k) :
    let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))
    M.IsRegularCardinal I k ∧ M.IsStrongLimitCardinal I k ∧
      CountableSupply_d I k ∧ (∀ x, Light_d I k x →
        ∃ V, V_d I k V ∧ ∃ U D, Source_d M U k ∧ M.mem V U ∧ M.mem x U ∧ Measure_d M k U D) := by
  refine ⟨Relative.regular z s,Relative.strong_limit z s,weaken z (rich z s),?_⟩
  intro x h
  obtain ⟨V,b,W,v,m⟩ := with_rank z s h
  exact ⟨V,b,W.U,W.D,W.src,v,m,W.meas⟩

example : InfinitaryCombinatorics.Constructible.Universe.V.{0}.SatisfiesSentence hasSupply ↔
    ∃ κ : Cardinal.{0}, SectionNine κ := Joint.supply_sentence

example {κ : Cardinal.{0}} (h : SectionNine κ) :
    Joint.Extensions (add hasSupply ZFC) := Joint.supply_extensions h

example {κ : Cardinal.{0}} (h : IsStronglyRamsey κ) :
    Joint.Extensions (add hasSupply (add Joint.alternatives (add hasStronglyRamsey ZFC))) :=
  Joint.same_ground h

#print axioms Relative.derive_inaccessible
#print axioms Relative.derive_reduction
#print axioms Relative.cover
#print axioms Relative.with_rank
#print axioms Joint.derive_supply
#print axioms Joint.consistent_supply
#print axioms Joint.supply_sentence
#print axioms Joint.supply_forces
#print axioms Joint.same_ground
end

-- The ground builds both transitive ultrapowers and all four maps.
section
open Cubical.Ramsey.Relative Cubical.Ramsey.Axiomatization
open Object CountableModels.SetForcing

example : Derives ZFC towers := derive_towers

example {M : Structure.{1}} {k w : M.Domain} (W : Frame (S := M) k)
    (o : M.IsOmega w) (c : OmegaClosed_d (S := M) W.U w) :
    ∃ A : Power W.single, ∃ B : Power W.double, A.Diagram B := W.diagram o c

example {M : Structure.{1}} {k : M.Domain} {W : Frame (S := M) k}
    (A : Power W.single) (B : Power W.double) :
    B.secondSeed = A.firstImage ∧
    (∀ X, M.MemberSubset X k → (M.mem X W.U ↔ M.mem X A.U)) :=
  ⟨A.second_eq B,fun _ m => A.same_subsets m⟩

example (h : Consistent Joint.strongTheory) :
    ∃ M : Structure.{1}, M.Models Joint.strongTheory ∧ M.Models Joint.countableTheory ∧
      Enumerated M ∧ Diagrams M := Joint.consistent_diagrams h

#print axioms Frame.both_wf
#print axioms Index.los
#print axioms Power.product_los
#print axioms Power.same_subsets
#print axioms Power.diagram
#print axioms derive_towers
#print axioms Joint.consistent_diagrams
end

-- Inaccessibility, closure, internal arrays, and both failure tests.
section
open Cubical.Ramsey Cubical.Ramsey.Axiomatization Cubical.Ramsey.Relative
open Object CountableModels.SetForcing

example : Derives ZFC prepareAll := derive_preparation
example : Derives ZFC readyIff := derive_ready_iff
example : Derives Joint.strongTheory hasReady := Joint.strong_preparation
example : Consistent Joint.countableTheory ↔ Consistent Joint.preparedTheory :=
  Joint.consistent_ready_iff
example : Consistent Joint.strongTheory → Consistent Joint.preparedTheory := Joint.consistent_ready

example {M : Structure.{1}} {k w : M.Domain} {W : Frame (S := M) k}
    (A : Power W.single) (B : Power W.double)
    (o : M.IsOmega w) (c : OmegaClosed_d (S := M) W.U w) :
    OmegaClosed_d (S := M) A.U w ∧ OmegaClosed_d (S := M) B.U w :=
  A.both_countably_closed B o c

example {M : Structure.{1}} {k : M.Domain} {W : Frame (S := M) k}
    (A : Power W.single) (B : Power W.double) {n m : ℕ}
    (p : BinarySchema n) (ρ : Env W.X n) (q : BinarySchema m) (η : Env A.X m)
    (no : ∀ x, ∀ b : M.mem x A.firstImage, ¬ A.TestHit B p ρ q η x b) :
    ∃ L, M.mem L W.D ∧ ∀ i, M.mem i L ↔ M.mem i k ∧ ¬ A.TestRow p ρ q η i :=
  A.test_transfer B p ρ q η no

example : InfinitaryCombinatorics.Constructible.Universe.V.{0}.SatisfiesSentence hasReady ↔
    ∃ κ : Cardinal.{0}, SectionNine κ := Joint.prepared_sentence

#print axioms LocalMeasures.inaccessible
#print axioms Power.both_countably_closed
#print axioms Power.bounded_array
#print axioms Power.test_transfer
#print axioms derive_preparation
#print axioms derive_ready_iff
#print axioms Joint.consistent_ready
#print axioms Joint.prepared_extensions
end

-- The interleaved iteration, its actual quotients and its cardinal bounds.
section
open Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open Object CountableModels.SetForcing InfinitaryCombinatorics.CountableSupport

example : Derives ZFC allRows := derives_rows
example : Consistent Joint.strongTheory →
    ∃ M : Structure.{1}, M.Models Joint.strongTheory ∧ M.Models Joint.preparedTheory ∧
      Nonempty (Joint.Mixed M) := Joint.consistent_mixed
example : Consistent Joint.countableTheory →
    ∃ M : Structure.{1}, M.Models Joint.countableTheory ∧ Nonempty (Joint.Mixed M) :=
  Joint.countable_mixed
example {M : Structure.{1}} (A : Joint.Mixed M) : GenericExtension M A.N := A.extension
example {M : Structure.{1}} (A : Joint.Mixed M) :
    A.N.IsHartogsNumber (pairing A.map.zfc) (A.e A.P.X) (A.e A.P.ω) := A.map.first
example {M : Structure.{1}} (A : Joint.Mixed M) {a : A.N.Domain} (ha : a ∈ A.e A.length) :
    A.N.CardinalLessOrEqual (pairing A.map.zfc) a (A.e A.P.X) := A.collapsed ha

#print axioms Alternating.derives_rows
#print axioms Run.block
#print axioms Run.fresh
#print axioms Run.lower
#print axioms Run.surject
#print axioms Run.second
#print axioms Run.continuum
#print axioms Joint.consistent_mixed
#print axioms Joint.via_mixed
end

-- A ZFC proof at every inaccessible length. The coloring step is separate.
section
open Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open Object CountableModels.SetForcing InfinitaryCombinatorics.CountableSupport

example : Derives ZFC iteration := derives_iteration
example : Derives Joint.preparedTheory (forceable continuumTwo) := Joint.prepared_continuum
example : Derives Joint.strongTheory (forceable continuumTwo) := Joint.strong_continuum
example : Consistent Joint.strongTheory →
    ∃ (M : Structure.{1}) (A : Joint.Mixed M), M.Models Joint.strongTheory ∧
      M.Models Joint.preparedTheory ∧ GenericExtension M A.N ∧ A.N.Models Joint.common :=
  Joint.consistent_continuum
example {M : Structure.{1}} (A : Joint.Mixed M) :
    A.N.IsRegularCardinal (pairing A.map.zfc) (A.e A.length) := A.regular
example {M : Structure.{1}} (A : Joint.Mixed M) :
    A.N.IsHartogsNumber (pairing A.map.zfc) (A.e A.length) (A.e A.P.X) := A.second
example {M : Structure.{1}} (A : Joint.Mixed M) : A.N.Models Joint.common := A.common_model
example : (∀ {M : Structure.{1}} (A : Joint.Mixed M), A.Colors) →
    Derives Joint.preparedTheory (forceable Joint.noGoal) := Joint.derive_of_colors

#print axioms Run.short_rows
#print axioms Run.chain
#print axioms Run.cover
#print axioms Run.omega_two
#print axioms Run.values
#print axioms derives_iteration
#print axioms Run.every_generic
#print axioms Joint.strong_continuum
#print axioms Joint.consistent_continuum
#print axioms Joint.via_colors
end

-- Two different copies of the first forcing inside the second one.
section
open Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open Object CountableModels.SetForcing
variable {M : Structure.{1}} {k w : M.Domain} (T : Cuts.Lifted M k w)
example (p : M.Domain) : T.ground.Has p ↔ T.first.Level k p := T.lower p
example (p : M.Domain) : T.first.Has p ↔ T.second.Level T.κ₁ p := T.upper p
example {p a} (m : T.first.Has p) (g : T.first.Cut k p a) :
    T.second.Cut T.κ₁ (T.σ p) a := T.σ_restrict m g
example (C : T.Tables) : C.marking.Identifies k := C.identifies
example (A : Joint.Mixed M) : A.Marked := A.marked
example : Consistent Joint.strongTheory →
    ∃ (N : Structure.{1}) (A : Joint.Mixed N), N.Models Joint.strongTheory ∧
      N.Models Joint.preparedTheory ∧ GenericExtension N A.N ∧ A.N.Models Joint.common ∧
      A.Marked := Joint.consistent_cuts

#print axioms Run.lifted
#print axioms Cuts.Lifted.σ_restrict
#print axioms Cuts.Lifted.hat_cut
#print axioms Cuts.Lifted.Tables.marking
#print axioms Joint.consistent_cuts
end

-- Boolean maps with all their cuts in a single ground.
section
open Cubical.Ramsey.Relative.Alternating.Cuts Object CountableModels.SetForcing
variable {M : Structure.{1}} {k w : M.Domain} (T : Lifted M k w) (C : T.Tables)
example : Nonempty (Hom C.marking) := C.hom
example (π : Hom C.marking) {d p X U V} (t : C.marking.Maps d p)
    (a : C.source.Value d X) (b : C.target.Value p U) (u : π.Maps U V) :
    M.MemberSubset X V := π.inequality t a b u
example (π : Hom C.marking) {d p U V} (t : C.marking.Maps d p)
    (a : π.Maps U V) (b : C.target.Early k U) : M.mem d V ↔ M.mem p U :=
  π.initial C.begin_mem C.identifies t a b
example (A : Joint.Mixed M) : A.Homomorphisms := A.homomorphisms
example : Consistent Joint.strongTheory →
    ∃ (N : Structure.{1}) (A : Joint.Mixed N), N.Models Joint.strongTheory ∧
      N.Models Joint.preparedTheory ∧ GenericExtension N A.N ∧ A.N.Models Joint.common ∧
      A.Homomorphisms := Joint.consistent_homomorphisms
#print axioms Marking.coherent
#print axioms Marking.hom
#print axioms Hom.pr_inequality
#print axioms Lifted.Tables.hom
#print axioms Joint.consistent_homomorphisms
end

-- All internal finite assignment trees, over the same earlier generic.
section
open Cubical.Ramsey.Relative.Alternating.Cuts Object CountableModels.SetForcing
variable {M : Structure.{1}} {k w : M.Domain} (T : Lifted M k w) (C : T.Tables)
example : C.target.Closed T.D.U := C.target_closed
example (π : Hom C.marking) : C.AllFiniteTrees π := C.all_finite_trees π
example (A : Joint.Mixed M) : A.Assignments := A.assignments
example : Consistent Joint.strongTheory →
    ∃ (N : Structure.{1}) (A : Joint.Mixed N), N.Models Joint.strongTheory ∧
      N.Models Joint.preparedTheory ∧ GenericExtension N A.N ∧ A.N.Models Joint.common ∧
      A.Assignments := Joint.consistent_assignments
#print axioms Hom.finite_meet
#print axioms Lifted.Tables.common
#print axioms Joint.consistent_assignments
end

-- From each internal colouring to an actual partition in the same ground.
section
open Cubical.Ramsey.Relative.Alternating.Cuts Object CountableModels.SetForcing
variable {M : Structure.{1}} (A : Joint.Mixed M) {d : M.Domain} {c : A.N.Domain}
example : A.Palettes := A.palettes
example (t : A.Setup d c) : t.C.source.Partition d t.H := t.partition
example (t : A.Setup d c) : t.Wins →
    Thin_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (ZF.modelsKP (ZFC.models_zf_l A.map.zfc))) (A.e d) (A.e A.P.X) (A.e A.length) c := t.thin
example : Consistent Joint.strongTheory →
    ∃ (N : Structure.{1}) (A : Joint.Mixed N), N.Models Joint.strongTheory ∧
      N.Models Joint.preparedTheory ∧ GenericExtension N A.N ∧ A.N.Models Joint.common ∧
      A.Palettes := Joint.consistent_palettes

#print axioms Hom.finite_join
#print axioms Lifted.Tables.continuations
#print axioms Joint.consistent_palettes
#print axioms Joint.derive_of_selection
end

-- Independent products of root quotients, as sets in the actual extension.
section
open Cubical.Ramsey.Relative.Alternating.Cuts Object CountableModels.SetForcing
variable {M : Structure.{1}} {A : Joint.Mixed M} {d : M.Domain} {c : A.N.Domain}
example (t : A.Setup d c) : ∃ P : t.Product, ∃ H, P.Complete H := t.quotient
example (t : A.Setup d c) (P : t.Product) {H} (g : P.Graph H) :
    Independent.Partition_d (S := A.N) (A.e d) P.B P.V H := P.partition g
example : Consistent Joint.strongTheory →
    ∃ (N : Structure.{1}) (X : Joint.Mixed N), N.Models Joint.strongTheory ∧
      N.Models Joint.preparedTheory ∧ GenericExtension N X.N ∧ X.N.Models Joint.common ∧
      X.Quotients := Joint.consistent_quotients
#print axioms Lifted.Tables.Roots.compatible
#print axioms Lifted.Tables.Roots.test
#print axioms Joint.consistent_quotients
end

-- A single ground measure set for simultaneous finite constraints.
section
open Cubical.Ramsey.Relative.Alternating.Cuts Object CountableModels.SetForcing
variable {M : Structure.{1}} {A : Joint.Mixed M} {d : M.Domain} {c : A.N.Domain}
example (t : A.Setup d c) (P : t.Product) : ∃ H, P.Transfers H := P.transfers
example : Consistent Joint.strongTheory →
    ∃ (N : Structure.{1}) (X : Joint.Mixed N), N.Models Joint.strongTheory ∧
      N.Models Joint.preparedTheory ∧ GenericExtension N X.N ∧ X.N.Models Joint.common ∧
      X.Transfer := Joint.consistent_transfer
#print axioms Lifted.Tables.Pattern.all_nodes
#print axioms Lifted.Tables.Pattern.single
#print axioms Joint.consistent_transfer
end

-- Internal closure and intersection with the same strongly Ramsey witness.
section
open Cubical.Ramsey.Relative.Alternating Object CountableModels.SetForcing
variable {M : Structure.{1}} {A : Joint.Mixed M} {d : M.Domain} {c : A.N.Domain}
example (t : A.Setup d c) (h : t.Closed) :
    LargeSets_d (InfinitaryCombinatorics.CountableSupport.pairing A.map.zfc) (A.e A.length) (A.e A.P.X) (A.e t.T.W.D) := t.large_sets h
example : Consistent Joint.strongTheory →
    ∃ (N : Structure.{1}) (B : Joint.Mixed N), N.Models Joint.strongTheory ∧
      GenericExtension N B.N ∧ B.N.Models Joint.common ∧ B.Strong ∧ B.FullTransfer :=
  Joint.consistent_measure
#print axioms Joint.Mixed.Setup.large_sets
#print axioms Joint.Mixed.array_bound
#print axioms Joint.consistent_measure
#print axioms Joint.derive_closed
end

-- Reflection using a list chosen in the extension.
section
open Cubical.Ramsey.Relative.Alternating.Cuts Object InfinitaryCombinatorics.CountableSupport
variable {M : Structure.{1}} {A : Joint.Mixed M} {d : M.Domain} {c : A.N.Domain}
example (t : A.Setup d c) (P : t.Product) (h : t.Closed) (D : t.T.M₀.X.Domain) :
    Cubical.Ramsey.Relative.Alternating.Cuts.Reflection.Reflects_d (pairing A.map.zfc) (A.e A.length) (A.e A.P.X) (A.e t.T.W.D)
      P.G P.Q (A.e t.T.first.R) (A.e D.val) (A.e (t.T.A.j D).val) := P.reflects D h
#print axioms Lifted.Tables.Roots.reflect
#print axioms Joint.Mixed.Setup.Product.reflects
#print axioms Joint.Mixed.Setup.Product.select
end

-- Open clauses with arbitrary new alternatives involving the actual edge colors.
section
open Cubical.Ramsey.Relative.Alternating Object CountableModels.SetForcing
variable {M : Structure.{1}} {A : Joint.Mixed M} {d : M.Domain} {c : A.N.Domain}
example (t : A.Setup d c) (P : t.Product) (h : t.Closed) :
    ∃ H, P.Transfers H ∧ ∀ Y, M.mem Y t.T.A.U → ∃ X, P.Columns H Y X := P.all_clauses h
example : Consistent Joint.strongTheory →
    ∃ (N : Structure.{1}) (B : Joint.Mixed N), N.Models Joint.strongTheory ∧
      GenericExtension N B.N ∧ B.N.Models Joint.common ∧ B.Strong ∧ B.Clauses :=
  Joint.consistent_clauses
#print axioms Cuts.Lifted.labels
#print axioms Joint.Mixed.Setup.Product.vertex
#print axioms Joint.consistent_clauses
end

-- New open generators and bounded capture in the original iteration.
section
open Cubical.Ramsey.Relative.Alternating Object CountableModels.SetForcing
variable {M : Structure.{1}} {A : Joint.Mixed M} {d : M.Domain} {c : A.N.Domain}
example (t : A.Setup d c) (P : t.Product) (h : t.Closed) : ∃ H, P.Readings H := P.readings h
example {X} {Z : A.N.Domain} (s : A.SmallFamily Z) (v : A.N.MemberSubset Z (A.e X)) :
    A.Early Z := A.small_data s v
#print axioms Joint.Mixed.Setup.Product.generators
#print axioms Joint.consistent_open_tests
#print axioms Joint.Mixed.capture
end

-- One genuine Sacks step after the two sign tables and the graph have appeared.
section
open Cubical.Ramsey.Relative.Alternating Object CountableModels.SetForcing
open InfinitaryCombinatorics.CountableSupport
variable {M : Structure.{1}} (A : Joint.Mixed M) {K L : M.Domain} {c d : A.N.Domain}
example (m : SmallSet_d (pairing A.P.z) A.length K) (u : A.GroundTests L)
    (h : A.Signed K L c d) :
    Thin_d (pairing A.map.zfc) d (A.e A.P.X) (A.e A.length) c := A.select m u h
#print axioms Last.thin
#print axioms Last.perfect
#print axioms Joint.Mixed.Stage.SacksStep.many
#print axioms Joint.Mixed.signed_colors
end

-- Narrow traces for new functions on the internal omega.
section
open Cubical.Ramsey.Relative.Alternating Object CountableModels.SetForcing
open InfinitaryCombinatorics.CountableSupport
variable {M : Structure.{1}} {A : Joint.Mixed M} {Y i : M.Domain} (t : A.Stage i)
example (s : Narrow.Stock_d (pairing A.P.z) A.P.ω Y) :
    Narrow.Traces_d (pairing t.map.zfc) (t.e A.P.ω) (t.e Y) := t.sacks_property s
#print axioms Run.decompose
#print axioms Run.sacks_property
#print axioms Joint.Mixed.Stage.sacks_property
end

-- Ground tests for any bounded initial extension and the remaining sign tables.
section
open Cubical.Ramsey.Relative.Alternating Object CountableModels.SetForcing
open InfinitaryCombinatorics.CountableSupport
variable {M : Structure.{1}} (A : Joint.Mixed M)
example : ∃ K L, SmallSet_d (pairing A.P.z) A.length K ∧ A.GroundTests L ∧
    Last.Base (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e K) (A.e L) := A.tests
#print axioms Fan.greedy
#print axioms Fan.Schedule.subtree
#print axioms Fan.Guest.tests
#print axioms Joint.consistent_tests
#print axioms Joint.via_signed
end

-- Vertex recursion in the extension. The graded order only needs fusion over its own ω.
section
open Cubical.Ramsey.Relative.Alternating Object CountableModels.SetForcing InfinitaryCombinatorics.CountableSupport
variable {M : Structure.{1}} {A : Joint.Mixed M} {d K L : M.Domain} {c : A.N.Domain}

example (t : A.Setup d c) (h : t.Closed)
    (base : Last.Base (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e K) (A.e L))
    (p : t.HasPools K L) : A.Signed K L c (A.e d) := t.signed_of_pools h base p

example (u : Joint.PoolSelection) (s : Consistent Joint.strongTheory) : Joint.Separation :=
  Joint.via_pools u s

#print axioms Pool.solve
#print axioms Pool.common
#print axioms Pool.construct
#print axioms Pool.signed
#print axioms Joint.derive_pools
end

-- Simultaneous reflection of sign constraints and edge colors for the actual quotient.
section
open Cubical.Ramsey.Relative.Alternating Object CountableModels.SetForcing
open InfinitaryCombinatorics.CountableSupport
variable {M : Structure.{1}} {A : Joint.Mixed M} {d K L : M.Domain} {c H : A.N.Domain}

example (t : A.Setup d c) (P : t.Product) (h : t.Closed) (g : P.Graph H)
    (b : Last.Base (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e K) (A.e L))
    (s : P.HasStates H K L) : A.Signed K L c (A.e d) :=
  t.signed_of_pools h b (P.pools_of_states h g b s)

example (s : Joint.StateSelection) (h : Consistent Joint.strongTheory) : Joint.Separation :=
  Joint.via_states s h

#print axioms Joint.Mixed.Setup.Product.separated_columns
#print axioms Pool.reflect
#print axioms Pool.realize
#print axioms Joint.derive_states
end

-- Backwards induction and transfer for the one-vertex step.
section
open Cubical.Ramsey.Relative.Alternating Object CountableModels.SetForcing
open InfinitaryCombinatorics.CountableSupport
variable {M : Structure.{1}} {A : Joint.Mixed M} {d K L : M.Domain} {c H : A.N.Domain}

example (t : A.Setup d c) (P : t.Product) (h : t.Closed) (g : P.Graph H)
    (b : Last.Base (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e K) (A.e L))
    (s : P.HasFronts H K L) : A.Signed K L c (A.e d) := P.signed_of_fronts h b g s

example (s : Joint.FrontSelection) (h : Consistent Joint.strongTheory) : Joint.Separation :=
  Joint.via_fronts s h

#print axioms Cuts.Packing.build
#print axioms Cuts.Lifted.Tables.Pattern.completed
#print axioms Joint.Mixed.Setup.Product.step_of_charts
#print axioms Joint.Mixed.Setup.Product.signed_of_fronts
#print axioms Joint.derive_fronts
end

-- Amalgamation in the actual iteration and in both copies.
section
open Cubical.Ramsey.Relative.Alternating Object
variable {M : Structure.{1}} {A : Joint.Mixed M} {d : M.Domain} {c : A.N.Domain}

example (t : A.Setup d c) :
    t.T.ground.Combines ∧ t.T.first.Combines ∧ t.T.second.Combines :=
  t.amalgamation

#print axioms Blend.amalgamate
#print axioms Cuts.Presentation.combines
#print axioms Cuts.Filtration.join_over
#print axioms Joint.Mixed.Setup.join_over
end

-- The actual first Sacks split and simultaneous strengthening.
section
open Cubical.Ramsey.Relative.Alternating Object
variable {M : Structure.{1}} {A : Joint.Mixed M} {d : M.Domain} {c : A.N.Domain}

example (t : A.Setup d c) :
    ∃ j, M.mem j t.T.κ₁ ∧ M.SuccessorOf j A.length ∧ t.T.first.Flexible A.length j :=
  t.first_split

#print axioms Blend.Transition.join
#print axioms Cuts.Presentation.flexible
#print axioms Joint.Mixed.Setup.first_split
#print axioms Joint.Mixed.Setup.Product.two_extensions
#print axioms Joint.Mixed.Setup.Product.root_equiv
#print axioms Pool.realize
end

-- Internal Sacks fusion over the model's own natural numbers.
section
open Cubical.Ramsey.Relative.Alternating
open InfinitaryCombinatorics.CountableSupport
variable {S : Structure.{1}} (Z : S.Models ZFC) {w B X A T E : S.Domain}

example (hw : S.IsOmega w) (o : BinaryTree.Order (pairing Z) w B X A T false)
    (h : S.MemberSubset E A) (f : Protected.Stable_d (pairing Z) w B E) :
    ∃ x, S.mem x A ∧ (∀ y, S.mem y x ↔ ∀ q, S.mem q E → S.mem y q) ∧
      Protected.Limit_d (pairing Z) w B E x :=
  Protected.fusion Z hw o h f

#print axioms Protected.sequence
#print axioms Protected.sides_unique
#print axioms Protected.descend
#print axioms Protected.ascend_join
#print axioms Protected.glue
end

-- Successor rows over an arbitrary enumerated ground.
section
open Cubical.Ramsey.Relative.Alternating
variable {S : Structure.{1}} {i B R D V m n p q r p' q' r' : S.Domain}
variable (J : Blend.Transition S i B R D V)

example (sacks : J.SacksFiber) (d : S.SuccessorOf n m)
    (l : J.Duo p q r) (k : J.Duo p' q' r') :
    J.Guard n p p' ↔ J.Guard m q q' ∧ J.Guard m r r' :=
  J.guard_succ sacks d l k

#print axioms Blend.Transition.ordered
#print axioms Blend.Transition.restore
#print axioms Blend.Transition.guard_succ
#print axioms Blend.Transition.guard_cover
#print axioms Blend.layer
end

-- The graded relations are captured together with the coloring.
section
open Object
variable {M : Structure.{1}} {A : Joint.Mixed M} {d : M.Domain} {c : A.N.Domain}

example (h : A.Strong) : A.GradedTests := A.graded_tests h

example {t : A.Setup d c} (g : t.GradingData) :
    ∃ j, A.N.mem j (A.e t.T.κ₁) ∧ A.N.SuccessorOf j (A.e A.length) ∧
      g.actual.Rules (A.e A.length) j :=
  g.first_successor

#print axioms Cubical.Ramsey.Relative.Alternating.Cuts.Grading.gradeSystem
#print axioms Joint.Mixed.graded_setup
#print axioms Joint.consistent_graded
#print axioms Joint.derive_graded
#print axioms Joint.via_graded
end

-- Internal fusion in all three filtrations, with sequences quantified in M.
section
open Object Cubical.Ramsey.Relative.Alternating
variable {M : Structure.{1}} {A : Joint.Mixed M} {d : M.Domain} {c : A.N.Domain}

example {t : A.Setup d c} (g : t.GradingData) (h : t.Coded g) :
    t.T.first.Counted A.P.ω ∧ g.source.Fusion ∧ g.first.Fusion ∧ g.second.Fusion :=
  ⟨(t.fusing h).support₁,(t.fusing h).base,(t.fusing h).first,(t.fusing h).second⟩

#print axioms Blend.Transition.sacks_bound
#print axioms Blend.collapse_transition
#print axioms Cuts.Grading.fusion
#print axioms Joint.Mixed.Setup.fusing
end

-- A finite predense decision preserving every specified splitting level.
section
open Cubical.Ramsey.Relative.Alternating
open Object
variable {M : Structure.{1}} {A : Joint.Mixed M} {d : M.Domain} {c : A.N.Domain}

example {t : A.Setup d c} (g : t.GradingData) (h : t.Coded g) :
    g.first.Intervals ∧ g.actual.Intervals :=
  t.intervals h

#print axioms Protected.interval
#print axioms Cuts.Grades.mask_induction
#print axioms Cuts.Grades.save_up
#print axioms Joint.Mixed.Setup.decide
#print axioms Joint.Mixed.Setup.patch_root
end

-- Fusion of a sequence read modulo the initial generic.
section
open Cubical.Ramsey.Relative.Alternating Cuts Cuts.ReadingRows
variable {M : Structure.{1}} {π : Filtration M} {w α F : M.Domain} {G : M.Domain → Prop}

example {g : Grades π w} (f : RootFilter π α G) (h : Chain g α G F) :
    ∃ a, G a ∧ Readout g α F a :=
  f.readout h

#print axioms Cuts.Grades.Agenda.fuse
#print axioms Cuts.ReadingRows.Readout.bound
#print axioms Cuts.ReadingRows.RootFilter.fuse
end

-- The extension may contain new sequences of representatives.
section
open Cubical.Ramsey.Relative.Alternating
open Object
variable {M : Structure.{1}} {A : Joint.Mixed M} {d : M.Domain} {c : A.N.Domain}

example {t : A.Setup d c} (P : t.Product) (g : t.GradingData) (h : t.Coded g) :
    P.system.Fusion g.actual :=
  P.quotient_fusion h

#print axioms Cuts.TailSystem.keep_interval
#print axioms Joint.Mixed.Setup.Product.sequence_table
#print axioms Joint.Mixed.Setup.Product.quotient_fusion
end

-- Unconditional construction of the graded order, followed by a conditional reduction.
section
open Cubical.Ramsey.Relative.Alternating Object CountableModels.SetForcing
open InfinitaryCombinatorics.CountableSupport
variable {M : Structure.{1}} {A : Joint.Mixed M} {d : M.Domain} {c : A.N.Domain}

example {t : A.Setup d c} (P : t.Product) (g : t.GradingData) (h : t.Coded g)
    {B} (m : A.N.mem B P.Q) :
    ∃ Q R H, P.system.Board g.actual B Q R H ∧
      Pool.Graded (pairing A.map.zfc) (A.e A.P.ω) Q R :=
  P.graded_states h m

#print axioms Cuts.TailSystem.Board.graded
#print axioms Joint.Mixed.Setup.Product.state_budget
#print axioms Joint.Mixed.Setup.Product.has_fronts
#print axioms Joint.derive_finite
#print axioms Joint.via_finite
end

-- A pointwise density test suffices for all protected front requests.
section
open Cubical.Ramsey.Relative.Alternating Object CountableModels.SetForcing
variable {M : Structure.{1}} {A : Joint.Mixed M} {d K L : M.Domain} {c H : A.N.Domain}

example {t : A.Setup d c} (P : t.Product) (g : t.GradingData) (u : t.Coded g)
    (l : P.DenseLabels H K L) : P.FiniteFronts g H K L :=
  P.finite_of_dense u l

example (e : Joint.DenseSelection) (h : Consistent Joint.strongTheory) : Joint.Separation :=
  Joint.via_dense e h

#print axioms Cuts.Grades.Branches.Numbering.Diagram.grafts
#print axioms Cuts.TailSystem.resolve
#print axioms Joint.Mixed.Setup.Product.terminal_pattern
#print axioms Joint.derive_dense
#print axioms Joint.via_dense
end

-- Simultaneous reading of the quotient product on an internal finite array.
section
open Cubical.Ramsey.Relative.Alternating Cuts Cuts.Arrays
open InfinitaryCombinatorics.CountableSupport
variable {S : Structure.{1}} {π : Filtration S} {τ : TailSystem π}
variable {w B V d H X J F : S.Domain}

example (hw : S.IsOmega w) (sq : Independent.Square (S := S) τ.Q π.R B V)
    (e : Independent.Partition_d (S := S) d B V H) (axes : Axes τ X J) (h : Sync τ X J F)
    (fin : Finite_d (pairing π.z) w X) :
    ∃ G, Sync τ X J G ∧ Improves π F G ∧ Ready_d (S := S) τ.α H J G :=
  read_level hw sq e axes h fin

#print axioms Cuts.Arrays.refine_pair
#print axioms Cuts.Arrays.decide_pair
#print axioms Cuts.Arrays.read_level
end

-- An internal continuous coloring and the quotient tree witnessing its decisions.
section
open Cubical.Ramsey.Relative.Alternating Object CountableModels.SetForcing
variable {M : Structure.{1}} {A : Joint.Mixed M} {d : M.Domain} {c H : A.N.Domain}

example {t : A.Setup d c} (P : t.Product) (g : t.GradingData) (u : t.Coded g)
    (e : P.Complete H) :
    ∃ p K T C, Cuts.Arrays.ReadingTree P.system g.actual H p K T ∧
      Cuts.Arrays.Represents (S := A.N) (A.e A.P.ω) (A.e A.length) H K T C ∧
      Cuts.Arrays.Continuous (S := A.N) (A.e A.P.ω) (A.e A.length) K (A.e d) C :=
  P.continuous_reading u e

#print axioms Cuts.Arrays.Series.changes
#print axioms Cuts.Arrays.ReadingTree.comparable
#print axioms Cuts.Arrays.ReadingTree.coherent
#print axioms Joint.Mixed.Setup.Product.continuous_reading
end

-- Fusion realizes every synchronized splitting tree with recurrent support.
section
open Cubical.Ramsey.Relative.Alternating Object CountableModels.SetForcing
variable {M : Structure.{1}} {A : Joint.Mixed M} {d : M.Domain} {c : A.N.Domain}

example {t : A.Setup d c} (P : t.Product) (g : t.GradingData) (u : t.Coded g)
    {K T o p} (tree : Cuts.Arrays.SplittingTree P.system g.actual K T)
    (empty : ∀ z, ¬ A.N.mem z o) (start : Cuts.Arrays.Node_d (S := A.N) T o o p) :
    ∃ q, Cuts.Arrays.Realizes P.system (A.e A.P.ω) T q ∧ t.successorOrder.Le q p :=
  P.realize_tree u tree empty start

#print axioms Cuts.Arrays.SplittingTree.stable_aggregate
#print axioms Cuts.Arrays.SplittingTree.sequence
#print axioms Cuts.Arrays.SplittingTree.realize
#print axioms Joint.Mixed.Setup.Product.realize_tree
end

-- A single condition realizes all depths of any internal order-preserving pruning.
section
open Cubical.Ramsey.Relative.Alternating Object CountableModels.SetForcing
variable {M : Structure.{1}} {A : Joint.Mixed M} {d : M.Domain} {c H : A.N.Domain}

example {t : A.Setup d c} (P : t.Product) (g : t.GradingData) (u : t.Coded g)
    {p K T Z} (v : Cuts.Arrays.ReadingTree P.system g.actual H p K T)
    (h : Cuts.Arrays.Pruning (S := A.N) t.successorOrder.k (A.e A.P.ω) K K Z) :
    ∃ r, Cuts.Arrays.Inside P.system (A.e A.P.ω) T Z r ∧ t.successorOrder.Le r p :=
  P.force_image u v h

#print axioms Cuts.Arrays.ReadingTree.divergence
#print axioms Cuts.Arrays.ReadingTree.subtree
#print axioms Cuts.Arrays.ReadingTree.force_composite
#print axioms Joint.Mixed.Setup.Product.product_reading
end

-- One ordered color pair works simultaneously on any finite sublist of one class.
section
open Cubical.Ramsey.Relative.Alternating Object CountableModels.SetForcing
open Cuts.Arrays.Selection
variable {M : Structure.{1}} {A : Joint.Mixed M} {d : M.Domain} {c H : A.N.Domain}

example {t : A.Setup d c} (P : t.Product) (g : t.GradingData) (u : t.Coded g)
    (e : P.Complete H) :
    ∃ p K T C X Y J G, Cuts.Arrays.ReadingTree P.system g.actual H p K T ∧
      Cuts.Arrays.Represents (S := A.N) (A.e A.P.ω) (A.e A.length) H K T C ∧
      Cuts.Arrays.Continuous (S := A.N) (A.e A.P.ω) (A.e A.length) K (A.e d) C ∧
      Cuts.Arrays.Selection.Coordinates (S := A.N) (A.e A.P.ω) t.successorOrder.k (A.e A.length) K X Y ∧
      UniformTails A.map.zfc (A.e A.P.ω) X Y K (A.e A.length) (A.e d) C J G :=
  P.uniform_cover u e

#print axioms Cuts.Arrays.Selection.Maximal.finite_cover
#print axioms Cuts.Arrays.Selection.Maximal.simultaneous
#print axioms Cuts.Arrays.Selection.rectangles
#print axioms Joint.Mixed.Setup.Product.uniform_cover
end

-- The same class supports both common first-coordinate splits and synchronized tail copies.
section
open Cubical.Ramsey.Relative.Alternating Object CountableModels.SetForcing
open Cuts.Arrays.Selection
variable {M : Structure.{1}} {A : Joint.Mixed M} {d : M.Domain} {c H : A.N.Domain}

example {t : A.Setup d c} (P : t.Product) (g₀ : t.GradingData) (u : t.Coded g₀)
    (e : P.Complete H) :
    ∃ p K T C X Y, Cuts.Arrays.ReadingTree P.system g₀.actual H p K T ∧
      Cuts.Arrays.Represents (S := A.N) (A.e A.P.ω) (A.e A.length) H K T C ∧
      ∀ D, ∃ R n s a b, A.N.mem a (A.e d) ∧ A.N.mem b (A.e d) ∧
        RichSplits A.map.zfc (A.e A.P.ω) t.successorOrder.k (A.e A.length) D K X Y C R n s a b :=
  P.configurations u e

#print axioms Cuts.Arrays.Selection.saturate
#print axioms Cuts.Arrays.Selection.Coordinates.avoid_all
#print axioms Cuts.Arrays.Selection.Specifications.rich
#print axioms Joint.Mixed.Setup.Product.configurations
end

-- Both directions are decided in a fixed pair of colors at every first-axis divergence.
section
open Cubical.Ramsey.Relative.Alternating Object CountableModels.SetForcing
open Cuts.Arrays Cuts.Arrays.Selection
variable {M : Structure.{1}} {A : Joint.Mixed M} {d : M.Domain} {c H : A.N.Domain}

example {t : A.Setup d c} (P : t.Product) (g₀ : t.GradingData) (u : t.Coded g₀)
    (e : P.Complete H) :
    ∃ p K T, ReadingTree P.system g₀.actual H p K T ∧
      ∀ D, Cuts.Arrays.Selection.Input (S := A.N) (A.e A.P.ω) t.successorOrder.k D K →
        ∃ a b Z, A.N.mem a (A.e d) ∧ A.N.mem b (A.e d) ∧
          GoodTree (S := A.N) t.successorOrder.k (A.e A.P.ω) (A.e A.length) H K T D Z a b ∧
          ∀ F, Pruning (S := A.N) t.successorOrder.k (A.e A.P.ω) K D F →
            ∃ U r, Composition (S := A.N) F Z U ∧ Cuts.Arrays.Inside P.system (A.e A.P.ω) T U r ∧
              t.successorOrder.Le r p :=
  P.good_tree u e

#print axioms Cuts.Arrays.Selection.tail_step
#print axioms Cuts.Arrays.Selection.head_step
#print axioms Cuts.Arrays.Selection.construct
#print axioms Joint.Mixed.Setup.Product.good_tree
end

-- The test tree is chosen before the infinite test family.
section
open Cubical.Ramsey.Relative.Alternating Object CountableModels.SetForcing
open Cuts.Arrays Cuts.Arrays.Testing
open InfinitaryCombinatorics.CountableSupport
variable {M : Structure.{1}} {A : Joint.Mixed M} {d E L : M.Domain} {c H : A.N.Domain}

example {t : A.Setup d c} (P : t.Product) (g₀ : t.GradingData) (u : t.Coded g₀)
    (e : P.Complete H) (base : Last.Base (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e E) (A.e L)) :
    ∃ p K T D R J a b, A.N.mem a (A.e d) ∧ A.N.mem b (A.e d) ∧
      TestTree P.system g₀.actual H p K T (A.e E) D R J a b ∧
      ∀ U, A.N.MemberSubset U (A.e E) → ¬ Finite_d (pairing A.map.zfc) (A.e A.P.ω) U →
        ∃ q, Cuts.Arrays.Testing.Seed P.system (A.e A.P.ω) T D R J p U q :=
  P.seeds u e base

#print axioms Cuts.Arrays.Testing.Sequence.pruning
#print axioms Cuts.Arrays.Testing.TestTree.divergence
#print axioms Cuts.Arrays.Testing.TestTree.uses
#print axioms Joint.Mixed.Setup.Product.seeds
end

-- One bound, independent of the height of the history to come.
section
open Cubical.Ramsey.Relative.Alternating Object CountableModels.SetForcing
open InfinitaryCombinatorics.CountableSupport
variable {M : Structure.{1}} {A : Joint.Mixed M} {d : M.Domain} {c : A.N.Domain}

example {t : A.Setup d c} (P : t.Product) (g : t.GradingData) (u : t.Coded g) :
    ∃ j H, Cuts.Heights.Control P.system g.actual j H :=
  P.escape_control u

#print axioms Protected.high_meet
#print axioms Cuts.Heights.barrier
#print axioms Cuts.Heights.quotient
#print axioms Joint.Mixed.Setup.Product.escape_control
end

-- No external numbering of the words or the test families is used.
section
open Cubical.Ramsey.Relative.Alternating Object CountableModels.SetForcing
open InfinitaryCombinatorics.CountableSupport
open Cuts.Arrays
variable {M : Structure.{1}} {A : Joint.Mixed M} {d E L : M.Domain} {c H : A.N.Domain}

example {t : A.Setup d c} (P : t.Product) (g₀ : t.GradingData) (u : t.Coded g₀)
    (e : P.Complete H) (base : Last.Base (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e E) (A.e L)) :
    ∃ a b, A.N.mem a (A.e d) ∧ A.N.mem b (A.e d) ∧
      ∃ p Z O F G, Testing.Cover P.system g₀.actual (A.e A.P.X) (A.e E) (A.e L) H p a b Z O F G :=
  P.registers u e base

#print axioms ReadingTree.reaches
#print axioms Testing.Register.request
#print axioms Testing.Tables.small
#print axioms Joint.Mixed.Setup.Product.registers
end

-- The hypothesis below is syntactic consistency of one first-order theory.
section
open Object Object.Joint CountableModels.SetForcing
open Cubical.Ramsey.Axiomatization
open YesMetaZFC.SetTheory

example : GradedSelection := graded_selection
example : Derives (add hasStronglyRamsey ZFC) (forceable (both continuumTwo Unordered.finite)) :=
  strong_derivation
example (h : Consistent (add hasStronglyRamsey ZFC)) :
    ∃ G N : Structure.{1}, Enumerated G ∧ G.Models strongTheory ∧
      GenericExtension G N ∧ N.Models negative :=
  relative_extension h
example (h : Consistent (add hasStronglyRamsey ZFC)) :
    Consistent positive ∧ Consistent negative ∧
      Object.Splits common Unordered.strong ∧ Object.Splits ZFC Unordered.question :=
  relative_independence h

#print axioms Mixed.Setup.Product.selection_fronts
#print axioms graded_selection
#print axioms strong_derivation
#print axioms relative_extension
#print axioms strong_relative
#print axioms relative_independence
end

-- The ordering is fixed before the generic and all the consequences.
section
open Object Object.Joint CountableModels.SetForcing
open Cubical.Ramsey.Axiomatization
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal

example : Derives ZFC (implies hasStronglyRamsey
    (forceable (both (both continuumTwo Unordered.finite) (both Unordered.binary
      (both Unordered.missingClass (both (negate Unordered.strong) (negate Unordered.question))))))) :=
  counter_in_zfc

example (h : Consistent (add hasStronglyRamsey ZFC)) :
    ∃ M : Structure.{1}, Enumerated M ∧ M.Models strongTheory ∧
      ∃ B R : M.Domain, (∀ t, negative t → Witness_d (M := M) t B R) ∧
        (∃ U, Generic_d M B R B U) ∧
        ∀ (zf : M.Models ZF) U, Generic_d M B R B U →
          (extension_l M zf B R B U).Models negative :=
  uniform_negative h

example (h : Consistent (add hasStronglyRamsey ZFC)) :
    Object.Splits (add continuumTwo ZFC) Unordered.strong ∧
    Object.Splits (ZFC_not_CH kpair_convention_l) Unordered.strong ∧
    Object.Splits ZFC Unordered.question :=
  relative_pairs h

#print axioms counter_in_zfc
#print axioms uniform_negative
#print axioms relative_pairs
#print axioms relative_sharp
end

-- A second forcing over the negative model switches the answer at fixed continuum.
section
open Object Object.Joint CountableModels.SetForcing
open Cubical.Ramsey.Axiomatization
open YesMetaZFC.SetTheory

example : Derives (add continuumTwo ZFC) (forceable (both continuumTwo Unordered.strong)) :=
  continuum_positive

example : Derives negative (forceable yesGoal) := negative_positive

example (h : Consistent (add hasStronglyRamsey ZFC)) :
    ∃ G N Y : Structure.{1}, Enumerated G ∧ Enumerated N ∧ Enumerated Y ∧
      G.Models strongTheory ∧ GenericExtension G N ∧ N.Models negative ∧
      GenericExtension N Y ∧ Y.Models positive :=
  relative_chain h

#print axioms continuum_positive
#print axioms negative_positive
#print axioms relative_chain
end

-- Both posets in a single ground, including the comparison over the ground.
section
open Object Object.Joint CountableModels.SetForcing
open Cubical.Ramsey.Axiomatization
open YesMetaZFC.SetTheory

example : Derives (add hasStronglyRamsey ZFC)
    (both (forceable (both continuumTwo Unordered.strong))
      (forceable (both continuumTwo Unordered.finite))) := strong_alternatives

example : Derives ZFC (implies hasStronglyRamsey alternatives) := alternatives_in_zfc

example (h : Consistent (add hasStronglyRamsey ZFC)) :
    Consistent (add alternatives strongTheory) ∧ Fork strongTheory ∧ Separation :=
  relative_fork h

example (h : Consistent (add hasStronglyRamsey ZFC)) :
    ∃ G : Structure.{1}, Enumerated G ∧ G.Models strongTheory ∧
      ∃ N Y : Structure.{1}, Enumerated N ∧ Enumerated Y ∧
        GenericExtension G N ∧ N.Models negative ∧ GenericExtension N Y ∧ Y.Models positive ∧
        ∃ (e : G.Domain → N.Domain) (j : N.Domain → Y.Domain),
          OverGround G N e ∧ OverGround N Y j ∧ OverGround G Y (j ∘ e) :=
  relative_diagram h

#print axioms uniform_fork
#print axioms strong_alternatives
#print axioms alternatives_in_zfc
#print axioms relative_fork
#print axioms relative_diagram
end

-- The embedding axiom quantifies over all formula codes in the ground.
section
open Object Object.Joint CountableModels.SetForcing
open Cubical.Ramsey.Axiomatization Cubical.Ramsey.Relative.Embeddings
open YesMetaZFC.SetTheory

example : Derives ZFC (implies hasEmbedding hasStronglyRamsey) := derive_measure

example : Derives ZFC (implies hasEmbedding
    (both (forceable (both continuumTwo Unordered.strong))
      (forceable (both continuumTwo Unordered.finite)))) := embedding_in_zfc

example (h : Consistent (add hasEmbedding ZFC)) :
    Consistent strongTheory ∧ Fork embeddingTheory ∧ Separation ∧
      ∃ G : Structure.{1}, Enumerated G ∧ G.Models embeddingTheory ∧ Diagram G :=
  embedding_relative h

#print axioms derive_measure
#print axioms embedding_alternatives
#print axioms embedding_counter
#print axioms embedding_relative
end

-- Internal Łoś applies to all formula codes, even in a nonstandard ground.
section
open Object Object.Joint CountableModels.SetForcing
open Cubical.Ramsey.Axiomatization Cubical.Ramsey.Relative
open Cubical.Ramsey.Relative.Embeddings
open YesMetaZFC YesMetaZFC.SetTheory

example {M : Structure.{1}} (z : M.Models ZFC) (k : M.Domain) :
    Gitman_d (InfinitaryCombinatorics.CountableSupport.pairing z) k ↔ StrongAt_d M k :=
  gitman_iff z

example : Derives ZFC Embeddings.equivalence := derive_equivalence
example : Derives ZFC (implies hasStronglyRamsey hasEmbedding) := derive_embedding

example (p : Sentence) : Derives (add hasEmbedding ZFC) p ↔ Derives strongTheory p :=
  embedding_derives_iff p

example : Consistent (add hasEmbedding ZFC) ↔ Consistent strongTheory :=
  embedding_consistent_iff

example : Consistent strongTheory ↔
    ∃ G : Structure.{1}, Enumerated G ∧ G.Models strongTheory ∧ G.Models embeddingTheory ∧
      Diagram G := common_diagram_iff

#print axioms Programs.Comparison.los
#print axioms Programs.elementary
#print axioms derive_equivalence
#print axioms derive_embedding
#print axioms embedding_derives_iff
#print axioms embedding_consistent_iff
#print axioms common_diagram_iff
end

-- The measurable case starts with consistency of a single large cardinal sentence.
section
open Object Object.Joint CountableModels.SetForcing
open Cubical.Ramsey.Axiomatization Cubical.Ramsey.Relative
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.LargeCardinal

example {M : Structure.{1}} (z : M.Models ZFC) (k : M.Domain)
    (u : Measurable_d (InfinitaryCombinatorics.CountableSupport.pairing z) k) :
    Embeddings.Gitman_d (InfinitaryCombinatorics.CountableSupport.pairing z) k :=
  Measurables.to_embedding z u

example : Derives ZFC (implies Native.hasMeasure hasStronglyRamsey) :=
  Measurables.derive_strong

example : Derives ZFC (implies Native.hasMeasure (forceable counterGoal)) :=
  measurable_in_zfc

example (h : Consistent (add Native.hasMeasure ZFC)) :
    Consistent (add Unordered.strong (add continuumTwo ZFC)) ∧
    Consistent (add (negate Unordered.strong) (add continuumTwo ZFC)) :=
  measurable_con h

example (h : Consistent (add Native.hasMeasure ZFC)) :
    Consistent strongTheory ∧ Fork measurableTheory ∧ Separation ∧
      ∃ G : Structure.{1}, Enumerated G ∧ G.Models measurableTheory ∧ Diagram G :=
  measurable_relative h

#print axioms Measurables.derive_pointwise
#print axioms Measurables.derive_gitman
#print axioms measurable_in_zfc
#print axioms measurable_con
#print axioms measurable_independence
#print axioms measurable_relative
end

-- At every strongly Ramsey cardinal, for every presentation of the recursion.
section
open Object Object.Joint Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open YesMetaZFC YesMetaZFC.SetTheory
open InfinitaryCombinatorics.CountableSupport (pairing)

example : Derives ZFC Object.Joint.pointwise := Object.Joint.derive_pointwise

example {M : Structure.{1}} (z : M.Models ZFC) (k : M.Domain)
    (h : Embeddings.Gitman_d (pairing z) k) : AtLength_d (pairing z) history k :=
  pointwise_of_zfc z k (.inl h)

#print axioms Object.Joint.derive_pointwise
#print axioms prescribed_extension
end

-- The positive forcing works over any ZFC ground. Only the negative
-- prediction needs to be added in the criterion for a pair of extensions.
section
open Object Object.Joint CountableModels.SetForcing
open YesMetaZFC YesMetaZFC.SetTheory

example : Derives ZFC (forceable yesGoal) := positive_in_zfc
example : Derives ZFC (iffSentence alternatives (forceable noGoal)) :=
  alternatives_iff_counter
example : Derives ZFC (iffSentence (forceable noGoal) (forceable counterGoal)) :=
  counter_equivalence
example {T : YesMetaZFC.SetTheory.Theory} (inc : ∀ t, ZFC t → T t) :
    Fork T ↔ Consistent (add (forceable noGoal) T) := fork_iff inc
example : Fork strongTheory ↔ Consistent strongTheory := strong_fork_iff
example : Fork ZFC ↔ Consistent negative := zfc_fork_iff

#print axioms positive_in_zfc
#print axioms positive_over
#print axioms forceable_iff_generic
#print axioms fork_iff
#print axioms strong_fork_iff
#print axioms zfc_fork_iff
end

-- Reflection and graded fronts under countable closure.
section
open Object Object.Joint CountableModels.SetForcing
open YesMetaZFC YesMetaZFC.SetTheory

example {M : Structure.{1}} (A : Mixed M) : A.RankedTests := A.ranked_tests

example (h : Consistent countableTheory) :
    ∃ (G : Structure.{1}) (A : Mixed G), G.Models countableTheory ∧
      GenericExtension G A.N ∧ A.N.Models common ∧ A.RankedTests :=
  countable_ranked h

#print axioms Mixed.Setup.Product.countable_reflection
#print axioms Mixed.Setup.Product.reflected_of_index
#print axioms countable_ranked
end

-- Uniform diagonals for two internally listed families.
section
open Object Object.Joint CountableModels.SetForcing
open YesMetaZFC YesMetaZFC.SetTheory

example {M : Structure.{1}} (A : Mixed M) {d c} (t : A.Setup d c) {X F}
    (h : t.T.M₁.Indexed A.length X F) : ∃ D, t.Restricted (A.e X) D :=
  t.power_base h

example (u : ListedSelection) : Derives countableTheory (forceable noGoal) :=
  derive_listed u

#print axioms Mixed.Setup.power_base
#print axioms Mixed.Setup.Product.Decoded.signed
#print axioms Mixed.catalogue_setup
#print axioms derive_listed
end

-- Question 10.1 with the elementary embedding axiom as the only addition to ZFC.
section
open Object Cubical.Ramsey.Relative

example (h : Consistent (add Embeddings.hasEmbedding ZFC)) :
    Object.Splits (add continuumTwo ZFC) Unordered.strong ∧
    Object.Splits (ZFC_not_CH kpair_convention_l) Unordered.strong ∧
    Object.Splits ZFC Unordered.question :=
  question_10_1_from_embeddings h

example (h : Consistent (add Embeddings.hasEmbedding ZFC)) :
    Consistent (add Unordered.question ZFC) ∧
    Consistent (add (negate Unordered.question) ZFC) ∧
    (¬ Derives ZFC Unordered.question) ∧
    (¬ Derives ZFC (negate Unordered.question)) :=
  question_10_1_expanded h

example (h : Consistent (add Embeddings.hasEmbedding ZFC)) :
    Consistent Unordered.countertheory :=
  question_10_1_counterexample h

#print axioms question_10_1_from_embeddings
#print axioms question_10_1_expanded
#print axioms question_10_1_counterexample
end
end InfinitaryCombinatorics.Formalizations.CHBracket

/-! The Katětov-maximal construction has two separate hypotheses. These
checks use the native ideal/MAD predicates rather than the result alias. -/
open InfinitaryCombinatorics InfinitaryCombinatorics.MADTheory in
example (h : R0.splittingNumber = ℵ₁) :
    ∃ A : Set (Set ℕ), MAD A ∧ CompletelySeparable A ∧ WeaklyTight A ∧
      KatetovUniform A ∧ KatetovMaximal A ∧ #A = 𝔠 :=
  InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting.exists_katetov_maximal_splitting
    (Or.inl h)

open InfinitaryCombinatorics InfinitaryCombinatorics.MADTheory InfinitaryCombinatorics.Invariants in
example (h : R0.splittingNumber = boundingNumber) :
    ∃ A : Set (Set ℕ), MAD A ∧ CompletelySeparable A ∧ WeaklyTight A ∧
      KatetovUniform A ∧ KatetovMaximal A ∧ #A = 𝔠 :=
  InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting.exists_katetov_maximal_splitting
    (Or.inr h)

-- 逐名执行 UniversalNull 的公理检查。
run_cmd Checks.printAxioms Checks.Names.nullModels
run_cmd Checks.printAxioms Checks.Names.randomColumns
run_cmd Checks.printAxioms Checks.Names.randomExtensions
