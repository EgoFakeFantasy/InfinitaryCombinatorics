import InfinitaryCombinatorics
import Formalizations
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

namespace InfinitaryCombinatorics.Formalizations.UniversalNull

section
open MeasureTheory MeasurableSpace Filter

-- The key space in the manuscript, with category on the base.
example : CountablyGenerated (ℕ × (ℕ → Bool)) := inferInstance
example {X G : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (T : G → X → X) (h : ∀ g, Continuous (T g)) (o : ∀ g, IsOpenMap (T g))
    (ν : Measure (ℕ × (ℕ → Bool))) [IsProbabilityMeasure ν]
    {E : Set (X × (ℕ × (ℕ → Bool)))} (he : MeasurableSet E) :
    (∀ g, ∀ᶠ x in residual X, Prod.mk (T g x) ⁻¹' E =ᵐ[ν] Prod.mk x ⁻¹' E) ↔
    ∃ B, MeasurableSet[(FixedSections.fixed (residual X) T).prod inferInstance] B ∧
      ∀ᶠ x in residual X, Prod.mk x ⁻¹' B =ᵐ[ν] Prod.mk x ⁻¹' E :=
  FixedSections.fixed_fibres ν (residual X) T
    (fun g => tendsto_residual_of_isOpenMap (h g) (o g)) he
end

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.Forcing.Boolean

example : Derives ZFC reduction := derives_reduction
example : Derives ZFC hullLaw := derives_hullLaw
example : Derives ZFC Laws.allProbabilities := Laws.derives_allProbabilities
example : Derives ZFC Laws.borelIsomorphism := Laws.derives_borelIsomorphism
example : Derives ZFC Samples.representation := Samples.derives_representation
example : Derives ZFC Samples.denseProbability := Samples.derives_denseProbability
example : Derives ZFC Prefix.emptyInput := Prefix.derives_emptyInput
example : Derives ZFC endgameStep := derives_endgameStep
example : Derives ZFC RandomInput.exhaustiveProbability := RandomInput.derives_exhaustiveProbability
example : Derives ZFC RandomInput.fairProbability := RandomInput.derives_fairProbability
example : Derives ZFC finalTestStep := derives_finalTestStep
example : Derives ZFC Forest.finiteFixed := Forest.derives_finiteFixed
example : Derives ZFC Prefix.finiteSample := Prefix.derives_finiteSample
example : Derives ZFC Samples.Disintegration.disintegrate := Samples.Disintegration.derives_disintegrate
example : Derives ZFC Samples.commonFamily := Samples.derives_commonFamily
example : Derives ZFC Forest.injectiveSampler := Forest.derives_injectiveSampler
example : Derives ZFC Prefix.laterTest := Prefix.derives_laterTest
example : Derives ZFC Prefix.lanes := Prefix.derives_lanes
example : Derives ZFC RandomInput.localBounds := RandomInput.derives_localBounds
example : Derives ZFC Prefix.forestDiagonal := Prefix.derives_forestDiagonal
example : Derives ZFC Samples.Pricing.liftProbability := Samples.Pricing.derives_liftProbability
example : Derives ZFC measureEndgameStep := derives_measureEndgameStep
example : Derives ZFC Compression.extension := Compression.derives_extension
example : Derives ZFC Samples.Average.integration := Samples.Average.derives_integration
example : Derives ZFC Samples.Pricing.quotientExtension := Samples.Pricing.derives_quotientExtension
example : Derives ZFC RandomInput.randomSquare := RandomInput.derives_randomSquare
example : Derives ZFC Preparation.cohenCut := Preparation.derives_cohenCut
example : Derives ZFC Preparation.cohenSymmetric := Preparation.derives_cohenSymmetric
example : Derives ZFC Preparation.randomFast := Preparation.derives_randomFast
example : Derives ZFC Preparation.relativePrices := Preparation.derives_relativePrices
example : Derives ZFC Preparation.mountedCompression := Preparation.derives_mountedCompression
example : Derives ZFC Preparation.forestFixed := Preparation.derives_forestFixed
example : Derives ZFC Preparation.forestInstallation := Preparation.derives_forestInstallation
example : Derives ZFC Preparation.sharedForwardTruth := Preparation.derives_sharedForwardTruth
example : Derives ZFC Preparation.sharedRandomTruth := Preparation.derives_sharedRandomTruth
example : Derives ZFC Preparation.averageLift := Preparation.derives_averageLift
example : Derives ZFC Preparation.mixedLift := Preparation.derives_mixedLift
example : Derives ZFC Preparation.doubleLift := Preparation.derives_doubleLift
example : Derives ZFC Preparation.sampledTower := Preparation.derives_sampledTower
example : Derives ZFC Preparation.compatiblePrices := Preparation.derives_compatiblePrices
example : Derives ZFC Preparation.liftComparison := Preparation.derives_liftComparison
example : Derives ZFC Preparation.futureSwap := Preparation.derives_futureSwap
example : Derives ZFC Preparation.randomLift := Preparation.derives_randomLift
example : Derives ZFC Preparation.cellQuotients := Preparation.derives_cellQuotients
example : Derives ZFC Preparation.readingLimit := Preparation.derives_readingLimit
example : Derives ZFC Preparation.reverseOverPrefix := Preparation.derives_reverseOverPrefix
example : Derives ZFC Preparation.ambientSize := Preparation.derives_ambientSize
example : Derives ZFC Preparation.smallRoom := Preparation.derives_smallRoom
example : Derives ZFC Preparation.ambientProduct := Preparation.derives_ambientProduct
example : Derives ZFC Preparation.ambientRandom := Preparation.derives_ambientRandom
example : Derives ZFC Preparation.ambientCohen := Preparation.derives_ambientCohen
example : Derives ZFC Preparation.ambientPaths := Preparation.derives_ambientPaths
example : Derives ZFC Preparation.pathReduction := Preparation.derives_pathReduction
example : Derives ZFC Preparation.diagramOrigin := Preparation.derives_diagramOrigin
example : Derives ZFC Preparation.cohenAppend := Preparation.derives_cohenAppend
example : Derives ZFC Preparation.truncation := Preparation.derives_truncation
example : Derives ZFC Preparation.pairReduction := Preparation.derives_pairReduction
example : Derives ZFC Preparation.printExtensions := Preparation.derives_printExtensions
example : Derives ZFC Preparation.diagramClosure := Preparation.derives_diagramClosure
example : Derives ZFC Preparation.changeUniqueness := Preparation.derives_changeUniqueness
example : Derives ZFC Preparation.maskSeparation := Preparation.derives_maskSeparation
example : Derives ZFC Preparation.sectionSqueeze := Preparation.derives_sectionSqueeze
example : Derives ZFC Preparation.naturalIntegrals := Preparation.derives_naturalIntegrals
example : Derives ZFC Preparation.sectionFubini := Preparation.derives_sectionFubini
example : Derives ZFC Preparation.sectionIteration := Preparation.derives_sectionIteration
example : Derives ZFC Preparation.boundedTower := Preparation.derives_boundedTower
example : Derives ZFC Preparation.inputPrices := Preparation.derives_inputPrices
example : Derives ZFC Preparation.tableCoverage := Preparation.derives_tableCoverage
example : Derives ZFC Preparation.tablePositivity := Preparation.derives_tablePositivity
example : Derives ZFC Preparation.tableChange := Preparation.derives_tableChange
example : Derives ZFC Preparation.tableRadonNikodym := Preparation.derives_tableRadonNikodym
example : Derives ZFC Preparation.finiteContinuity := Preparation.derives_finiteContinuity
example : Derives ZFC Preparation.finiteLocal := Preparation.derives_finiteLocal
example : Derives ZFC Preparation.finitePacking := Preparation.derives_finitePacking
example : Derives ZFC Preparation.keyProduct := Preparation.derives_keyProduct
example : Derives ZFC Preparation.keyStep := Preparation.derives_keyStep
example : Derives ZFC Preparation.keyContinuity := Preparation.derives_keyContinuity
example : Derives ZFC Preparation.compressionFixed := Preparation.derives_compressionFixed
example : Derives ZFC Preparation.diagonalStage := Preparation.derives_diagonalStage
example : Derives ZFC Preparation.spatialInputs := Preparation.derives_spatialInputs
example : Derives ZFC Preparation.fibreDescent := Preparation.derives_fibreDescent
example : Derives ZFC Preparation.compressionIdle := Preparation.derives_compressionIdle
example : Derives ZFC Preparation.compressionDiagonal := Preparation.derives_compressionDiagonal
example : Derives ZFC Preparation.localDensity := Preparation.derives_localDensity
example : Derives ZFC Preparation.forestCompression := Preparation.derives_forestCompression
example : Derives ZFC Preparation.compressionProduct := Preparation.derives_compressionProduct
example : Derives ZFC Preparation.compressionLimit := Preparation.derives_compressionLimit
example : Derives ZFC Preparation.gridAvoid := Preparation.derives_gridAvoid
example : Derives ZFC Preparation.randomFubini := Preparation.derives_randomFubini
example : Derives ZFC Preparation.coordinateAvoid := Preparation.derives_coordinateAvoid
example : Derives ZFC Preparation.sharedProjection := Preparation.derives_sharedProjection
example : Derives ZFC Preparation.maskedIntegrals := Preparation.derives_maskedIntegrals
example : Derives ZFC Preparation.randomPersistence := Preparation.derives_randomPersistence
example : Derives ZFC Preparation.randomConditioning := Preparation.derives_randomConditioning
example : Derives ZFC Preparation.weakDisintegration := Preparation.derives_weakDisintegration
example : Derives ZFC Preparation.jointDisintegration := Preparation.derives_jointDisintegration
example : Derives ZFC Preparation.fixedProduct := Preparation.derives_fixedProduct
example : Derives ZFC Preparation.finiteRectangles := Preparation.derives_finiteRectangles
example : Derives ZFC Preparation.tiledProduct := Preparation.derives_tiledProduct
example : Derives ZFC Preparation.orbitProduct := Preparation.derives_orbitProduct
example : Derives ZFC Preparation.weakExtension := Preparation.derives_weakExtension
example : Derives ZFC Preparation.guidedCharge := Preparation.derives_guidedCharge
example : Derives ZFC Preparation.productCharge := Preparation.derives_productCharge
example : Derives ZFC Preparation.averageState := Preparation.derives_averageState
example : Derives ZFC Preparation.samplerPrices := Preparation.derives_samplerPrices
example : Derives ZFC Preparation.bothCharges := Preparation.derives_bothCharges
example : Derives ZFC Preparation.limitActions := Preparation.derives_limitActions
example : Derives ZFC Preparation.cardinalLimits := Preparation.derives_cardinalLimits
example : Derives ZFC Preparation.booleanLimits := Preparation.derives_booleanLimits
example : Derives ZFC Preparation.directLimits := Preparation.derives_directLimits
example : Derives ZFC Preparation.productPaths := Preparation.derives_productPaths
example : Derives ZFC Preparation.inputPaths := Preparation.derives_inputPaths
example : Derives ZFC Preparation.fixedRandomRule := Preparation.derives_fixedRandomRule
example : Derives ZFC Preparation.stableRandomRule := Preparation.derives_stableRandomRule
example : Derives ZFC Preparation.fixedInput := Preparation.derives_fixedInput
example : Derives ZFC Preparation.changeBase := Preparation.derives_changeBase
example : Derives ZFC Preparation.directedState := Preparation.derives_directedState
example : Derives ZFC Preparation.limitRule := Preparation.derives_limitRule
example : Derives ZFC Preparation.stateContinuity := Preparation.derives_stateContinuity
example : Derives ZFC Preparation.stateSquares := Preparation.derives_stateSquares
example : Derives ZFC Preparation.sharedRandomRule := Preparation.derives_sharedRandomRule
example : Derives ZFC Preparation.descentRule := Preparation.derives_descentRule
example : Derives ZFC Preparation.commonRandomRule := Preparation.derives_commonRandomRule
example : Derives ZFC Preparation.fastPreservation := Preparation.derives_fastPreservation
example : Derives ZFC Preparation.petalDelta := Preparation.derives_petalDelta
example : Derives ZFC Prefix.relativeDensity := Prefix.derives_relativeDensity
example : Derives ZFC RandomInput.sampleChart := RandomInput.derives_sampleChart
example : Derives ZFC Forest.sampleEvaluation := Forest.derives_sampleEvaluation
example : Derives ZFC Forest.singleInput := Forest.derives_singleInput
example : Derives ZFC Samples.Disintegration.stateDisintegration := Samples.Disintegration.derives_stateDisintegration
example : Derives ZFC Prefix.unaryRealization := Prefix.derives_unaryRealization
example : Derives ZFC Prefix.unaryDiagonal := Prefix.derives_unaryDiagonal
example : Derives ZFC Prefix.inputZeroOne := Prefix.derives_inputZeroOne
example : Derives ZFC Forest.unaryFixed := Forest.derives_unaryFixed
example : Consistent (Values.withSentence separation) →
    Consistent (Values.withSentence measureSeparation) := measure_consistency
example : Derives ZFC calculation := derives_calculation
example : Derives ZFC forcingStep := derives_forcingStep
example : Derives ZFC Compression.recurrence := Compression.derives_recurrence
example : Derives ZFC Compression.density := Compression.derives_density
example : Derives ZFC Compression.preservation := Compression.derives_preservation
example : Derives ZFC Compression.limit := Compression.derives_limit
example : Derives ZFC Support.supportsLaw := Support.derives_supportsLaw
example : Derives ZFC Support.familyLaw := Support.derives_familyLaw
example : Derives ZFC Birth.joint := Birth.derives_joint
example : Derives ZFC Birth.reverseLaw := Birth.derives_reverseLaw
example : Derives ZFC Birth.names := Birth.derives_names
example : Derives ZFC Birth.truth := Birth.derives_truth
example : Derives ZFC RandomInput.diagonalLift := RandomInput.derives_diagonalLift
example : Derives ZFC RandomInput.spatialLift := RandomInput.derives_spatialLift
example : Derives ZFC RandomInput.diagonalEvents := RandomInput.derives_diagonalEvents
example : Derives ZFC RandomInput.randomProbability := RandomInput.derives_randomProbability
example : Derives ZFC RandomInput.randomQuotient := RandomInput.derives_randomQuotient
example : Derives ZFC Insertion.equivariantInsertion := Insertion.derives_equivariantInsertion
example : Derives ZFC Samples.countableBlend := Samples.derives_countableBlend
example : Derives ZFC Forest.forestProbability := Forest.derives_forestProbability
example : Derives ZFC Forest.samplingChain := Forest.derives_samplingChain
example : Derives ZFC RandomInput.sampling := RandomInput.derives_sampling
example : Derives ZFC Prefix.sampledForest := Prefix.derives_sampledForest
example : Derives ZFC RandomInput.randomStep := RandomInput.derives_randomStep
example : Derives ZFC RandomInput.forcedTrace := RandomInput.derives_forcedTrace
example : Derives ZFC Prefix.uniformForest := Prefix.derives_uniformForest
example : Derives ZFC Prefix.randomBoxes := Prefix.derives_randomBoxes
example : Derives ZFC Prefix.forestRuns := Prefix.derives_forestRuns
example : Derives ZFC Prefix.stabilizer := Prefix.derives_stabilizer
example : Derives ZFC Prefix.placement := Prefix.derives_placement
example : Derives ZFC Prefix.boxCompression := Prefix.derives_boxCompression
example : Derives ZFC Prefix.nonsingular := Prefix.derives_nonsingular
example : Derives ZFC Prefix.replacement := Prefix.derives_replacement
example : Derives ZFC Prefix.localAction := Prefix.derives_localAction
example : Derives ZFC Prefix.countablePieces := Prefix.derives_countablePieces
example : Derives ZFC Samples.denseExtension := Samples.derives_denseExtension
example : Derives ZFC Forest.fibreState := Forest.derives_fibreState
example : Derives ZFC Forest.quotientTransfer := Forest.derives_quotientTransfer
example : Derives ZFC Forest.panelToGrid := Forest.derives_panelToGrid
example : Derives ZFC Samples.averaging := Samples.derives_averaging
example : Derives ZFC Forest.reverseQuotient := Forest.derives_reverseQuotient
example : Derives ZFC Support.detection := Support.derives_detection
example : Derives ZFC Forest.keyCount := Forest.derives_keyCount
example : Derives ZFC Samples.chain := Samples.derives_chain
example : Derives ZFC Samples.extension := Samples.derives_extension
example : Derives ZFC Samples.tensor := Samples.derives_tensor
example : Derives ZFC Samples.mixture := Samples.derives_mixture
example : Derives ZFC Insertion.correctInsertion := Insertion.derives_correctInsertion
example : Derives ZFC Insertion.fibreCompletion := Insertion.derives_fibreCompletion
example : Derives ZFC Compression.fixedList := Compression.derives_fixedList
example : Derives ZFC Compression.restrictedList := Compression.derives_restrictedList
example : Derives ZFC Compression.projectionTest := Compression.derives_projectionTest
example : Derives ZFC RandomInput.compactValue := RandomInput.derives_compactValue
example : Derives ZFC Compression.sectionApprox := Compression.derives_sectionApprox
example : Derives ZFC Birth.evaluate := Birth.derives_evaluate
example : Derives ZFC Birth.realization := Birth.derives_realization
example : Derives ZFC Birth.productFixed := Birth.derives_productFixed
example : Derives ZFC Forest.homogeneous := Forest.derives_homogeneous
example : Derives ZFC Forest.fronts := Forest.derives_fronts
example : Derives ZFC Forest.completion := Forest.derives_completion
example : Derives ZFC Forest.atBirth := Forest.derives_atBirth
example : Derives ZFC Insertion.cylinder := Insertion.derives_cylinder
example : Derives ZFC Insertion.square := Insertion.derives_square
example : Derives ZFC Insertion.ordinaryProduct := Insertion.derives_ordinaryProduct
example : Derives ZFC Insertion.completedInsertion := Insertion.derives_completedInsertion
example : Derives ZFC Compression.simultaneous := Compression.derives_simultaneous
example : Derives ZFC RandomInput.fullRandom := RandomInput.derives_fullRandom
example : Derives ZFC RandomInput.namedPoint := RandomInput.derives_namedPoint
example : Derives ZFC Insertion.fixedProjection := Insertion.derives_fixedProjection
example : Derives ZFC Insertion.insertion := Insertion.derives_insertion
example : Derives ZFC Insertion.amalgam := Insertion.derives_amalgam
example : Derives (ZFC_GCH kpair_convention_l) Ground.start := Ground.derives_start

example : Consistent ZFC → ∃ G : Structure.{0}, G.Models (ZFC_GCH kpair_convention_l) ∧
    G.SatisfiesSentence Ground.start ∧ ∃ e : Nat → G.Domain, Function.Surjective e :=
  Ground.countable_ground

example : Derives (ZFC_GCH kpair_convention_l) witness → Consistent ZFC →
    Consistent (Values.withSentence separation) := Ground.relative_over_gch

example {M : Structure.{1}} (Z : M.Models ZFC)
    (H R U T p : M.Domain) :
    let I := kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z)))
    Insertion.Projection_d I H R U T p ↔
    M.IsSetFunctionFromTo I p H U ∧
    (∀ i, M.mem i U → ∃ h, M.mem h H ∧ M.PairMember I h i p) ∧
    (∀ h k i j, M.PairMember I h i p → M.PairMember I k j p →
      M.PairMember I h k R → M.PairMember I i j T) ∧
    ∀ h i, M.PairMember I h i p → ∀ u, M.mem u U → M.PairMember I u i T →
      ∃ k, M.mem k H ∧ M.PairMember I k h R ∧ M.PairMember I k u p := Iff.rfl

section
open MeasureTheory
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y]

example (μ : Measure X) [IsProbabilityMeasure μ] [NoAtoms μ] (A : Set Y) :
    (∀ ν : Measure Y, IsProbabilityMeasure ν → NoAtoms ν → ν A = 0) ↔
      ∀ (D : Set X) (f : X → Y), MeasurableSet D → μ Dᶜ = 0 → Measurable f →
        D.InjOn f → (∀ B : Set X, MeasurableSet B → MeasurableSet (f '' (D ∩ B))) →
        μ (D ∩ f ⁻¹' A) = 0 := Transport.universal_iff_charts μ A
end

example {M : Structure.{1}} (J : kpair_convention_l.Interpretation M) :
    Separation_d J ↔ ∃ w P a k c, (M.IsOmega w ∧ M.IsPowerSetOf P w ∧
      M.IsCardinalSuccessor J a w ∧ M.IsCardinalSuccessor J k a ∧
      M.IsCardinalSuccessor J c k ∧ M.IsCardinalOf J c P) ∧
      (CantorMass.Add_d J w P a ∧ Add_d J w P k ∧ CantorMass.Non_d J w P k ∧
        Cov_d J w P c ∧ M.mem a k ∧ M.mem k c) ∧
      CantorMass.Cof_d J w P c ∧ DomAt_d J w c := Iff.rfl

example {M : Structure.{1}} (J : kpair_convention_l.Interpretation M) (w P X : M.Domain) :
    Outer_d J w P X ↔ M.MemberSubset X P ∧ ∀ D f, Chart_d J w P D f →
      ∃ B T, M.MemberSubset X B ∧ Borel_d J w P B ∧ Pre_d M D f B T ∧
        CantorMass.Null_d J w P T := Iff.rfl

example : Consistent (Values.withSentence configuration) →
    Consistent (Values.withSentence separation) := consistency_transfer
example : Derives ZFC witness → Consistent ZFC →
    Consistent (Values.withSentence separation) := relative_of_witness

section
open ConcreteForest.RandomColumn
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.SetIdeal
open scoped InfinitaryCombinatorics.Forcing
open MeasureTheory

example (X : Set (ℕ → Bool)) :
    universalIdeal.Small (· ∈ X) ↔
      ∀ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ → NoAtoms μ → μ X = 0 :=
  Iff.rfl

example :
    Boolean.sentence Prop cardinalGap = ⊤ ↔
      additivity haarIdeal < additivity universalIdeal :=
  classical_cardinalGap_iff

example : ∃ (P : Type) (r : Preorder P),
    (⊤ : @Completion P r) ≠ ⊥ ∧
    Boolean.sentence (@Completion P r) cardinalGap = ⊤ ∧
    Boolean.sentence (@Completion P r) strictAdditivity = ⊤ :=
  set_forces_both

example : Consistent (YesMetaZFC.SetTheory.Theory.insert cardinalGap ZFC) :=
  set_consistency
end

section
open ConcreteForest.RandomColumn
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.SetIdeal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.Model.Forcing
open YesMetaZFC.Model.SmallGraph
open MeasureTheory
open scoped InfinitaryCombinatorics.Forcing

example : sg_structure.{0}.SatisfiesSentence cardinalGap ↔
    additivity haarIdeal < additivity universalIdeal := ground_cardinalGap_iff

example : sg_structure.{0}.SatisfiesSentence gapWitness := ground_witness

example : Consistent combinedTheory := generic_consistency

example (h : Consistent witnessTheory) : Consistent combinedTheory :=
  relative_to_gapWitness h

example (M : Structure) (h : M.Models ZFC) (wf : _root_.WellFounded M.mem) :
    measureGap M ↔ M.SatisfiesSentence cardinalGap := measureGap_iff h wf

example (V : StandardWorld) (X : Set (ℕ → Bool)) :
    V.nullForAll X ↔
      ∀ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ → NoAtoms μ → V.hasMeasure μ →
        (⨅ O : {O : Set (ℕ → Bool) // V.codedOpen O ∧ X ⊆ O}, μ O.val) = 0 := Iff.rfl

example (V : StandardWorld) (a : V.model.Domain) :
    V.addsAt V.haarNull a ↔ CantorMass.Add_d V.pairing V.w V.P a := (V.library_add a).symm

example (V : StandardWorld) (a : V.model.Domain) :
    V.addsAt V.nullForAll a ↔
      V.model.IsCardinal V.pairing a ∧
      (∃ F, V.model.CardinalLessOrEqual V.pairing F a ∧
        (∀ X, V.model.mem X F → V.model.MemberSubset X V.P ∧ V.nullForAll (V.traceBits X)) ∧
        ¬ V.nullForAll (⋃ i : {X // V.model.mem X F}, V.traceBits i.val)) ∧
      ∀ i, V.model.mem i a → ∀ F, V.model.CardinalLessOrEqual V.pairing F i →
        ¬ ((∀ X, V.model.mem X F → V.model.MemberSubset X V.P ∧ V.nullForAll (V.traceBits X)) ∧
          ¬ V.nullForAll (⋃ j : {X // V.model.mem X F}, V.traceBits j.val)) := Iff.rfl

example :
    ∃ (G : ReflectedGround SetAlgebra) (U : G.M.Domain → Prop) (V : StandardWorld.{2}),
      Generic_d G.M G.D G.R G.z U ∧ V.model = G.extension U ∧ V.model.Models combinedTheory ∧
      ∃ a b, CantorMass.Add_d V.pairing V.w V.P a ∧ V.addsAt V.nullForAll b ∧
        V.model.mem a b := library_extension

example (V : StandardWorld) (r : Ruler V) (X : V.model.Domain) (s : V.model.MemberSubset X V.P) :
    V.nullForAll (V.traceBits X) ↔
      ∀ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ → NoAtoms μ → V.hasMeasure μ →
        ∃ H, V.codedGdelta H ∧ IsGδ H ∧ V.traceBits X ⊆ H ∧ μ H = 0 := r.all_hulls s

example :
    ∃ (G : ReflectedGround SetAlgebra) (U : G.M.Domain → Prop) (V : StandardWorld.{2}),
      Generic_d G.M G.D G.R G.z U ∧
      Set.range G.collapse ⊂ {x | Ext_l G.names U x} ∧
      V.model = G.extension U ∧ _root_.WellFounded V.model.mem ∧
      V.model.Models ZFC ∧ V.hasMeasure cantorHaar ∧
      (∀ X, V.model.MemberSubset X V.P →
        (V.nullForAll (V.traceBits X) ↔
          ∀ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ → NoAtoms μ → V.hasMeasure μ →
            ∃ H, V.codedGdelta H ∧ IsGδ H ∧ V.traceBits X ⊆ H ∧ μ H = 0)) ∧
      ∃ κ δ a b n, V.model.IsHartogsNumber V.pairing κ V.w ∧
        V.model.IsHartogsNumber V.pairing δ κ ∧
        CantorMass.Add_d V.pairing V.w V.P a ∧ V.addsAt V.nullForAll b ∧
        CantorMass.Non_d V.pairing V.w V.P n ∧
        V.model.MemberSubset κ a ∧ V.model.mem a b ∧
        V.model.MemberSubset δ b ∧ V.model.MemberSubset b n ∧
        ∀ F, V.atMost F κ →
          (∀ X, V.model.mem X F → V.model.MemberSubset X V.P ∧ V.nullForAll (V.traceBits X)) →
          V.nullForAll (V.unionOf F) := separation_extension

example (V : StandardWorld) (r : Ruler V) (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] :
    (NoAtoms μ ∧ V.hasMeasure μ) ↔
      ∃ L, Laws.Law_d V.pairing V.w V.P L ∧ V.agrees μ L := r.law_equivalence

example (V : StandardWorld) (r : Ruler V) (L : V.model.Domain) (l : Laws.Law_d V.pairing V.w V.P L) :
    ∃! μ : Measure (ℕ → Bool), IsProbabilityMeasure μ ∧ V.agrees μ L := r.unique_borel_law l

example (V : StandardWorld) (r : Ruler V) (X : V.model.Domain) :
    Laws.OuterZero_d V.pairing V.w V.P X ↔ V.model.MemberSubset X V.P ∧
      ∀ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ → NoAtoms μ → V.hasMeasure μ →
        V.outer μ (V.traceBits X) = 0 := r.outerZero_iff X

example (V : StandardWorld) (r : Ruler V) (b : V.model.Domain) :
    MeasureAdd_d V.pairing V.w V.P b ↔ V.addsAt V.nullForAll b := r.measure_add_iff b

example :
    Boolean.sentence Prop projectGap = ⊤ ↔ additivity haarIdeal < additivity universalIdeal :=
  classical_projectGap_iff

example : Boolean.sentence SetAlgebra projectGap = ⊤ := set_project_top

example : Consistent (YesMetaZFC.SetTheory.Theory.insert projectGap ZFC) := project_consistency

example :
    ∃ (G : ReflectedGround SetAlgebra) (U : G.M.Domain → Prop) (V : StandardWorld.{2}),
      Generic_d G.M G.D G.R G.z U ∧
      Set.range G.collapse ⊂ {x | Ext_l G.names U x} ∧
      V.model = G.extension U ∧ _root_.WellFounded V.model.mem ∧
      V.model.Models projectTheory ∧ V.hasMeasure cantorHaar ∧
      (∀ X, Laws.OuterZero_d V.pairing V.w V.P X ↔
        V.model.MemberSubset X V.P ∧ V.nullForAll (V.traceBits X)) ∧
      (∀ X, Universal_d V.pairing V.w V.P X ↔ Laws.OuterZero_d V.pairing V.w V.P X) ∧
      ∃ κ δ a b n, V.model.IsHartogsNumber V.pairing κ V.w ∧
        V.model.IsHartogsNumber V.pairing δ κ ∧
        CantorMass.Add_d V.pairing V.w V.P a ∧ MeasureAdd_d V.pairing V.w V.P b ∧
        CantorMass.Non_d V.pairing V.w V.P n ∧
        V.model.MemberSubset κ a ∧ V.model.mem a b ∧
        V.model.MemberSubset δ b ∧ V.model.MemberSubset b n ∧
        ∀ F, V.atMost F κ → (∀ X, V.model.mem X F → Laws.OuterZero_d V.pairing V.w V.P X) →
          V.nullForAll (V.unionOf F) := project_extension

open Cardinal

example (ch : (𝔠 : Cardinal.{0}) = ℵ₁) : Boolean.sentence SetAlgebra firstGap = ⊤ := set_first_top ch

example (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ (G : ReflectedGround SetAlgebra) (U : G.M.Domain → Prop) (V : StandardWorld.{2}),
      Generic_d G.M G.D G.R G.z U ∧
      Set.range G.collapse ⊂ {x | Ext_l G.names U x} ∧
      V.model = G.extension U ∧ V.model.Models projectTheory ∧
      ∃ κ δ b n, V.model.IsHartogsNumber V.pairing κ V.w ∧
        V.model.IsHartogsNumber V.pairing δ κ ∧
        CantorMass.Add_d V.pairing V.w V.P κ ∧ MeasureAdd_d V.pairing V.w V.P b ∧
        CantorMass.Non_d V.pairing V.w V.P n ∧
        V.model.mem κ b ∧ V.model.MemberSubset δ b ∧ V.model.MemberSubset b n ∧
        ∀ F, V.atMost F κ → (∀ X, V.model.mem X F → Laws.OuterZero_d V.pairing V.w V.P X) →
          ∀ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ → NoAtoms μ → V.hasMeasure μ →
            V.outer μ (V.unionOf F) = 0 := first_extension ch
end

section
open ConcreteForest.RandomColumn
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.SetIdeal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.Model.Forcing
open YesMetaZFC.Model.SmallGraph
open MeasureTheory
open scoped InfinitaryCombinatorics.Forcing
open Cardinal
open InfinitaryCombinatorics.CountableSupport.Values

example : #CoverIndex = 2 ^ (𝔠 : Cardinal.{0}) := cover_size

example : ExcludesCover SetAlgebra CoverIndex := cover_excluded

example : NoDom SetAlgebra CoverIndex := set_no_dom

example : PositiveArray SetAlgebra GuardIndex := set_positive_array

example : Boolean.sentence SetAlgebra highGap = ⊤ := set_high_top

example :
    ∃ (G : ReflectedGround SetAlgebra) (U : G.M.Domain → Prop) (V : StandardWorld.{2}),
      Generic_d G.M G.D G.R G.z U ∧
      Set.range G.collapse ⊂ {x | Ext_l G.names U x} ∧
      V.model = G.extension U ∧ _root_.WellFounded V.model.mem ∧
      V.model.Models projectTheory ∧ V.model.SatisfiesSentence highGap ∧
      (∀ X, Laws.OuterZero_d V.pairing V.w V.P X ↔
        V.model.MemberSubset X V.P ∧ V.nullForAll (V.traceBits X)) ∧
      ∃ κ δ η a b n c, V.model.IsHartogsNumber V.pairing κ V.w ∧
        V.model.IsHartogsNumber V.pairing δ κ ∧ V.model.IsHartogsNumber V.pairing η δ ∧
        CantorMass.Add_d V.pairing V.w V.P a ∧ MeasureAdd_d V.pairing V.w V.P b ∧
        CantorMass.Non_d V.pairing V.w V.P n ∧
        V.model.IsCardinalOf V.pairing c V.P ∧ MeasureCov_d V.pairing V.w V.P c ∧
        V.model.MemberSubset κ a ∧ V.model.mem a b ∧
        V.model.MemberSubset δ b ∧ V.model.MemberSubset b n ∧ V.model.MemberSubset η c ∧
        ((𝔠 : Cardinal.{0}) = ℵ₁ → a = κ) ∧
        ∀ F, V.atMost F κ → (∀ X, V.model.mem X F → Laws.OuterZero_d V.pairing V.w V.P X) →
          ∀ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ → NoAtoms μ → V.hasMeasure μ →
            V.outer μ (V.unionOf F) = 0 := high_extension

example (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ (G : ReflectedGround SetAlgebra) (U : G.M.Domain → Prop) (V : StandardWorld.{2}),
      Generic_d G.M G.D G.R G.z U ∧
      Set.range G.collapse ⊂ {x | Ext_l G.names U x} ∧
      V.model = G.extension U ∧ _root_.WellFounded V.model.mem ∧
      V.model.Models projectTheory ∧
      (∀ X, Laws.OuterZero_d V.pairing V.w V.P X ↔
        V.model.MemberSubset X V.P ∧ V.nullForAll (V.traceBits X)) ∧
      ∃ κ δ η c, V.model.IsHartogsNumber V.pairing κ V.w ∧
        V.model.IsHartogsNumber V.pairing δ κ ∧ V.model.IsHartogsNumber V.pairing η δ ∧
        CantorMass.Add_d V.pairing V.w V.P κ ∧ MeasureAdd_d V.pairing V.w V.P δ ∧
        CantorMass.Non_d V.pairing V.w V.P δ ∧
        V.model.IsCardinalOf V.pairing c V.P ∧ MeasureCov_d V.pairing V.w V.P c ∧
        V.model.mem κ δ ∧ V.model.MemberSubset η c ∧
        ∀ F, V.atMost F κ → (∀ X, V.model.mem X F → Laws.OuterZero_d V.pairing V.w V.P X) →
          ∀ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ → NoAtoms μ → V.hasMeasure μ →
            V.outer μ (V.unionOf F) = 0 := second_extension ch

variable (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    (step : (2 : Cardinal.{0}) ^ 𝔠 = Order.succ (𝔠 : Cardinal.{0}))
include ch step

example : Boolean.sentence SetAlgebra minimumSpectrum = ⊤ := set_spectrum_top ch step

example : Boolean.sentence SetAlgebra measureSeparation = ⊤ := set_measure_separation ch step

example : Boolean.sentence SetAlgebra separation = ⊤ := set_chart_separation ch step

example :
    ∃ (G : ReflectedGround SetAlgebra) (U : G.M.Domain → Prop) (V : StandardWorld.{2}),
      Generic_d G.M G.D G.R G.z U ∧
      Set.range G.collapse ⊂ {x | Ext_l G.names U x} ∧
      V.model = G.extension U ∧ _root_.WellFounded V.model.mem ∧
      V.model.Models projectTheory ∧ V.model.SatisfiesSentence minimumSpectrum ∧
      V.model.SatisfiesSentence measureSeparation ∧ V.model.SatisfiesSentence separation ∧
      (∀ X, Laws.OuterZero_d V.pairing V.w V.P X ↔
        V.model.MemberSubset X V.P ∧ V.nullForAll (V.traceBits X)) ∧
      ∃ κ δ η, V.model.IsHartogsNumber V.pairing κ V.w ∧
        V.model.IsHartogsNumber V.pairing δ κ ∧ V.model.IsHartogsNumber V.pairing η δ ∧
        CantorMass.Add_d V.pairing V.w V.P κ ∧ MeasureAdd_d V.pairing V.w V.P δ ∧
        CantorMass.Non_d V.pairing V.w V.P δ ∧
        V.model.IsCardinalOf V.pairing η V.P ∧ MeasureCov_d V.pairing V.w V.P η ∧
        V.model.mem κ δ ∧ V.model.mem δ η ∧
        ∀ F, V.atMost F κ → (∀ X, V.model.mem X F → Laws.OuterZero_d V.pairing V.w V.P X) →
          ∀ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ → NoAtoms μ → V.hasMeasure μ →
            V.outer μ (V.unionOf F) = 0 := paper_extension ch step

example : Consistent (Values.withSentence measureSeparation) ∧
    Consistent (Values.withSentence separation) := joint_paper_consistency ch step

end

section
open ConcreteForest.RandomColumn
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.SetIdeal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.Model.Forcing
open YesMetaZFC.Model.SmallGraph
open MeasureTheory
open scoped InfinitaryCombinatorics.Forcing
open Cardinal
open InfinitaryCombinatorics.CountableSupport.Values

example : spectrumBoxes.Uniform := spectrum_uniform

example : IndexedSeparation SpectrumAlgebra (Set ℕ) := spectrum_indexed

example : PositiveArray SpectrumAlgebra GuardIndex := spectrum_positive

example : ExcludesCover SpectrumAlgebra CoverIndex := spectrum_excludes

example : NoDom SpectrumAlgebra CoverIndex := spectrum_no_dom

example : Boolean.sentence SpectrumAlgebra projectGap = ⊤ := product_project_top

example : Boolean.sentence SpectrumAlgebra measureSeparation = ⊤ := product_measure_top

example : Boolean.sentence SpectrumAlgebra sliceWindow = ⊤ := spectrum_slice_top

example : Boolean.sentence SpectrumAlgebra separation = ⊤ := product_chart_top

example :
    ∃ (P : Type) (r : Preorder P), (⊤ : @Completion P r) ≠ ⊥ ∧
      Boolean.sentence (@Completion P r) projectGap = ⊤ ∧
      Boolean.sentence (@Completion P r) cardinalGap = ⊤ ∧
      Boolean.sentence (@Completion P r) strictAdditivity = ⊤ ∧
      Boolean.sentence (@Completion P r) minimumSpectrum = ⊤ ∧
      Boolean.sentence (@Completion P r) measureSeparation = ⊤ ∧
      Boolean.sentence (@Completion P r) separation = ⊤ := spectrum_forcing

example : sg_structure.{0}.SatisfiesSentence spectrumAnchor := ground_spectrum_anchor

example (h : Consistent spectrumGroundTheory) :
    Consistent spectrumTheory := relative_to_spectrum_anchor h

example :
    Derives ZFC spectrumAnchor ↔ ∀ M : Structure.{0}, M.Models ZFC →
      ∀ e : ℕ → M.Domain, Function.Surjective e → M.SatisfiesSentence spectrumAnchor := spectrum_anchor_iff

example :
    ∃ (G : ReflectedGround SpectrumAlgebra) (U : G.M.Domain → Prop) (V : StandardWorld.{1}),
      Generic_d G.M G.D G.R G.z U ∧
      Set.range G.collapse ⊂ {x | Ext_l G.names U x} ∧
      V.model = G.quotientWorld U ∧ _root_.WellFounded V.model.mem ∧
      V.model.Models spectrumTheory ∧ V.model.Models projectTheory ∧
      V.model.SatisfiesSentence minimumSpectrum ∧
      V.model.SatisfiesSentence measureSeparation ∧ V.model.SatisfiesSentence separation ∧
      G.M.SatisfiesSentence spectrumAnchor ∧ (G.extension U).Models spectrumTheory ∧
      (∃ i : V.model.Domain ≃ (G.extension U).Domain,
        ∀ x y, V.model.mem x y ↔ (G.extension U).mem (i x) (i y)) ∧
      V.hasMeasure cantorHaar ∧
      (∀ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ →
        ((NoAtoms μ ∧ V.hasMeasure μ) ↔
          ∃ L, Laws.Law_d V.pairing V.w V.P L ∧ V.agrees μ L)) ∧
      (∀ L, Laws.Law_d V.pairing V.w V.P L →
        ∃! μ : Measure (ℕ → Bool), IsProbabilityMeasure μ ∧ V.agrees μ L) ∧
      (∀ X, Laws.OuterZero_d V.pairing V.w V.P X ↔
        V.model.MemberSubset X V.P ∧ V.nullForAll (V.traceBits X)) ∧
      (∀ X, Universal_d V.pairing V.w V.P X ↔ Laws.OuterZero_d V.pairing V.w V.P X) ∧
      ∃ κ δ η, V.model.IsHartogsNumber V.pairing κ V.w ∧
        V.model.IsHartogsNumber V.pairing δ κ ∧ V.model.IsHartogsNumber V.pairing η δ ∧
        CantorMass.Add_d V.pairing V.w V.P κ ∧ MeasureAdd_d V.pairing V.w V.P δ ∧
        CantorMass.Non_d V.pairing V.w V.P δ ∧
        V.model.IsCardinalOf V.pairing η V.P ∧ MeasureCov_d V.pairing V.w V.P η ∧
        CantorMass.Cof_d V.pairing V.w V.P η ∧ Boolean.DomAt_d V.pairing V.w η ∧
        V.model.mem κ δ ∧ V.model.mem δ η ∧ V.smallTrace κ δ ∧
        (∃ F, V.atMost F κ ∧
          (∀ X, V.model.mem X F → V.model.MemberSubset X V.P ∧ V.outer cantorHaar (V.traceBits X) = 0) ∧
          0 < V.outer cantorHaar (V.unionOf F)) ∧
        ∀ F, V.atMost F κ → (∀ X, V.model.mem X F → Laws.OuterZero_d V.pairing V.w V.P X) →
          ∀ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ → NoAtoms μ → V.hasMeasure μ →
            V.outer μ (V.unionOf F) = 0 := full_spectrum_extension

example : Consistent spectrumGroundTheory := spectrum_ground_consistency

example : Consistent spectrumTheory := full_spectrum_consistency

example :
    Consistent (Values.withSentence measureSeparation) ∧
    Consistent (Values.withSentence separation) := full_paper_consistency

end

end InfinitaryCombinatorics.Formalizations.UniversalNull

namespace InfinitaryCombinatorics.Formalizations.CHBracket
open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project Cubical

-- Every subset of the indicated cardinality and every natural colour.
example : Question ↔ (𝔠 ≠ (ℵ₁ : Cardinal.{0}) → ∃ c : PairColoring OmegaTwo ℕ,
    ∀ s : Set OmegaTwo, #s = ℵ₁ → ∀ k, ∃ x ∈ s, ∃ y ∈ s, x < y ∧ c.color x y = k) :=
  question_iff

-- The large cardinal, the actual completion, and the quantifiers over names.
example {κ : Cardinal.{0}} [OrderBot (Stage κ)] (m : MeasureAt κ)
    {Y : Type} [Nonempty Y] [Finite Y] (v : ColorName (Stage κ) (B κ) Y)
    (b : B κ) (hb : b ≠ ⊥) :
    ∃ d ≤ b, d ≠ ⊥ ∧ ∃ u : SelectionName (Stage κ) (B κ), ∃ a c : Y,
      ∀ α β, α ≠ β → ∀ i j,
        d ⊓ u.cell α i ⊓ u.cell β j ≤ v.cell i j a ⊔ v.cell i j c :=
  m.two v b hb

example {κ : Cardinal.{0}} [OrderBot (Stage κ)] (m : MeasureAt κ)
    (v : ColorName (Stage κ) (B κ) ℕ) (b : B κ) (hb : b ≠ ⊥) :
    ∃ d ≤ b, d ≠ ⊥ ∧ ∃ u : SelectionName (Stage κ) (B κ), ∃ r : Fin 3, ∀ n : ℕ,
      ∀ α β, α ≠ β → ∀ i j,
        d ⊓ u.cell α i ⊓ u.cell β j ⊓ v.cell i j (3 * n + r.val) = ⊥ :=
  residue_avoided m.two v b hb

-- One and the same pure membership sentence and its literal negation.
example {κ : Cardinal.{0}} (h : Nonempty (MeasureAt κ)) :
    ¬ Derives ZFC Object.question ∧
    ¬ Derives ZFC ⟨.neg Object.question.formula,Object.question.freeClosed⟩ :=
  Object.question_undecided h

example {κ : Cardinal.{0}} (h : Nonempty (MeasureAt κ)) :
    Consistent (YesMetaZFC.SetTheory.Theory.insert Object.strong
      (YesMetaZFC.SetTheory.Theory.insert Object.continuumTwo ZFC)) ∧
    Consistent (YesMetaZFC.SetTheory.Theory.insert (Object.negate Object.strong)
      (YesMetaZFC.SetTheory.Theory.insert Object.continuumTwo ZFC)) ∧
    (¬ Derives (Object.add Object.continuumTwo ZFC) Object.strong ∧
      ¬ Derives (Object.add Object.continuumTwo ZFC) (Object.negate Object.strong)) :=
  (Object.independence h).1

example {κ : Cardinal.{0}} (h : Nonempty (MeasureAt κ)) :
    ¬ Derives (Object.add Object.notCH ZFC) Object.strong ∧
    ¬ Derives (Object.add Object.notCH ZFC) (Object.negate Object.strong) :=
  (Object.independence h).2.1.2.2

example : Consistent (YesMetaZFC.SetTheory.Theory.insert Object.allColors ZFC) :=
  Object.ProductModel.consistent

#print axioms Cubical.MeasureAt.two
#print axioms Object.measurable_consistent
#print axioms Object.ProductModel.consistent
#print axioms Object.independence
#print axioms Object.question_undecided

-- The quantifiers over the number of colours, the relation, the
-- large subset and both witnesses all live inside the same structure.
example {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)
    (w k c : M.Domain) : Object.AllFinite_d I w k c ↔
    ∀ d, M.mem d w → (∃ e, M.mem e d) → ∀ R, Object.Paint_d I d c R →
      ∃ A, M.MemberSubset A c ∧ M.Equinumerous I k A ∧
      ∃ a, M.mem a d ∧ ∃ b, M.mem b d ∧ ∀ x, M.mem x A → ∀ y, M.mem y A →
        x ≠ y → Object.Edge_d I R x y a ∨ Object.Edge_d I R x y b := Iff.rfl

example {κ : Cardinal.{0}} (h : Nonempty (MeasureAt κ)) :
    Consistent (Object.add Object.twoColors
      (Object.add (Object.negate Object.strong) (Object.add Object.continuumTwo ZFC))) :=
  Object.measurable_full h

example : Derives ZF
    ⟨.imp Object.twoColors.formula (.neg Object.strong.formula),
      Object.twoColors.freeClosed,Object.strong.freeClosed⟩ := Object.finite_imp_zf

example : Derives ZF (Object.implies Object.continuumTwo Object.notCH) :=
  Object.continuum_imp

example {κ : Cardinal.{0}} (h : Nonempty (MeasureAt κ)) :
    Object.Splits (Object.add Object.continuumTwo ZFC) Object.twoColors ∧
    Object.Splits (Object.add Object.notCH ZFC) Object.twoColors ∧
    Object.Splits ZFC Object.twoColors := Object.measurable_finite_splits h

#print axioms Object.LargeModels.complete
#print axioms Object.all_finite
#print axioms Object.measurable_full
#print axioms Object.finite_imp_zf
#print axioms Object.continuum_imp
#print axioms Object.measurable_finite_splits

-- Compare arbitrary presentations of the same countable support
-- recursion at every cut, including the complete embeddings.
example {Λ : Type} [LinearOrder Λ] [WellFoundedLT Λ] [OrderBot Λ]
    (D : Λ → Type) [∀ i, Inhabited (D i)] (T : System.{0} (WithTop Λ))
    (h : CS.Iterates T D) :
    ∃ e : ∀ t, Forcing.Completion (Plan D t) ≃o T.BA t,
      ∀ s t, ∀ l : s ≤ t, ∀ x,
        e t (Plan.includeAt D l x) = T.incl l (e s x) := CS.compareCharts h

-- Both name forcings are explicit, in the stated order.
example {Λ : Type} [LinearOrder Λ] [WellFoundedLT Λ] [OrderBot Λ]
    (D : Λ → Type) [∀ i, Inhabited (D i)] {i : Λ} {t : WithTop Λ}
    (h : NextCut i t) :
    ∃ e : Forcing.Completion (CollapseStep (Trees.Step (Plan D (↑i : WithTop Λ)))
        OmegaOne (D i)) ≃o Forcing.Completion (Plan D t),
      ∀ b : Forcing.Completion (Plan D (↑i : WithTop Λ)),
        e (CollapseStep.projection.embed (Trees.Step.projection.embed b)) =
          Plan.includeAt D h.lt.le b := ⟨Plan.nextIso h,Plan.next_commutes h⟩

example {Λ : Type} [LinearOrder Λ] [WellFoundedLT Λ] [OrderBot Λ]
    (D : Λ → Type) [∀ i, Inhabited (D i)] {t : WithTop Λ} (h : Plan.LimitCut t) :
    ∃ e : Forcing.Completion (Plan.Threads D t) ≃o Forcing.Completion (Plan D t),
      ∀ (v : Plan.Threads D t) (i : Iio t),
        Forcing.project (Plan.includeAt D (mem_Iio.mp i.property).le)
          (e (Forcing.cone v)) = v.val i := ⟨Plan.limitIso h,Plan.limit_projects h⟩

-- The actual check names of the ground ordinals are fixed.
open Forcing.Boolean in
example {κ : Cardinal.{0}} [OrderBot (Stage κ)] (m : MeasureAt κ)
    (T : System.{0} (WithTop (Stage κ))) (h : CS.Iterates T (@Chip (Stage κ) _)) :
    Nontrivial (T.BA ⊤) ∧
    Object.atValue (A := T.BA ⊤) (ordName (ℵ₁ : Cardinal).ord) (ordName κ.ord) = ⊤ ∧
    (∀ C : Type, Finite C → Nonempty C → BooleanTwo (Stage κ) (T.BA ⊤) C) ∧
    sentence (T.BA ⊤) Object.fullCountermodel = ⊤ := Object.iteration_result m T h

#print axioms Plan.next_commutes
#print axioms Plan.limit_projects
#print axioms CS.charts
#print axioms CS.compatibleIso
#print axioms Object.iteration_exists
#print axioms Object.iteration_result

-- The reverse direction uses an actual homogeneous subset of exact size.
open Forcing.Boolean in
example {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)
    (z : M.Models ZFC) {w k c R} (hw : M.IsOmega w) (hk : FirstUncountable_d I w k)
    (hc : NextCard_d I k c) (h : Object.CH_d I) (paint : Object.Paint_d I w c R) :
    ∃ A, M.MemberSubset A c ∧ M.Equinumerous I k A ∧ ∃ n, M.mem n w ∧
      ∀ x, M.mem x A → ∀ y, M.mem y A → x ≠ y → Object.Edge_d I R x y n :=
  Object.ch_homogeneous I z hw hk hc h paint

example : Derives ZFC (Object.implies Object.strong Object.notCH) :=
  Object.strong_imp_notCH
example : Derives ZFC (Object.implies Object.ch Object.twoColors) :=
  Object.ch_imp_finite
example : Derives ZF
    (Object.iffSentence Object.ch (ch_sentence_l kpair_convention_l)) :=
  Object.native_ch_zf

example {κ : Cardinal.{0}} (h : Nonempty (MeasureAt κ)) :
    Object.Splits (ZFC_not_CH kpair_convention_l) Object.strong :=
  Object.native_notCH_splits h

example {κ : Cardinal.{0}} (h : Nonempty (MeasureAt κ)) :
    Object.Splits ZFC (Object.iffSentence Object.notCH Object.strong) :=
  Object.equivalence_splits h

-- Sharpness uses a single colouring and exactly two distinct labels.
open Forcing.Boolean in
example {M : Structure.{1}} (I : kpair_convention_l.Interpretation M) :
    Object.Binary_d I ↔ ∃ w k c, M.IsOmega w ∧ FirstUncountable_d I w k ∧
      NextCard_d I k c ∧ ∃ d, M.mem d w ∧
        (∃ a, M.mem a d ∧ ∃ b, M.mem b d ∧ a ≠ b ∧ ∀ n, M.mem n d → n = a ∨ n = b) ∧
        ∃ R, Object.Paint_d I d c R ∧ ∀ A, M.MemberSubset A c →
          M.Equinumerous I k A → ∀ n, M.mem n d →
            ∃ x, M.mem x A ∧ ∃ y, M.mem y A ∧ x ≠ y ∧ Object.Edge_d I R x y n := Iff.rfl

example : Derives ZFC (Object.iffSentence Object.binaryStrong Object.notCH) :=
  Object.binary_iff_notCH

example {κ : Cardinal.{0}} (h : Nonempty (MeasureAt κ)) :
    Consistent (Object.add Object.binaryStrong (Object.add Object.twoColors
      (Object.add (Object.negate Object.strong) (Object.add Object.continuumTwo ZFC)))) :=
  Object.measurable_sharp h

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

-- Over bare ZFC the CH model suffices for the opposite sign.
-- None of the following statements has a large cardinal hypothesis.
example : Object.Splits ZFC Object.strong ∧ Object.Splits ZFC Object.twoColors ∧
    Object.Splits ZFC Object.binaryStrong := Object.over_zfc

example : Consistent (Object.add Object.strong (ZFC_not_CH kpair_convention_l)) :=
  Object.positive_background.2.1

example : ¬ Derives ZFC (Object.negate Object.question) :=
  Object.positive_question.2.1

#print axioms Object.over_zfc
#print axioms Object.positive_background
#print axioms Object.positive_question

-- A colouring is now an actual set function. Its domain is exactly
-- the collection of unordered pairs of distinct vertices.
open Forcing.Boolean in
example {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)
    (d k c : M.Domain) : Object.Unordered.Spectrum_d I d k c ↔
    ∃ E, (∀ u, M.mem u E ↔
      ∃ x, M.mem x c ∧ ∃ y, M.mem y c ∧ x ≠ y ∧ ∀ z, M.mem z u ↔ z = x ∨ z = y) ∧
      ∃ F, M.IsSetFunctionFromTo I F E d ∧
        ∀ A, M.MemberSubset A c → M.Equinumerous I k A → ∀ n, M.mem n d →
          ∃ u, M.mem u E ∧ M.MemberSubset u A ∧ M.PairMember I u n F := Iff.rfl

example : Derives ZF
    (Object.iffSentence Object.Unordered.question Object.question) :=
  Object.Unordered.conversions.2.2.2

example {κ : Cardinal.{0}} (h : Nonempty (MeasureAt κ)) :
    Object.Splits (Object.add Object.continuumTwo ZFC) Object.Unordered.strong ∧
    Object.Splits (ZFC_not_CH kpair_convention_l) Object.Unordered.strong ∧
    Object.Splits ZFC (Object.implies (not_ch_sentence_l kpair_convention_l)
      Object.Unordered.strong) := Object.Unordered.independence h

example {κ : Cardinal.{0}} (h : Nonempty (MeasureAt κ)) :
    Consistent (Object.add Object.Unordered.binary (Object.add Object.Unordered.finite
      (Object.add (Object.negate Object.Unordered.strong)
        (Object.add Object.continuumTwo ZFC)))) := Object.Unordered.sharp h

open Forcing.Boolean in
example {κ : Cardinal.{0}} [OrderBot (Stage κ)] (m : MeasureAt κ)
    (T : System.{0} (WithTop (Stage κ))) (h : CS.Iterates T (@Chip (Stage κ) _)) :
    Nontrivial (T.BA ⊤) ∧ Object.Unordered.atPairs (A := T.BA ⊤)
      (ordName (ℵ₁ : Cardinal).ord) (ordName κ.ord) = ⊤ := Object.Unordered.iteration m T h

#print axioms Object.Unordered.conversions
#print axioms Object.Unordered.independence
#print axioms Object.Unordered.sharp
#print axioms Object.Unordered.iteration

-- Exact agreement with the small graph universe. All native subsets
-- and all native maps on the presented sets are represented there.
open Constructible.Universe in
example : V.{0}.SatisfiesSentence Object.Unordered.question ↔
    (𝔠 ≠ (ℵ₁ : Cardinal.{0}) → ¬ BracketArrow.{0} (Order.succ ℵ₁) ℵ₁ ℵ₀) :=
  Native.literal

open Constructible.Universe in
example : V.{0}.SatisfiesSentence Object.Unordered.finite ↔
    ∀ d : ℕ, 0 < d → TwoBound OmegaTwo (Fin d) ℵ₁ :=
  Native.literal_finite

open Constructible.Universe in
example : V.{0}.SatisfiesSentence Object.Unordered.binary ↔
    ¬ BracketArrow.{0} (Order.succ ℵ₁) ℵ₁ 2 := Native.literal_binary

open Constructible.Universe in
example : V.{0}.SatisfiesSentence Object.continuumTwo ↔
    (𝔠 : Cardinal.{0}) = Order.succ ℵ₁ := Native.continuum_two

example (κ : Cardinal.{0}) :
    YesMetaZFC.SetTheory.LargeCardinal.Measurable_d Native.I (Native.Measures.base κ) ↔
      Nonempty (MeasureAt κ) := Native.measurable_iff κ

open Constructible.Universe in
example : V.{0}.SatisfiesSentence Native.hasMeasure ↔ ∃ κ, Nonempty (MeasureAt κ) :=
  Native.measure_sentence

#print axioms Native.literal
#print axioms Native.literal_finite
#print axioms Native.literal_binary
#print axioms Native.binary_threshold
#print axioms Native.measurable_iff
#print axioms Native.independence

-- The subset and the residue are chosen before the quotient.
open Constructible.Universe in
example : V.{0}.SatisfiesSentence Object.Unordered.missingClass ↔
    ∀ f : PairColoring OmegaTwo ℕ, ∃ s : Set OmegaTwo, #s = ℵ₁ ∧
      ∃ r : Fin 3, ∀ q : ℕ, f.Omits s (3*q+r.val) := Native.literal_residues

example : Derives ZF (Object.implies Object.Unordered.finite Object.Unordered.missingClass) ∧
    Derives ZF (Object.implies Object.Unordered.missingClass
      (Object.negate Object.Unordered.strong)) :=
  ⟨Object.Unordered.finite_imp_class,Object.Unordered.class_imp_negative⟩

example : Derives ZFC (Object.implies Object.Unordered.strong
      (not_ch_sentence_l kpair_convention_l)) ∧
    Derives ZFC (Object.iffSentence Object.Unordered.binary
      (not_ch_sentence_l kpair_convention_l)) :=
  ⟨Object.Unordered.reverse_ch,Object.Unordered.threshold⟩

example {κ : Cardinal.{0}} (h : Nonempty (MeasureAt κ)) :
    Consistent (Object.add Object.Unordered.missingClass
      (Object.add Object.Unordered.binary (Object.add Object.Unordered.finite
        (Object.add (Object.negate Object.Unordered.strong)
          (Object.add Object.continuumTwo ZFC))))) := Object.Unordered.counterexample h

open Forcing.Boolean in
example {κ : Cardinal.{0}} [OrderBot (Stage κ)] (m : MeasureAt κ)
    (T : System.{0} (WithTop (Stage κ))) (h : CS.Iterates T (@Chip (Stage κ) _)) :
    sentence (T.BA ⊤) Object.Unordered.missingClass = ⊤ :=
  Object.Unordered.iteration_class (Object.iteration_result m T h)

#print axioms Object.Unordered.finite_imp_class
#print axioms Object.Unordered.class_imp_negative
#print axioms Object.Unordered.reverse_ch
#print axioms Object.Unordered.threshold
#print axioms Object.Unordered.counterexample
#print axioms Object.Unordered.iteration_class
#print axioms Native.literal_residues

-- A single subset parameter. Closure is for actual sequences of
-- every shorter ordinal length, with literal agreement on subsets of κ.
example {κ : Cardinal.{0}} : IsStronglyRamsey κ ↔
    ℵ₀ < κ ∧ ∀ x : ZFSet.{0}, x ⊆ κ.ord.toZFSet →
      ∃ C : Ramsey.Witness κ, x ∈ C.W.U := Iff.rfl

example {κ : Cardinal.{0}} (C : Ramsey.Witness κ) :
    C.W.U.card = κ ∧ κ.ord.toZFSet ∈ C.W.U ∧
      (∀ (i : Stage κ) (f : Set.Iio i → ZFSet.{0}), (∀ a, f a ∈ C.W.U) →
        ZFSet.range (fun a => ZFSet.pair (Ramsey.idx a.val) (f a)) ∈ C.W.U) ∧
      (∀ i : Stage κ, C.e.j (Ramsey.idx i) = Ramsey.idx i) ∧
      κ.ord.toZFSet ∈ C.e.j κ.ord.toZFSet ∧
      ∀ x : ZFSet.{0}, x ⊆ κ.ord.toZFSet → (x ∈ C.W.U ↔ x ∈ C.V.U) :=
  ⟨C.size,C.base,C.closed,C.fixed,C.moves,C.preserves⟩

example {κ : Cardinal.{0}} (h : IsStronglyRamsey κ) :
    κ.IsInaccessible ∧ ∀ D : Set (Operation κ), #D ≤ κ → ∃ M : Hull κ,
      ∀ d ∈ D, ∀ f : ℕ → Stage κ → Stage κ, (∀ n, f n ∈ M.S) →
        (fun i => d (fun n => f n i)) ∈ M.S :=
  ⟨h.hasHulls.inaccessible,h.hasHulls.enough⟩

example {κ : Cardinal.{0}} (h : IsStronglyRamsey κ) [OrderBot (Stage κ)]
    {Y : Type} [Nonempty Y] [Finite Y] (v : ColorName (Stage κ) (B κ) Y)
    (b : B κ) (hb : b ≠ ⊥) :
    ∃ d ≤ b, d ≠ ⊥ ∧ ∃ u : SelectionName (Stage κ) (B κ), ∃ a c : Y,
      ∀ α β, α ≠ β → ∀ i j,
        d ⊓ u.cell α i ⊓ u.cell β j ≤ v.cell i j a ⊔ v.cell i j c :=
  Object.ramsey_two h v b hb

example {κ : Cardinal.{0}} (h : IsStronglyRamsey κ) :
    ¬ Derives ZFC Object.question ∧
    ¬ Derives ZFC ⟨.neg Object.question.formula,Object.question.freeClosed⟩ :=
  Object.ramsey_undecided h

example {κ : Cardinal.{0}} (h : IsStronglyRamsey κ) :
    Object.Splits (Object.add Object.continuumTwo ZFC) Object.strong ∧
    Object.Splits (Object.add Object.notCH ZFC) Object.strong ∧
    Object.Splits ZFC Object.question :=
  Object.ramsey_independence h

#print axioms Cubical.Ramsey.graphs
#print axioms Cubical.Ramsey.Measured.Prepared.trace
#print axioms Cubical.IsStronglyRamsey.hasHulls
#print axioms Object.ramsey_two
#print axioms Object.ramsey_independence
#print axioms Object.ramsey_undecided

example {κ : Cardinal.{0}} (h : IsStronglyRamsey κ) :
    Consistent (Object.add Object.twoColors
      (Object.add (Object.negate Object.strong) (Object.add Object.continuumTwo ZFC))) :=
  Object.ramsey_full h

example {κ : Cardinal.{0}} (h : IsStronglyRamsey κ) :
    Object.Splits (Object.add Object.continuumTwo ZFC) Object.twoColors ∧
    Object.Splits (Object.add Object.notCH ZFC) Object.twoColors ∧
    Object.Splits ZFC Object.twoColors := Object.ramsey_finite_splits h

#print axioms Object.ramsey_full
#print axioms Object.ramsey_finite_splits

example {κ : Cardinal.{0}} [OrderBot (Stage κ)] (m : IsStronglyRamsey κ)
    (T : System.{0} (WithTop (Stage κ))) (h : CS.Iterates T (@Chip (Stage κ) _)) :
    Object.IterationConclusion κ (T.BA ⊤) := Object.ramsey_iteration m T h

#print axioms Object.ramsey_iteration

example {κ : Cardinal.{0}} (h : IsStronglyRamsey κ) :
    Consistent (Object.add Object.binaryStrong (Object.add Object.twoColors
      (Object.add (Object.negate Object.strong) (Object.add Object.continuumTwo ZFC)))) :=
  Object.ramsey_sharp h

example {κ : Cardinal.{0}} (h : IsStronglyRamsey κ) :
    Object.Splits ZFC (Object.iffSentence Object.notCH Object.strong) :=
  Object.ramsey_equivalence h

example {κ : Cardinal.{0}} (h : IsStronglyRamsey κ) :
    Object.Splits (ZFC_not_CH kpair_convention_l) Object.strong := Object.ramsey_native h

#print axioms Object.ramsey_equivalence
#print axioms Object.ramsey_sharp
#print axioms Object.ramsey_native

example {κ : Cardinal.{0}} (h : IsStronglyRamsey κ) :
    Object.Splits (Object.add Object.continuumTwo ZFC) Object.Unordered.strong ∧
    Object.Splits (ZFC_not_CH kpair_convention_l) Object.Unordered.strong ∧
    Object.Splits ZFC Object.Unordered.question :=
  Object.Unordered.ramsey_independence h

example {κ : Cardinal.{0}} (h : IsStronglyRamsey κ) :
    Consistent (Object.add Object.Unordered.missingClass
      (Object.add Object.Unordered.binary (Object.add Object.Unordered.finite
        (Object.add (Object.negate Object.Unordered.strong)
          (Object.add Object.continuumTwo ZFC))))) := Object.Unordered.ramsey_counterexample h

open Forcing.Boolean in
example {κ : Cardinal.{0}} [OrderBot (Stage κ)] (m : IsStronglyRamsey κ)
    (T : System.{0} (WithTop (Stage κ))) (h : CS.Iterates T (@Chip (Stage κ) _)) :
    Nontrivial (T.BA ⊤) ∧ Object.Unordered.atPairs (A := T.BA ⊤)
      (ordName (ℵ₁ : Cardinal).ord) (ordName κ.ord) = ⊤ ∧
      sentence (T.BA ⊤) Object.Unordered.missingClass = ⊤ :=
  Object.Unordered.ramsey_iteration m T h

#print axioms Object.Unordered.ramsey_independence
#print axioms Object.Unordered.ramsey_counterexample
#print axioms Object.Unordered.ramsey_iteration

-- The implication between the two hypotheses uses neither normality nor
-- an elementary embedding supplied as an additional premise.
example {κ : Cardinal.{0}} (h : IsMeasurable κ) :
    ℵ₀ < κ ∧ ∀ x : ZFSet.{0}, x ⊆ κ.ord.toZFSet →
      ∃ C : Ramsey.Witness κ, x ∈ C.W.U :=
  h.stronglyRamsey

example {κ : Cardinal.{0}} (m : MeasureAt κ) (x : ZFSet.{0})
    (s : Set ZFSet.{0}) (size : #s ≤ Cardinal.lift.{1} κ)
    (hx : x ∈ s) (trans : ∀ a ∈ s, ∀ b ∈ a, b ∈ s) :
    ∃ C : Ramsey.Witness κ, x ∈ C.W.U :=
  m.reflect x ⟨s,size,hx,trans⟩

example {κ : Cardinal.{0}} (h : IsMeasurable κ) :
    Consistent Object.Unordered.countertheory :=
  Object.Unordered.ramsey_counterexample h.stronglyRamsey

#print axioms Cubical.Ramsey.Reflection.Frame.los
#print axioms Cubical.MeasureAt.reflect
#print axioms Cubical.IsMeasurable.stronglyRamsey

-- Only countable external closure and true internal sequences of subsets.
example {κ : Cardinal.{0}} : Ramsey.SectionNine κ ↔
    κ.IsInaccessible ∧ ∀ a : ZFSet.{0}, Ramsey.Reflection.Light κ a →
      ∃ W : Ramsey.World, W.U.card = κ ∧ W.hasWellOrders ∧ a ∈ W.U ∧
        κ.ord.toZFSet ∈ W.U ∧ ZFSet.vonNeumann κ.ord ∈ W.U ∧
        (∀ f : ℕ → ZFSet.{0}, (∀ n, f n ∈ W.U) →
          ZFSet.range (fun n : ℕ => ZFSet.pair (Ordinal.toZFSet n) (f n)) ∈ W.U) ∧
        ∃ m : Ramsey.ModelMeasure W κ, m.Normal := Iff.rfl

example {κ : Cardinal.{0}} {W : Ramsey.World} (m : Ramsey.ModelMeasure W κ) :
    (∀ A ∈ m.large, Ramsey.subsetCode A ∈ W.U) ∧
    (∀ (k : Stage κ) (v : Set.Iio k → Set (Stage κ)),
      ZFSet.range (fun a => ZFSet.pair (Ramsey.idx a.val) (Ramsey.subsetCode (v a))) ∈ W.U →
        (∀ i, v i ∈ m.large) → (⋂ i, v i) ∈ m.large) ∧
    (∀ v : Stage κ → Set (Stage κ),
      ZFSet.range (fun i => ZFSet.pair (Ramsey.idx i) (Ramsey.subsetCode (v i))) ∈ W.U →
        Ramsey.subsetCode {i | v i ∈ m.large} ∈ W.U) :=
  ⟨m.internal,m.complete,m.amenable⟩

open Forcing.Boolean in
example {κ : Cardinal.{0}} [OrderBot (Stage κ)] (a : Ramsey.SectionNine κ)
    (T : System.{0} (WithTop (Stage κ))) (it : CS.Iterates T (@Chip (Stage κ) _)) :
    (Nontrivial (T.BA ⊤) ∧ Object.exactValue (T.BA ⊤) κ = ⊤ ∧
      (∀ C : Type, Finite C → Nonempty C → BooleanTwo (Stage κ) (T.BA ⊤) C) ∧
      sentence (T.BA ⊤) Object.fullCountermodel = ⊤) ∧
    Object.Unordered.atPairs (A := T.BA ⊤)
      (ordName (ℵ₁ : Cardinal).ord) (ordName κ.ord) = ⊤ ∧
    sentence (T.BA ⊤) Object.Unordered.missingClass = ⊤ :=
  Object.Unordered.sectionNine a T it

example {κ : Cardinal.{0}} (h : Ramsey.LocalMeasures κ) :
    Consistent (Object.add Object.Unordered.missingClass
      (Object.add Object.Unordered.binary (Object.add Object.Unordered.finite
        (Object.add (Object.negate Object.Unordered.strong)
          (Object.add Object.continuumTwo ZFC))))) := Object.Unordered.local_counterexample h

example {κ : Cardinal.{0}} (h : Ramsey.SectionNine κ) :
    Object.Splits (Object.add Object.continuumTwo ZFC) Object.Unordered.strong ∧
    Object.Splits (ZFC_not_CH kpair_convention_l) Object.Unordered.strong ∧
    Object.Splits ZFC Object.Unordered.question :=
  (Object.Unordered.sectionNine_independence h).2

#print axioms Cubical.Ramsey.SectionNine.hasHulls
#print axioms Cubical.Ramsey.LocalMeasures.hasHulls
#print axioms Object.Unordered.local_iteration
#print axioms Object.Unordered.sectionNine_independence

-- One common host at each chosen height and all subsets as parameters.
example {κ : Cardinal.{0}} : Ramsey.OmegaOneRamsey κ ↔
    ℵ₀ < κ ∧ ∀ ρ : Cardinal.{0}, ∃ θ > ρ, θ.IsRegular ∧
      ∃ V : Ramsey.World, (∀ x, x ∈ V.U ↔ ∃ c < θ, Ramsey.Reflection.Light c x) ∧
        ∀ A : ZFSet.{0}, A ⊆ κ.ord.toZFSet → ∃ M : Ramsey.Part V, M.X.card = κ ∧
          M.Indexed κ ∧ A ∈ M.X ∧ M.closed ∧ Nonempty (M.Embedding κ) := Iff.rfl

example {κ : Cardinal.{0}} {V : Ramsey.World} {M : Ramsey.Part V}
    (s : M.Indexed κ) (J : M.Embedding κ) :
    (∀ i : Stage κ, J.j (Ramsey.idx i) = Ramsey.idx i) ∧
      κ.ord.toZFSet ∈ J.j κ.ord.toZFSet ∧
    (∀ x : ZFSet.{0}, x ⊆ κ.ord.toZFSet → (x ∈ M.X ↔ x ∈ J.N.U)) ∧
    (∀ x : ZFSet.{0}, x ⊆ κ.ord.toZFSet → (x ∈ M.W.U ↔ x ∈ J.N.U)) :=
  ⟨J.fixed,J.moves,J.preserves,(J.seed s).preserves⟩

example {κ : Cardinal.{0}} {V : Ramsey.World} {M : Ramsey.Part V}
    (d : Ramsey.NormalFamily M.X κ) (s : M.Indexed κ) (u : ℵ₀ < κ) (c : M.closed) :
    (d.measure s u).Normal ∧ WellFounded d.below ∧ M.W.omegaClosed :=
  ⟨d.induced_normal s u,d.good s u c,s.omegaClosed u c⟩

example {κ : Cardinal.{0}} (S : Ramsey.InternalPower.Source κ) :
    S.world.M.Models Ramsey.Minus ∧
    (∀ i : Stage κ, S.j (Ramsey.idx i) = Ramsey.idx i) ∧
    S.collapse S.diag = κ.ord.toZFSet ∧ κ.ord.toZFSet ∈ S.j κ.ord.toZFSet ∧
    ∀ x : ZFSet.{0}, x ⊆ κ.ord.toZFSet → (x ∈ S.W.U ↔ x ∈ S.world.U) :=
  ⟨S.world.theory,S.fixed,S.diagonal,S.moves,S.seed.preserves⟩

example {κ : Cardinal.{0}} :
    (Ramsey.OmegaOneRamsey κ ↔ Ramsey.OmegaOneRamseyFilter κ) ∧
    (Ramsey.OmegaOneRamseyFilter κ → Ramsey.SectionNine κ) ∧
    (Ramsey.OmegaOneRamsey κ → Ramsey.SectionNine κ) ∧
    (IsStronglyRamsey κ → Ramsey.SectionNine κ) :=
  ⟨Ramsey.omegaOne_iff_filter,Ramsey.OmegaOneRamseyFilter.sectionNine,
    Ramsey.OmegaOneRamsey.sectionNine,Ramsey.sectionNine_of_strong⟩

example {κ : Cardinal.{0}} (h : IsMeasurable κ) :
    IsStronglyRamsey κ ∧ Ramsey.OmegaOneRamsey κ ∧ Ramsey.OmegaOneRamseyFilter κ ∧
      Ramsey.FilterReflection κ ∧ Ramsey.SectionNine κ ∧ Ramsey.LocalMeasures κ :=
  h.all_sources

open Forcing.Boolean in
example {κ : Cardinal.{0}} [OrderBot (Stage κ)] (a : Ramsey.OmegaOneRamsey κ)
    (T : System.{0} (WithTop (Stage κ))) (it : CS.Iterates T (@Chip (Stage κ) _)) :
    (Nontrivial (T.BA ⊤) ∧ Object.exactValue (T.BA ⊤) κ = ⊤ ∧
      (∀ C : Type, Finite C → Nonempty C → BooleanTwo (Stage κ) (T.BA ⊤) C) ∧
      sentence (T.BA ⊤) Object.fullCountermodel = ⊤) ∧
    Object.Unordered.atPairs (A := T.BA ⊤)
      (ordName (ℵ₁ : Cardinal).ord) (ordName κ.ord) = ⊤ ∧
    sentence (T.BA ⊤) Object.Unordered.missingClass = ⊤ :=
  Object.Unordered.omegaOne_iteration a T it

example {κ : Cardinal.{0}} (h : Ramsey.OmegaOneRamseyFilter κ) :
    Consistent Object.Unordered.countertheory ∧
    Object.Splits (Object.add Object.continuumTwo ZFC) Object.Unordered.strong ∧
    Object.Splits (ZFC_not_CH kpair_convention_l) Object.Unordered.strong ∧
    Object.Splits ZFC Object.Unordered.question :=
  Object.Unordered.filter_independence h

#print axioms Cubical.Ramsey.omegaOne_iff_filter
#print axioms Cubical.Ramsey.InternalPower.Source.los
#print axioms Cubical.Ramsey.sectionNine_of_strong
#print axioms Cubical.Ramsey.OmegaOneRamsey.sectionNine
#print axioms Cubical.IsMeasurable.all_sources
#print axioms Native.all_sources
#print axioms Object.Unordered.omegaOne_iteration
#print axioms Object.Unordered.omegaOne_independence
#print axioms Object.Unordered.filter_independence

-- The domain consists of two-element sets and the spectrum is an ordinary image.
open Constructible.Universe EdgeImages in
example : V.{0}.SatisfiesSentence Object.Unordered.question ↔
    (𝔠 ≠ (ℵ₁ : Cardinal.{0}) → ∃ f : {p : Set OmegaTwo // p.encard = 2} → ℕ,
      ∀ A : Set OmegaTwo, #A = ℵ₁ → f '' {p | p.val ⊆ A} = Set.univ) :=
  question_on_pairs

open Constructible.Universe EdgeImages in
example : V.{0}.SatisfiesSentence Object.Unordered.strong ↔
    ∃ f : Edges OmegaTwo → ℕ, ∀ A : Set OmegaTwo, ¬ A.Countable →
      f '' {p | p.val ⊆ A} = Set.univ :=
  strong_on_uncountable

open Constructible.Universe EdgeImages in
example : V.{0}.SatisfiesSentence Object.Unordered.finite ↔
    ∀ d : ℕ, 0 < d → ∀ f : Edges OmegaTwo → Fin d, ∃ A : Set OmegaTwo,
      #A = ℵ₁ ∧ (f '' {p | p.val ⊆ A}).encard ≤ 2 :=
  finite_on_pairs

open Constructible.Universe EdgeImages in
example : V.{0}.SatisfiesSentence Object.Unordered.binary ↔
    ∃ f : Edges OmegaTwo → Bool, ∀ A : Set OmegaTwo,
      #A = ℵ₁ → f '' {p | p.val ⊆ A} = Set.univ :=
  binary_on_pairs

open Constructible.Universe EdgeImages in
example : V.{0}.SatisfiesSentence Object.Unordered.missingClass ↔
    ∀ f : Edges OmegaTwo → ℕ, ∃ A : Set OmegaTwo, #A = ℵ₁ ∧
      ∃ r : Fin 3, ∀ q : ℕ, 3*q+r.val ∉ f '' {p | p.val ⊆ A} :=
  residues_on_pairs

-- The two signs use the same two background assumptions.
open Object in
example {κ : Cardinal.{0}} (h : Nonempty (MeasureAt κ)) :
    Consistent (add Unordered.question (add Unordered.strong
      (add continuumTwo (ZFC_not_CH kpair_convention_l)))) ∧
    Consistent (add (negate Unordered.question) (add Unordered.missingClass
      (add Unordered.binary (add Unordered.finite (add (negate Unordered.strong)
        (add continuumTwo (ZFC_not_CH kpair_convention_l))))))) ∧
    Object.Splits (add continuumTwo (ZFC_not_CH kpair_convention_l)) Unordered.strong ∧
    Object.Splits ZFC Unordered.question := Object.Joint.measurable h

open Forcing.Boolean in
example {κ : Cardinal.{0}} [OrderBot (Stage κ)] (m : MeasureAt κ)
    (T : System.{0} (WithTop (Stage κ))) (it : CS.Iterates T (@Chip (Stage κ) _)) :
    ∀ b : T.BA ⊤, b ≠ ⊥ →
      ∃ U : Point (T.BA ⊤), U.holds b ∧ U.model.Models Object.Joint.negative :=
  (Object.Joint.all_presentations m T it).2.2.2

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
