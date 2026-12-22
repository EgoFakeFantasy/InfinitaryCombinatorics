import InfinitaryCombinatorics
import Formalizations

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

#print axioms derives_hullLaw
#print axioms Laws.derives_allProbabilities
#print axioms Laws.derives_borelIsomorphism
#print axioms Samples.derives_representation
#print axioms Samples.derives_denseProbability
#print axioms Prefix.derives_emptyInput
#print axioms derives_endgameStep
#print axioms RandomInput.derives_exhaustiveProbability
#print axioms RandomInput.derives_fairProbability
#print axioms derives_finalTestStep
#print axioms Forest.derives_finiteFixed
#print axioms Prefix.derives_finiteSample
#print axioms Samples.Disintegration.derives_disintegrate
#print axioms Samples.derives_commonFamily
#print axioms Forest.derives_injectiveSampler
#print axioms Prefix.derives_laterTest
#print axioms Prefix.derives_lanes
#print axioms RandomInput.derives_localBounds
#print axioms Prefix.derives_forestDiagonal
#print axioms Samples.Pricing.derives_liftProbability
#print axioms derives_measureEndgameStep
#print axioms Compression.derives_extension
#print axioms Samples.Average.derives_integration
#print axioms Samples.Pricing.derives_quotientExtension
#print axioms RandomInput.derives_randomSquare
#print axioms Preparation.derives_cohenCut
#print axioms Preparation.derives_cohenSymmetric
#print axioms Preparation.derives_randomFast
#print axioms Preparation.derives_relativePrices
#print axioms Preparation.derives_mountedCompression
#print axioms Preparation.derives_forestFixed
#print axioms Preparation.derives_forestInstallation
#print axioms Preparation.derives_sharedForwardTruth
#print axioms Preparation.derives_sharedRandomTruth
#print axioms Preparation.derives_averageLift
#print axioms Preparation.derives_mixedLift
#print axioms Preparation.derives_doubleLift
#print axioms Preparation.derives_sampledTower
#print axioms Preparation.derives_compatiblePrices
#print axioms Preparation.derives_liftComparison
#print axioms Preparation.derives_futureSwap
#print axioms Preparation.derives_randomLift
#print axioms Preparation.derives_cellQuotients
#print axioms Preparation.derives_readingLimit
#print axioms Preparation.derives_reverseOverPrefix
#print axioms Preparation.derives_ambientSize
#print axioms Preparation.derives_smallRoom
#print axioms Preparation.derives_ambientProduct
#print axioms Preparation.derives_ambientRandom
#print axioms Preparation.derives_ambientCohen
#print axioms Preparation.derives_ambientPaths
#print axioms Preparation.derives_pathReduction
#print axioms Preparation.derives_diagramOrigin
#print axioms Preparation.derives_cohenAppend
#print axioms Preparation.derives_truncation
#print axioms Preparation.derives_pairReduction
#print axioms Preparation.derives_printExtensions
#print axioms Preparation.derives_diagramClosure
#print axioms Preparation.derives_changeUniqueness
#print axioms Preparation.derives_maskSeparation
#print axioms Preparation.derives_sectionSqueeze
#print axioms Preparation.derives_naturalIntegrals
#print axioms Preparation.derives_sectionFubini
#print axioms Preparation.derives_sectionIteration
#print axioms Preparation.derives_boundedTower
#print axioms Preparation.derives_inputPrices
#print axioms Preparation.derives_tableCoverage
#print axioms Preparation.derives_tablePositivity
#print axioms Preparation.derives_tableChange
#print axioms Preparation.derives_tableRadonNikodym
#print axioms Preparation.derives_finiteContinuity
#print axioms Preparation.derives_finiteLocal
#print axioms Preparation.derives_finitePacking
#print axioms Preparation.derives_keyProduct
#print axioms Preparation.derives_keyStep
#print axioms Preparation.derives_keyContinuity
#print axioms Preparation.derives_compressionFixed
#print axioms Preparation.derives_diagonalStage
#print axioms Preparation.derives_spatialInputs
#print axioms Preparation.derives_fibreDescent
#print axioms Preparation.derives_compressionIdle
#print axioms Preparation.derives_compressionDiagonal
#print axioms Preparation.derives_localDensity
#print axioms Preparation.derives_forestCompression
#print axioms Preparation.derives_compressionProduct
#print axioms Preparation.derives_compressionLimit
#print axioms Preparation.derives_gridAvoid
#print axioms Preparation.derives_randomFubini
#print axioms Preparation.derives_coordinateAvoid
#print axioms Preparation.derives_sharedProjection
#print axioms Preparation.derives_maskedIntegrals
#print axioms Preparation.derives_randomPersistence
#print axioms Preparation.derives_randomConditioning
#print axioms Preparation.derives_weakDisintegration
#print axioms Preparation.derives_jointDisintegration
#print axioms Preparation.derives_fixedProduct
#print axioms Preparation.derives_finiteRectangles
#print axioms Preparation.derives_tiledProduct
#print axioms Preparation.derives_orbitProduct
#print axioms Preparation.derives_weakExtension
#print axioms Preparation.derives_guidedCharge
#print axioms Preparation.derives_productCharge
#print axioms Preparation.derives_averageState
#print axioms Preparation.derives_samplerPrices
#print axioms Preparation.derives_bothCharges
#print axioms Preparation.derives_limitActions
#print axioms Preparation.derives_cardinalLimits
#print axioms Preparation.derives_booleanLimits
#print axioms Preparation.derives_directLimits
#print axioms Preparation.derives_productPaths
#print axioms Preparation.derives_inputPaths
#print axioms Preparation.derives_fixedRandomRule
#print axioms Preparation.derives_stableRandomRule
#print axioms Preparation.derives_fixedInput
#print axioms Preparation.derives_changeBase
#print axioms Preparation.derives_directedState
#print axioms Preparation.derives_limitRule
#print axioms Preparation.derives_stateContinuity
#print axioms Preparation.derives_stateSquares
#print axioms Preparation.derives_sharedRandomRule
#print axioms Preparation.derives_descentRule
#print axioms Preparation.derives_commonRandomRule
#print axioms Preparation.derives_fastPreservation
#print axioms Preparation.derives_petalDelta
#print axioms Prefix.derives_relativeDensity
#print axioms RandomInput.derives_sampleChart
#print axioms Forest.derives_sampleEvaluation
#print axioms Forest.derives_singleInput
#print axioms Samples.Disintegration.derives_stateDisintegration
#print axioms Prefix.derives_unaryRealization
#print axioms Prefix.derives_unaryDiagonal
#print axioms Prefix.derives_inputZeroOne
#print axioms Forest.derives_unaryFixed
#print axioms measure_consistency
#print axioms derives_calculation
#print axioms relative_of_witness
#print axioms Ground.relative_over_gch
#print axioms Insertion.derives_amalgam
#print axioms Insertion.insertion_generic
#print axioms Compression.derives_recurrence
#print axioms Compression.derives_density
#print axioms Transport.universal_iff_charts
#print axioms Transport.recode_sampler
#print axioms RandomExtension.extend_state
#print axioms Synchronous.simultaneous
#print axioms Synchronous.no_escape
#print axioms Compression.derives_preservation
#print axioms Compression.derives_limit
#print axioms Birth.derives_joint
#print axioms Birth.derives_reverseLaw
#print axioms Birth.derives_names
#print axioms Birth.derives_truth
#print axioms Birth.choose_and_read
#print axioms RandomInput.derives_diagonalLift
#print axioms RandomInput.derives_spatialLift
#print axioms RandomInput.derives_diagonalEvents
#print axioms RandomInput.derives_randomProbability
#print axioms RandomInput.derives_randomQuotient
#print axioms Insertion.derives_equivariantInsertion
#print axioms Samples.derives_countableBlend
#print axioms Forest.derives_forestProbability
#print axioms Forest.derives_samplingChain
#print axioms RandomInput.derives_sampling
#print axioms Prefix.derives_sampledForest
#print axioms RandomInput.derives_randomStep
#print axioms RandomInput.derives_forcedTrace
#print axioms Prefix.derives_uniformForest
#print axioms Prefix.derives_randomBoxes
#print axioms Prefix.derives_forestRuns
#print axioms Prefix.derives_stabilizer
#print axioms Prefix.derives_placement
#print axioms Prefix.derives_boxCompression
#print axioms Prefix.derives_nonsingular
#print axioms Prefix.derives_replacement
#print axioms Prefix.derives_localAction
#print axioms Prefix.derives_countablePieces
#print axioms Samples.derives_denseExtension
#print axioms Forest.derives_fibreState
#print axioms Forest.derives_quotientTransfer
#print axioms Forest.derives_panelToGrid
#print axioms Samples.derives_averaging
#print axioms Forest.derives_reverseQuotient
#print axioms Support.derives_detection
#print axioms Forest.derives_keyCount
#print axioms Samples.derives_chain
#print axioms Samples.derives_extension
#print axioms Samples.derives_tensor
#print axioms Samples.derives_mixture
#print axioms Insertion.derives_correctInsertion
#print axioms Insertion.derives_fibreCompletion
#print axioms Compression.derives_fixedList
#print axioms Compression.derives_restrictedList
#print axioms Compression.derives_projectionTest
#print axioms RandomInput.derives_compactValue
#print axioms Compression.derives_sectionApprox
#print axioms Birth.derives_evaluate
#print axioms Birth.derives_realization
#print axioms Birth.derives_productFixed
#print axioms Forest.derives_homogeneous
#print axioms Forest.derives_fronts
#print axioms Forest.derives_completion
#print axioms Forest.derives_atBirth
#print axioms Insertion.derives_cylinder
#print axioms Insertion.derives_square
#print axioms Insertion.derives_ordinaryProduct
#print axioms Insertion.derives_completedInsertion
#print axioms Compression.derives_simultaneous
#print axioms RandomInput.derives_fullRandom
#print axioms RandomInput.derives_namedPoint
#print axioms Forest.branch_generic
end InfinitaryCombinatorics.Formalizations.UniversalNull
