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

#print axioms FixedSections.reconstruct
#print axioms FixedSections.descend
#print axioms FixedSections.fixed_fibres
#print axioms FixedSections.fixed_random
#print axioms DiagonalDensity.one_cell
#print axioms DiagonalDensity.sample_below
#print axioms DiagonalDensity.fixed_iff_generated
#print axioms DiagonalDensity.single_input
#print axioms DiagonalDensity.placement_of_basis
#print axioms KeyFiltration.generates
#print axioms KeyFiltration.fixed_one
#print axioms ConcreteForest.regular_move
#print axioms ConcreteForest.transport
#print axioms ConcreteForest.pieces
#print axioms ConcreteForest.placement
#print axioms ConcreteForest.cylinder_factor
#print axioms ConcreteForest.nonsingular
#print axioms ConcreteForest.fixed_forest
#print axioms ConcreteForest.transport_many
#print axioms ConcreteForest.relocation_many
#print axioms ConcreteForest.collision_free
#print axioms ConcreteForest.cover_keys
#print axioms ConcreteForest.global_null
#print axioms ConcreteForest.hit_distinct
#print axioms ConcreteForest.reads_invariant
#print axioms ConcreteForest.measurable_reads
#print axioms ConcreteForest.prescribed_positive
#print axioms ConcreteForest.nonsingular_many
#print axioms ConcreteForest.generated_fixed
#print axioms ConcreteForest.fixed_of_local_extraction
#print axioms ConcreteForest.vacate
#print axioms ConcreteForest.erase_outside
#print axioms ConcreteForest.fixed_base
#print axioms ConcreteForest.erase_section_mass
#print axioms ConcreteForest.fixed_empty
#print axioms ConcreteForest.Basic.positive
#print axioms ConcreteForest.simultaneous_refinement
#print axioms ConcreteForest.Extract.refine
#print axioms ConcreteForest.extract_empty
#print axioms ConcreteForest.lower_on_piece
#print axioms ConcreteForest.spread_piece
#print axioms ConcreteForest.add_input
#print axioms ConcreteForest.split_ae
#print axioms ConcreteForest.extract_option
#print axioms ConcreteForest.finite_extract
#print axioms ConcreteForest.fixed_many
#print axioms SamplerState.extend
#print axioms SamplerState.extend_demands
#print axioms SamplerState.two_columns
#print axioms SamplerState.lift_square
#print axioms SamplerState.lift_limit
#print axioms SamplerState.support_projection
#print axioms SamplerState.mix_support
#print axioms SamplerState.orbit_projection
#print axioms SamplerState.reverse_positive
#print axioms SamplerState.reverse_support
#print axioms RandomState.countable_value
#print axioms RandomState.averaged_le
#print axioms RandomState.lift_integral
#print axioms RandomState.lift_congr
#print axioms RandomState.lift_union
#print axioms RandomState.lift_one
#print axioms RandomState.lift_le_one
#print axioms RandomState.lift_old
#print axioms RandomState.lift_pullback_congr
#print axioms RandomState.diagonal_read
#print axioms RandomState.forward_positive
#print axioms RandomState.lift_natural
#print axioms RandomState.lift_positive
#print axioms SamplerState.charge_limit
#print axioms SamplerState.strict_limit
#print axioms SamplerState.mix
#print axioms SamplerState.mix_positive
#print axioms SamplerState.Charge.integral
#print axioms SamplerState.Charge.extendAlong
#print axioms SamplerState.Charge.extendDense
#print axioms SamplerState.Charge.lift_sections
#print axioms ConcreteForest.pieces_outside
#print axioms ConcreteForest.rekey_null
#print axioms ConcreteForest.table_map
#print axioms ConcreteForest.install
#print axioms ConcreteForest.seen_decides
#print axioms ConcreteForest.install_positive
#print axioms ConcreteForest.forward_tests
#print axioms ConcreteForest.reverse_tests
#print axioms ConcreteForest.fine_table
#print axioms ConcreteForest.positive_table
#print axioms SamplerState.Marginal.sigma_add
#print axioms SamplerState.Marginal.read_integral
#print axioms SamplerState.Marginal.read_le_one
#print axioms SamplerState.Marginal.read_one
#print axioms SamplerState.Marginal.read_congr
#print axioms SamplerState.Marginal.read_add
#print axioms SamplerState.Marginal.read_old
#print axioms SamplerState.Charge.independent
#print axioms SamplerState.Marginal.independent_extension
#print axioms ConcreteForest.open_join
#print axioms ConcreteForest.joint_generates
#print axioms ConcreteForest.decode_exact
#print axioms ConcreteForest.section_sup
#print axioms ConcreteForest.event_rep
#print axioms ConcreteForest.event_le
#print axioms ConcreteForest.section_lub
#print axioms ConcreteForest.sectionBA
#print axioms ConcreteForest.diag_ns
#print axioms ConcreteForest.diagonalIso
#print axioms ConcreteForest.sample_fixed
#print axioms ConcreteForest.fixed_lub
#print axioms ConcreteForest.sample_compatible
#print axioms ConcreteForest.fixed_compare
#print axioms ConcreteForest.sample_completion
#print axioms ConcreteForest.row_compat
#print axioms ConcreteForest.product_fixed
#print axioms ConcreteForest.open_name
#print axioms ConcreteForest.step_below
#print axioms ConcreteForest.step_compat
#print axioms ConcreteForest.step_completion
#print axioms ConcreteForest.forcing_fixed
#print axioms SamplerState.Charge.integralAlong
#print axioms SamplerState.Charge.descend
#print axioms SamplerState.class_cone
#print axioms SamplerState.strict_quotient
#print axioms SamplerState.countable_weights
#print axioms SamplerState.strict_mix
#print axioms SamplerState.local_join
#print axioms SamplerState.bit_charge
#print axioms SamplerState.mixed_truth
#print axioms SamplerState.double_mix
#print axioms ConcreteForest.approximate_cap
#print axioms ConcreteForest.exact_cap
#print axioms ConcreteForest.directed_cap
#print axioms ConcreteForest.squeeze_lower
#print axioms ConcreteForest.squeeze_joint
#print axioms ConcreteForest.joint_path
#print axioms ConcreteForest.lift_cones
#print axioms ConcreteForest.Relative.right_disjoint
#print axioms ConcreteForest.Relative.orbit_tile
#print axioms ConcreteForest.Relative.right_range
#print axioms ConcreteForest.Relative.relative_fixed
#print axioms ConcreteForest.trace_le
#print axioms ConcreteForest.label_onto
#print axioms ConcreteForest.stoneIso
#print axioms ConcreteForest.condition_rows_dense
#print axioms ConcreteForest.condition_rows_compat
#print axioms ConcreteForest.product_rows
#print axioms ConcreteForest.forcing_fixed_preorder
#print axioms ConcreteForest.fixed_column
#print axioms ConcreteForest.forest_column
#print axioms ConcreteForest.Birth.projection_le
#print axioms ConcreteForest.Birth.reverse_state
#print axioms ConcreteForest.Birth.orbit_base
#print axioms ConcreteForest.Birth.birth_support
#print axioms ConcreteForest.Birth.reverse_forest
#print axioms ConcreteForest.Birth.install_state
#print axioms ConcreteForest.Birth.installed
#print axioms ConcreteForest.Birth.forward_hit
#print axioms ConcreteForest.Birth.local_decisions
#print axioms ConcreteForest.Birth.Installed.pull_open
#print axioms ConcreteForest.Birth.Installed.decide
#print axioms ConcreteForest.Birth.Installed.test_value
#print axioms ConcreteForest.Birth.Installed.forward_mass
#print axioms SamplerState.Charge.full_cut
#print axioms SamplerState.Charge.over_one
#print axioms SamplerState.Charge.over_filter
#print axioms SamplerState.Charge.common_product
#print axioms SamplerState.Charge.valuation
#print axioms ConcreteForest.fibre_equal
#print axioms ConcreteForest.squeeze_rectangles
#print axioms ConcreteForest.residual_lub
#print axioms ConcreteForest.lift_borel
#print axioms ConcreteForest.neighbourhood_point
#print axioms ConcreteForest.regularizing_filters
#print axioms ConcreteForest.smooth_tendsto
#print axioms ConcreteForest.smooth_readable
#print axioms ConcreteForest.smooth_eq
#print axioms ConcreteForest.regularize_charge
#print axioms ConcreteForest.readable_product
#print axioms ConcreteForest.fine_filters
#print axioms ConcreteForest.charge_path
#print axioms ConcreteForest.smooth_additive
#print axioms ConcreteForest.aligned_product
#print axioms ConcreteForest.Readable.positive
#print axioms ConcreteForest.PosRead.mono
#print axioms ConcreteForest.dense_below
#print axioms ConcreteForest.projected_support
#print axioms ConcreteForest.projected_strict
#print axioms ConcreteForest.trace_residual_le
#print axioms ConcreteForest.trace_rep
#print axioms ConcreteForest.pos_stone
#print axioms ConcreteForest.continuous_pull
#print axioms ConcreteForest.trace_image
#print axioms ConcreteForest.open_pull
#print axioms ConcreteForest.residual_pull
#print axioms ConcreteForest.readable_pull
#print axioms ConcreteForest.StrictName.completion
#print axioms ConcreteForest.StrictName.truth
#print axioms ConcreteForest.strict_of_dense
#print axioms ConcreteForest.proj_zero
#print axioms ConcreteForest.proj_cut
#print axioms ConcreteForest.strict_push
#print axioms ConcreteForest.strict_square
#print axioms ConcreteForest.Relative.positive_presentation
#print axioms ConcreteForest.Relative.embed_positive
#print axioms ConcreteForest.Relative.proj_gc
#print axioms ConcreteForest.Relative.foot_zero
#print axioms ConcreteForest.Relative.footprint
#print axioms ConcreteForest.Relative.right_projection
#print axioms ConcreteForest.Relative.foot_ne
#print axioms ConcreteForest.Relative.left_projection
#print axioms ConcreteForest.Relative.foot_left
#print axioms ConcreteForest.Relative.tile_rectangle
#print axioms ConcreteForest.Relative.left_correct
#print axioms ConcreteForest.Relative.commutes
#print axioms ConcreteForest.Relative.right_correct
#print axioms ConcreteForest.Relative.dense_tiles
#print axioms ConcreteForest.Relative.realizes_right
#print axioms ConcreteForest.Relative.columns
#print axioms ConcreteForest.Relative.Columns.right_eq
#print axioms ConcreteForest.Relative.Columns.comm
#print axioms ConcreteForest.Relative.Columns.dense
#print axioms ConcreteForest.Relative.Columns.toRight
#print axioms ConcreteForest.Relative.Columns.toLeft
#print axioms ConcreteForest.Relative.Columns.pushRight
#print axioms ConcreteForest.Relative.Columns.pushLeft
#print axioms ConcreteForest.local_residual
#print axioms ConcreteForest.strict_bit
#print axioms ConcreteForest.strict_mixture
#print axioms ConcreteForest.strict_family
#print axioms ConcreteForest.Birth.pair_projection
#print axioms ConcreteForest.Birth.pair_column
#print axioms ConcreteForest.Birth.reverse_quotient
#print axioms ConcreteForest.average_constant
#print axioms ConcreteForest.average_charge
#print axioms ConcreteForest.label_average
#print axioms ConcreteForest.Birth.label_read
#print axioms ConcreteForest.Birth.label_ne
#print axioms ConcreteForest.Birth.pairMeet
#print axioms ConcreteForest.Birth.resolve
#print axioms ConcreteForest.Birth.down_column
#print axioms ConcreteForest.section_at
#print axioms ConcreteForest.state_filters
#print axioms ConcreteForest.ultra_cv
#print axioms ConcreteForest.slot_charge
#print axioms ConcreteForest.Birth.single_meas
#print axioms ConcreteForest.Birth.single_iff
#print axioms ConcreteForest.Birth.slice_positive
#print axioms ConcreteForest.Birth.slot_state
#print axioms ConcreteForest.Birth.slots_hit
#print axioms ConcreteForest.StrictName.mono
#print axioms ConcreteForest.regular_support
#print axioms ConcreteForest.regular_upper
#print axioms ConcreteForest.strict_possible
#print axioms ConcreteForest.StrictName.translate
#print axioms ConcreteForest.StrictName.orbit
#print axioms ConcreteForest.Birth.pair_below
#print axioms ConcreteForest.Birth.column_bound
#print axioms ConcreteForest.Birth.orbit_open
#print axioms ConcreteForest.Birth.pair_orbit
#print axioms ConcreteForest.Birth.one_pin
#print axioms ConcreteForest.Birth.integrate_slot
#print axioms ConcreteForest.Birth.forward_columns
#print axioms ConcreteForest.Birth.singleton_product
#print axioms ConcreteForest.Birth.forward_name
#print axioms ConcreteForest.Birth.both_quotients
#print axioms ConcreteForest.readable_limit
#print axioms ConcreteForest.support_name
#print axioms ConcreteForest.support_dense
#print axioms ConcreteForest.strict_name_limit
#print axioms ConcreteForest.scaled_charge_path
#print axioms ConcreteForest.limit_path_of_name
#print axioms ConcreteForest.limit_path
#print axioms ConcreteForest.Relative.rect_bottom
#print axioms ConcreteForest.Relative.rect_top
#print axioms ConcreteForest.Relative.rect_inter
#print axioms ConcreteForest.Relative.rect_dense
#print axioms ConcreteForest.Relative.common_path
#print axioms ConcreteForest.Relative.extend_common_path
#print axioms ConcreteForest.event_extension
#print axioms ConcreteForest.reading_exists
#print axioms ConcreteForest.Reading.cv
#print axioms ConcreteForest.Reading.continuous
#print axioms ConcreteForest.Reading.mono
#print axioms ConcreteForest.Reading.charge
#print axioms ConcreteForest.inv_trace
#print axioms ConcreteForest.Reading.trace_mem
#print axioms ConcreteForest.Reading.fix
#print axioms ConcreteForest.Reading.realize
#print axioms ConcreteForest.Reading.hom
#print axioms ConcreteForest.Reading.cont_charge
#print axioms ConcreteForest.StrictName.realize
#print axioms ConcreteForest.clopen_eq
#print axioms ConcreteForest.StrictName.off
#print axioms ConcreteForest.StrictName.pin
#print axioms ConcreteForest.Reading.closed
#print axioms ConcreteForest.Reading.positive
#print axioms ConcreteForest.StrictName.integral
#print axioms ConcreteForest.positive_piece
#print axioms ConcreteForest.NameIntegral.lower
#print axioms ConcreteForest.NameIntegral.support
#print axioms ConcreteForest.StrictName.compose
#print axioms ConcreteForest.StrictName.restrict
#print axioms SamplerState.simultaneous_measures
#print axioms SamplerState.JointMarginal.measurable
#print axioms SamplerState.JointMarginal.density_eq
#print axioms SamplerState.JointMarginal.integral
#print axioms SamplerState.JointMarginal.normalized
#print axioms SamplerState.JointMarginal.add
#print axioms SamplerState.JointMarginal.zero
#print axioms SamplerState.Charge.cut_le
#print axioms SamplerState.JointMarginal.moving
#print axioms SamplerState.JointMarginal.constant
#print axioms ConcreteForest.NameIntegral.full
#print axioms ConcreteForest.NameIntegral.empty
#print axioms ConcreteForest.NameIntegral.eval
#print axioms ConcreteForest.equal_continuous
#print axioms ConcreteForest.RandomColumn.base_eq
#print axioms ConcreteForest.RandomColumn.test_eq
#print axioms ConcreteForest.RandomColumn.change_meas
#print axioms ConcreteForest.RandomColumn.change_tendsto
#print axioms ConcreteForest.RandomColumn.lift_eq
#print axioms ConcreteForest.RandomColumn.lift_base
#print axioms ConcreteForest.RandomColumn.lift_test
#print axioms ConcreteForest.RandomColumn.law_exists
#print axioms ConcreteForest.RandomColumn.Law.adj
#print axioms ConcreteForest.RandomColumn.Law.test_mass
#print axioms ConcreteForest.RandomColumn.Law.old
#print axioms ConcreteForest.RandomColumn.Law.natural
#print axioms ConcreteForest.RandomColumn.mix_charge
#print axioms ConcreteForest.RandomColumn.mix_strict
#print axioms ConcreteForest.RandomColumn.mix_marginal
#print axioms ConcreteForest.RandomColumn.mix_pull
#print axioms ConcreteForest.RandomColumn.mix_old
#print axioms ConcreteForest.RandomColumn.mix_test
#print axioms ConcreteForest.RandomColumn.mix_moving
#print axioms ConcreteForest.RandomColumn.mix_constant
#print axioms ConcreteForest.RandomColumn.zero_iff
#print axioms ConcreteForest.RandomColumn.positive_inter
#print axioms ConcreteForest.RandomColumn.projection_zero
#print axioms ConcreteForest.RandomColumn.projection_adj
#print axioms ConcreteForest.RandomColumn.projection_base
#print axioms ConcreteForest.RandomColumn.prefix_adj
#print axioms ConcreteForest.RandomColumn.prefix_cv
#print axioms ConcreteForest.RandomColumn.strict_density
#print axioms ConcreteForest.RandomColumn.square_state
#print axioms ConcreteForest.RandomColumn.column_proj
#print axioms ConcreteForest.RandomColumn.reflects_bot
#print axioms ConcreteForest.RandomColumn.base_injective
#print axioms ConcreteForest.RandomColumn.lift_injective
#print axioms ConcreteForest.RandomColumn.prefix_injective
#print axioms ConcreteForest.RandomColumn.prefix_project
#print axioms ConcreteForest.RandomColumn.preserve
#print axioms ConcreteForest.RandomColumn.input_lub
#print axioms ConcreteForest.RandomColumn.input_embedding
#print axioms ConcreteForest.RandomColumn.input_state
#print axioms ConcreteForest.RandomColumn.random_square
#print axioms ConcreteForest.RandomColumn.named_density
#print axioms ConcreteForest.RandomColumn.rekey_eq
#print axioms ConcreteForest.RandomColumn.rekey_base
#print axioms ConcreteForest.RandomColumn.uniform_bound
#print axioms ConcreteForest.RandomColumn.transport_lower
#print axioms ConcreteForest.RandomColumn.derivative_meas
#print axioms ConcreteForest.RandomColumn.rekey_state
#print axioms ConcreteForest.RandomColumn.rn_identity
#print axioms ConcreteForest.RandomColumn.rn_section
#print axioms ConcreteForest.RandomColumn.support_zero
#print axioms ConcreteForest.RandomColumn.positive_name
#print axioms ConcreteForest.RandomColumn.rekey_positive
#print axioms ConcreteForest.RandomColumn.region_of_support
#print axioms ConcreteForest.RandomColumn.Region.meas
#print axioms ConcreteForest.RandomColumn.Region.remove
#print axioms ConcreteForest.RandomColumn.reserve
#print axioms ConcreteForest.RandomColumn.event_piece
#print axioms ConcreteForest.RandomColumn.thin_region
#print axioms ConcreteForest.RandomColumn.birth_possible
#print axioms ConcreteForest.RandomColumn.fits_trans
#print axioms ConcreteForest.RandomColumn.forward_step
#print axioms ConcreteForest.RandomColumn.retained_ac
#print axioms ConcreteForest.RandomColumn.rekey_family
#print axioms ConcreteForest.RandomColumn.nonsingular_of_ae
#print axioms ConcreteForest.RandomColumn.Motion.ns
#print axioms ConcreteForest.RandomColumn.Motion.inverse_ac
#print axioms ConcreteForest.RandomColumn.Motion.action_base
#print axioms ConcreteForest.RandomColumn.Motion.action_meas
#print axioms ConcreteForest.RandomColumn.Motion.action_eq
#print axioms ConcreteForest.RandomColumn.Motion.action_one
#print axioms ConcreteForest.RandomColumn.Motion.action_mul
#print axioms ConcreteForest.RandomColumn.reverse_step
#print axioms ConcreteForest.RandomColumn.Motion.natural
#print axioms ConcreteForest.RandomColumn.installed_ns
#print axioms ConcreteForest.RandomColumn.installed_step
#print axioms ConcreteForest.RandomColumn.block_atom
#print axioms ConcreteForest.RandomColumn.decode_meas
#print axioms ConcreteForest.RandomColumn.block_pos
#print axioms ConcreteForest.RandomColumn.recover
#print axioms ConcreteForest.RandomColumn.high_meas
#print axioms ConcreteForest.RandomColumn.cut_spec
#print axioms ConcreteForest.RandomColumn.decoded_mono
#print axioms ConcreteForest.RandomColumn.decoded_cut
#print axioms ConcreteForest.RandomColumn.cut_mono
#print axioms ConcreteForest.RandomColumn.cuts_event
#print axioms ConcreteForest.RandomColumn.cuts_mono
#print axioms ConcreteForest.RandomColumn.decode_cuts
#print axioms ConcreteForest.RandomColumn.lub
#print axioms ConcreteForest.RandomColumn.lift_decode
#print axioms ConcreteForest.RandomColumn.lift_cut
#print axioms ConcreteForest.RandomColumn.lift_cuts
#print axioms ConcreteForest.RandomColumn.lift_profile
#print axioms ConcreteForest.RandomColumn.lift_lub
#print axioms ConcreteForest.RandomColumn.cuts_injective
#print axioms ConcreteForest.RandomColumn.extend_inj
#print axioms ConcreteForest.RandomColumn.complete_of_join
#print axioms ConcreteForest.RandomColumn.rebase_inj
#print axioms ConcreteForest.RandomColumn.rebase_eq
#print axioms ConcreteForest.RandomColumn.rebase_comm
#print axioms ConcreteForest.RandomColumn.law_project
#print axioms ConcreteForest.RandomColumn.project_rebase
#print axioms ConcreteForest.RandomColumn.rebase_project
#print axioms ConcreteForest.RandomColumn.rebase_state
#print axioms ConcreteForest.RandomColumn.lift_fixed
#print axioms ConcreteForest.RandomColumn.rebase_fixed
#print axioms ConcreteForest.RandomColumn.rebase_id
#print axioms ConcreteForest.RandomColumn.rebase_comp
#print axioms ConcreteForest.RandomColumn.finite_rectangles
#print axioms ConcreteForest.RandomColumn.assoc_tendsto
#print axioms ConcreteForest.RandomColumn.assoc_le
#print axioms ConcreteForest.RandomColumn.assoc_onto
#print axioms ConcreteForest.RandomColumn.associate_event
#print axioms ConcreteForest.RandomColumn.flatten_eq
#print axioms ConcreteForest.RandomColumn.first_matches
#print axioms ConcreteForest.RandomColumn.flatten_first
#print axioms ConcreteForest.RandomColumn.flatten_base
#print axioms ConcreteForest.RandomColumn.flatten_second
#print axioms ConcreteForest.RandomColumn.flatten_pair
#print axioms ConcreteForest.RandomColumn.pull_trace
#print axioms ConcreteForest.RandomColumn.pull_matches
#print axioms ConcreteForest.RandomColumn.pair_change
#print axioms ConcreteForest.RandomColumn.assoc_natural
#print axioms ConcreteForest.RandomColumn.flatten_natural
#print axioms ConcreteForest.union_le
#print axioms ConcreteForest.Matches.symm
#print axioms ConcreteForest.Matches.unions
#print axioms ConcreteForest.Coupled.left_meas
#print axioms ConcreteForest.Coupled.right_meas
#print axioms ConcreteForest.Coupled.left_induces
#print axioms ConcreteForest.Coupled.right_induces
#print axioms ConcreteForest.Coupled.ml
#print axioms ConcreteForest.Coupled.mr
#print axioms ConcreteForest.Coupled.left_lift
#print axioms ConcreteForest.Coupled.right_lift
#print axioms ConcreteForest.Coupled.event_full
#print axioms ConcreteForest.Coupled.same
#print axioms ConcreteForest.Coupled.compare
#print axioms ConcreteForest.Coupled.step_exists
#print axioms ConcreteForest.Coupled.step_read
#print axioms ConcreteForest.Coupled.step_rect
#print axioms ConcreteForest.Coupled.step_base
#print axioms ConcreteForest.Coupled.step_test
#print axioms ConcreteForest.Coupled.paired
#print axioms ConcreteForest.Coupled.mass
#print axioms ConcreteForest.Coupled.integral
#print axioms ConcreteForest.Coupled.pair_meas
#print axioms ConcreteForest.Coupled.step_natural
#print axioms ConcreteForest.orbit_projection
#print axioms ConcreteForest.StrictName.upper
#print axioms ConcreteForest.StrictName.average
#print axioms ConcreteForest.family_orbit
#print axioms ConcreteForest.reverse_orbit
#print axioms ConcreteForest.Reading.congr
#print axioms ConcreteForest.Reading.const
#print axioms ConcreteForest.Reading.scale
#print axioms ConcreteForest.Reading.represent
#print axioms ConcreteForest.Reading.indicator
#print axioms ConcreteForest.RandomColumn.Law.slot_charge
#print axioms ConcreteForest.RandomColumn.Law.slot_rep
#print axioms ConcreteForest.RandomColumn.slot_strict
#print axioms ConcreteForest.RandomColumn.hit_slot
#print axioms ConcreteForest.RandomColumn.region_hit
#print axioms ConcreteForest.RandomColumn.hit_table
#print axioms ConcreteForest.RandomColumn.forward_orbit
#print axioms ConcreteForest.RandomColumn.both_directions
#print axioms ConcreteForest.MassOp.bit_meas
#print axioms ConcreteForest.MassOp.bounded_le
#print axioms ConcreteForest.MassOp.bounded
#print axioms ConcreteForest.MassOp.stone
#print axioms ConcreteForest.MassOp.masked_bit
#print axioms ConcreteForest.MassOp.section_bit
#print axioms ConcreteForest.MassOp.along_bit
#print axioms ConcreteForest.Reading.transport
#print axioms ConcreteForest.Reading.lift_cont
#print axioms ConcreteForest.Reading.reflect
#print axioms ConcreteForest.RandomColumn.Law.on_presentation
#print axioms ConcreteForest.RandomColumn.restrict_cont
#print axioms ConcreteForest.RandomColumn.restrict_trace
#print axioms ConcreteForest.RandomColumn.restrict_reading
#print axioms ConcreteForest.RandomColumn.derivative_le
#print axioms ConcreteForest.RandomColumn.restrict_next
#print axioms ConcreteForest.RandomColumn.rn_bounded
#print axioms ConcreteForest.RandomColumn.section_unique
#print axioms ConcreteForest.RandomColumn.restrict_unique
#print axioms ConcreteForest.RandomColumn.product_fibre
#print axioms ConcreteForest.RandomColumn.associate_inv
#print axioms ConcreteForest.RandomColumn.integrate_trace
#print axioms ConcreteForest.RandomColumn.integrate_cont
#print axioms ConcreteForest.RandomColumn.flatten_trace
#print axioms ConcreteForest.RandomColumn.flatten_integral
#print axioms ConcreteForest.RandomColumn.push_le
#print axioms ConcreteForest.RandomColumn.rekey_adjoint
#print axioms ConcreteForest.RandomColumn.changeInput_eq
#print axioms ConcreteForest.RandomColumn.changeInput_base
#print axioms ConcreteForest.RandomColumn.changeInput_rebase
#print axioms ConcreteForest.RandomColumn.swap_ns
#print axioms ConcreteForest.RandomColumn.transpose_twice
#print axioms ConcreteForest.RandomColumn.transpose_trace
#print axioms ConcreteForest.RandomColumn.exchange_trace
#print axioms ConcreteForest.RandomColumn.exchange_natural
#print axioms ConcreteForest.RandomColumn.integrate_rebase
#print axioms ConcreteForest.RandomColumn.ns_pair
#print axioms ConcreteForest.RandomColumn.change_pair_tendsto
#print axioms ConcreteForest.RandomColumn.input_matches
#print axioms ConcreteForest.RandomColumn.flatten_inputs
#print axioms ConcreteForest.RandomColumn.exchange_inputs
#print axioms ConcreteForest.RandomColumn.change_id
#print axioms ConcreteForest.RandomColumn.mass_bound
#print axioms ConcreteForest.RandomColumn.lift_law
#print axioms ConcreteForest.RandomColumn.tests_bounded
#print axioms ConcreteForest.RandomColumn.LiftLaw.transfer
#print axioms ConcreteForest.RandomColumn.change_id_hom
#print axioms ConcreteForest.RandomColumn.new_fixed
#print axioms ConcreteForest.RandomColumn.new_diagonal
#print axioms ConcreteForest.RandomColumn.common_rekey
#print axioms ConcreteForest.RandomColumn.mass_rep
#print axioms ConcreteForest.RandomColumn.mass_top
#print axioms ConcreteForest.RandomColumn.present_lub
#print axioms ConcreteForest.RandomColumn.dense_identity
#print axioms ConcreteForest.RandomColumn.Coherent.support
#print axioms ConcreteForest.RandomColumn.Coherent.integral
#print axioms ConcreteForest.RandomColumn.cut_cont
#print axioms ConcreteForest.RandomColumn.cut_integral
#print axioms ConcreteForest.RandomColumn.mass_cut
#print axioms ConcreteForest.RandomColumn.compatible_rectangle
#print axioms ConcreteForest.RandomColumn.product_state
#print axioms ConcreteForest.RandomColumn.product_support
#print axioms ConcreteForest.RandomColumn.narrow_rectangle
#print axioms ConcreteForest.RandomColumn.product_positive
#print axioms ConcreteForest.RandomColumn.mass_rectangle
#print axioms ConcreteForest.RandomColumn.new_product
#print axioms ConcreteForest.RandomColumn.input_rectangles
#print axioms ConcreteForest.RandomColumn.limit_state
#print axioms ConcreteForest.RandomColumn.limit_active
#print axioms ConcreteForest.RandomColumn.new_limit
#print axioms ConcreteForest.RandomColumn.approximate_inter
#print axioms ConcreteForest.RandomColumn.block_avoid
#print axioms ConcreteForest.RandomColumn.assemble_meas
#print axioms ConcreteForest.RandomColumn.split_null
#print axioms ConcreteForest.RandomColumn.testSlot_meas
#print axioms ConcreteForest.RandomColumn.allIn_meas
#print axioms ConcreteForest.RandomColumn.copies_avoid
#print axioms ConcreteForest.RandomColumn.regional_bound
#print axioms ConcreteForest.RandomColumn.regional_escape
#print axioms ConcreteForest.RandomColumn.no_compression
#print axioms ConcreteForest.RandomColumn.Inside.inv
#print axioms ConcreteForest.RandomColumn.Inside.mono
#print axioms ConcreteForest.RandomColumn.Inside.mem
#print axioms ConcreteForest.RandomColumn.sends_meas
#print axioms ConcreteForest.RandomColumn.returns_meas
#print axioms ConcreteForest.RandomColumn.returns_mono
#print axioms ConcreteForest.RandomColumn.return_mono
#print axioms ConcreteForest.RandomColumn.return_lift
#print axioms ConcreteForest.RandomColumn.trim_point
#print axioms ConcreteForest.RandomColumn.trim_finite
#print axioms ConcreteForest.RandomColumn.reserved_cells
#print axioms ConcreteForest.RandomColumn.across_inside
#print axioms ConcreteForest.RandomColumn.sends_preserving
#print axioms ConcreteForest.RandomColumn.compresses_of_boxes
#print axioms ConcreteForest.RandomColumn.agrees_on_cones
#print axioms ConcreteForest.RandomColumn.cone_dynamics
#print axioms ConcreteForest.RandomColumn.preserves_box
#print axioms ConcreteForest.RandomColumn.open_compression
#print axioms ConcreteForest.RandomColumn.pair_compression
#print axioms ConcreteForest.RandomColumn.return_mask
#print axioms ConcreteForest.RandomColumn.return_below
#print axioms ConcreteForest.RandomColumn.compression_product
#print axioms ConcreteForest.RandomColumn.compression_limit
#print axioms ConcreteForest.RandomColumn.positive_recurrence
#print axioms ConcreteForest.RandomColumn.recurrence_null
#print axioms ConcreteForest.RandomColumn.Dynamics.append_read
#print axioms ConcreteForest.RandomColumn.compression_step
#print axioms ConcreteForest.RandomColumn.compression_fixed
#print axioms ConcreteForest.RandomColumn.compression_diagonal
#print axioms ConcreteForest.RandomColumn.Inside.commute
#print axioms ConcreteForest.RandomColumn.Stages.Old.inf
#print axioms ConcreteForest.RandomColumn.Stages.Old.move
#print axioms ConcreteForest.RandomColumn.Stages.DenseAt.fixed
#print axioms ConcreteForest.RandomColumn.Stages.Old.append
#print axioms ConcreteForest.RandomColumn.moved_residual
#print axioms ConcreteForest.RandomColumn.Away.commute
#print axioms ConcreteForest.RandomColumn.returns_invariant
#print axioms ConcreteForest.RandomColumn.Stages.return_fibre
#print axioms ConcreteForest.RandomColumn.Stages.Old.slot
#print axioms ConcreteForest.RandomColumn.fixed_cut
#print axioms ConcreteForest.RandomColumn.fibre_zero
#print axioms ConcreteForest.RandomColumn.mass_piece
#print axioms ConcreteForest.RandomColumn.hits_of_no_old
#print axioms ConcreteForest.RandomColumn.moved_fibre
#print axioms ConcreteForest.RandomColumn.fixed_away
#print axioms ConcreteForest.RandomColumn.local_refine
#print axioms ConcreteForest.RandomColumn.inputEvent_univ
#print axioms ConcreteForest.RandomColumn.cut_rep
#print axioms ConcreteForest.RandomColumn.Stages.DenseAt.step
#print axioms ConcreteForest.RandomColumn.Stages.DenseAt.shrink
#print axioms ConcreteForest.RandomColumn.Stages.dense_empty
#print axioms ConcreteForest.RandomColumn.away_sup
#print axioms ConcreteForest.RandomColumn.append_formula
#print axioms ConcreteForest.RandomColumn.flatten_action
#print axioms ConcreteForest.RandomColumn.flatten_box
#print axioms ConcreteForest.RandomColumn.return_inputs
#print axioms ConcreteForest.RandomColumn.rename_natural
#print axioms ConcreteForest.RandomColumn.rename_base
#print axioms ConcreteForest.RandomColumn.rename_test
#print axioms ConcreteForest.RandomColumn.rename_action
#print axioms ConcreteForest.RandomColumn.Stages.DenseAt.transfer
#print axioms ConcreteForest.RandomColumn.Compresses.transfer
#print axioms ConcreteForest.RandomColumn.flatten_old
#print axioms ConcreteForest.RandomColumn.rename_old
#print axioms ConcreteForest.RandomColumn.unique_extend
#print axioms ConcreteForest.RandomColumn.rectangle_meas
#print axioms ConcreteForest.RandomColumn.region_cell
#print axioms ConcreteForest.RandomColumn.local_empty
#print axioms ConcreteForest.RandomColumn.local_reindex
#print axioms ConcreteForest.RandomColumn.local_option
#print axioms ConcreteForest.RandomColumn.finite_local
#print axioms ConcreteForest.RandomColumn.rectangle_inside
#print axioms ConcreteForest.RandomColumn.rectangle_stable
#print axioms ConcreteForest.RandomColumn.choose_rectangle
#print axioms ConcreteForest.RandomColumn.global_dense
#print axioms ConcreteForest.RandomColumn.finite_fixed_rectangles
#print axioms ConcreteForest.RandomColumn.fixed_project
#print axioms ConcreteForest.RandomColumn.product_dynamics
#print axioms ConcreteForest.RandomColumn.finite_product_density
#print axioms ConcreteForest.RandomColumn.finite_limit_density
#print axioms ConcreteForest.RandomColumn.fixed_limit_dense
#print axioms ConcreteForest.RandomColumn.invariant_span
#print axioms ConcreteForest.RandomColumn.fixed_rectangle_column
#print axioms ConcreteForest.RandomColumn.append_natural
#print axioms ConcreteForest.RandomColumn.fixed_product_inputs
#print axioms ConcreteForest.RandomColumn.fixed_presentation
#print axioms ConcreteForest.RandomColumn.fixedIn_inj
#print axioms ConcreteForest.RandomColumn.fixedIn_cone
#print axioms ConcreteForest.RandomColumn.fixedIn_range
#print axioms ConcreteForest.RandomColumn.fixedIn_fixed
#print axioms ConcreteForest.RandomColumn.fixedIn_orbit
#print axioms ConcreteForest.RandomColumn.factor_eq
#print axioms ConcreteForest.RandomColumn.factor_comm
#print axioms ConcreteForest.RandomColumn.factor_inj
#print axioms ConcreteForest.RandomColumn.maps_fixed
#print axioms ConcreteForest.RandomColumn.fixedMap_eq
#print axioms ConcreteForest.RandomColumn.fixedMap_inj
#print axioms ConcreteForest.RandomColumn.fixedMap_unique
#print axioms ConcreteForest.RandomColumn.fixedMap_comp
#print axioms ConcreteForest.RandomColumn.fixedRebase_eq
#print axioms ConcreteForest.RandomColumn.fixedRebase_inj
#print axioms ConcreteForest.RandomColumn.fixedBase_eq
#print axioms ConcreteForest.RandomColumn.fixedBase_inj
#print axioms ConcreteForest.RandomColumn.DenseUnion.input_eq
#print axioms ConcreteForest.RandomColumn.DenseUnion.input_inj
#print axioms ConcreteForest.RandomColumn.DenseUnion.input_nested
#print axioms ConcreteForest.RandomColumn.DenseUnion.input_dense
#print axioms ConcreteForest.RandomColumn.same_image
#print axioms ConcreteForest.RandomColumn.image_fixed
#print axioms ConcreteForest.RandomColumn.complete_ext
#print axioms ConcreteForest.RandomColumn.rectangle_ext
#print axioms ConcreteForest.RandomColumn.product_reading
#print axioms ConcreteForest.RandomColumn.nested_comparison
#print axioms ConcreteForest.RandomColumn.union_iso
#print axioms ConcreteForest.RandomColumn.union_ext
#print axioms ConcreteForest.RandomColumn.union_reading
#print axioms ConcreteForest.RandomColumn.directed_reading
#print axioms ConcreteForest.RandomColumn.directed_path
#print axioms ConcreteForest.RandomColumn.directed_identity
#print axioms ConcreteForest.Birth.seen_meas
#print axioms ConcreteForest.Birth.pattern_meas
#print axioms ConcreteForest.Birth.table_test
#print axioms ConcreteForest.Birth.pinMass_meas
#print axioms ConcreteForest.RandomColumn.fixed_from_basis
#print axioms ConcreteForest.RandomColumn.value_of_mem
#print axioms ConcreteForest.RandomColumn.matches_trace
#print axioms ConcreteForest.RandomColumn.onSpace_base
#print axioms ConcreteForest.RandomColumn.onSpace_test
#print axioms ConcreteForest.RandomColumn.onSpace_mass
#print axioms ConcreteForest.RandomColumn.map_matches
#print axioms ConcreteForest.RandomColumn.joint_tendsto
#print axioms ConcreteForest.RandomColumn.onSpace_change
#print axioms ConcreteForest.RandomColumn.onSpace_input
#print axioms ConcreteForest.RandomColumn.boolean_state_strict
#print axioms ConcreteForest.RandomColumn.boolean_state_eval
#print axioms ConcreteForest.RandomColumn.open_onto
#print axioms ConcreteForest.RandomColumn.opens_nonzero
#print axioms ConcreteForest.RandomColumn.open_compat
#print axioms ConcreteForest.RandomColumn.forest_presentation
#print axioms ConcreteForest.RandomColumn.forest_action
#print axioms ConcreteForest.RandomColumn.sample_action
#print axioms ConcreteForest.RandomColumn.initial_sampling
#print axioms ConcreteForest.RandomColumn.product_free
#print axioms ConcreteForest.RandomColumn.FreeColumns.zero
#print axioms ConcreteForest.RandomColumn.FreeColumns.ext
#print axioms ConcreteForest.RandomColumn.dominate_eq
#print axioms ConcreteForest.RandomColumn.FreeColumns.sampler
#print axioms ConcreteForest.RandomColumn.FreeColumns.independent_input
#print axioms ConcreteForest.RandomColumn.FreeColumns.compression
#print axioms ConcreteForest.RandomColumn.FreeColumns.fixed_inputs
#print axioms ConcreteForest.RandomColumn.FreeColumns.identify
#print axioms ConcreteForest.RandomColumn.FreeColumns.moveLeft
#print axioms ConcreteForest.RandomColumn.FreeColumns.action
#print axioms ConcreteForest.RandomColumn.FreeColumns.fixed_right
#print axioms ConcreteForest.RandomColumn.open_saturation
#print axioms ConcreteForest.RandomColumn.replaced
#print axioms ConcreteForest.RandomColumn.retained
#print axioms ConcreteForest.RandomColumn.restrict_replace
#print axioms ConcreteForest.RandomColumn.fill_le
#print axioms ConcreteForest.RandomColumn.row_projection
#print axioms ConcreteForest.RandomColumn.rows_inj
#print axioms ConcreteForest.RandomColumn.rows_id
#print axioms ConcreteForest.RandomColumn.rows_comp
#print axioms ConcreteForest.RandomColumn.rows_cone
#print axioms ConcreteForest.RandomColumn.sum_cone
#print axioms ConcreteForest.RandomColumn.sum_free
#print axioms ConcreteForest.RandomColumn.mounted_free
#print axioms ConcreteForest.RandomColumn.mount_cone
#print axioms ConcreteForest.RandomColumn.mount_projection
#print axioms ConcreteForest.RandomColumn.mount_inj
#print axioms ConcreteForest.RandomColumn.mount_id
#print axioms ConcreteForest.RandomColumn.mount_comp
#print axioms ConcreteForest.RandomColumn.mount_ground
#print axioms ConcreteForest.RandomColumn.mount_label
#print axioms ConcreteForest.RandomColumn.mount_ground_eq
#print axioms ConcreteForest.RandomColumn.mount_label_eq
#print axioms ConcreteForest.RandomColumn.mount_equivariant
#print axioms ConcreteForest.RandomColumn.mount_compress
#print axioms ConcreteForest.RandomColumn.mount_fixed
#print axioms ConcreteForest.RandomColumn.reads_fill
#print axioms ConcreteForest.RandomColumn.tuple_law
#print axioms ConcreteForest.RandomColumn.pick_base
#print axioms ConcreteForest.RandomColumn.pick_lift
#print axioms ConcreteForest.RandomColumn.sample_pick_cone
#print axioms ConcreteForest.RandomColumn.sample_pick
#print axioms ConcreteForest.RandomColumn.swap_free
#print axioms ConcreteForest.RandomColumn.initial_reading
#print axioms ConcreteForest.RandomColumn.rows_left
#print axioms ConcreteForest.RandomColumn.rows_right
#print axioms ConcreteForest.RandomColumn.reading_natural
#print axioms ConcreteForest.RandomColumn.pin_full
#print axioms ConcreteForest.RandomColumn.pin_normalize
#print axioms ConcreteForest.RandomColumn.pin_ac
#print axioms ConcreteForest.RandomColumn.many_meas
#print axioms ConcreteForest.RandomColumn.many_root
#print axioms ConcreteForest.RandomColumn.many_ns
#print axioms ConcreteForest.RandomColumn.join_preserving
#print axioms ConcreteForest.RandomColumn.pin_meas
#print axioms ConcreteForest.RandomColumn.pin_ns
#print axioms ConcreteForest.RandomColumn.cone_values
#print axioms ConcreteForest.RandomColumn.pin_values
#print axioms ConcreteForest.RandomColumn.row_inter
#print axioms ConcreteForest.RandomColumn.row_top
#print axioms ConcreteForest.RandomColumn.compact_keys
#print axioms ConcreteForest.RandomColumn.mass_zero
#print axioms ConcreteForest.RandomColumn.mass_lift
#print axioms ConcreteForest.RandomColumn.row_identity
#print axioms ConcreteForest.RandomColumn.eval_mass
#print axioms ConcreteForest.RandomColumn.tuple_read
#print axioms ConcreteForest.RandomColumn.pin_mass_read
#print axioms ConcreteForest.RandomColumn.mounted_mass
#print axioms ConcreteForest.RandomColumn.installed_value
#print axioms ConcreteForest.RandomColumn.mounted_value
#print axioms ConcreteForest.RandomColumn.forward_rows
#print axioms ConcreteForest.RandomColumn.forward_identity
#print axioms ConcreteForest.RandomColumn.drop_meas
#print axioms ConcreteForest.RandomColumn.flatten_extra
#print axioms ConcreteForest.RandomColumn.split_eq
#print axioms ConcreteForest.RandomColumn.split_prefix
#print axioms ConcreteForest.RandomColumn.split_extra
#print axioms ConcreteForest.RandomColumn.cut_pull
#print axioms ConcreteForest.RandomColumn.FreeColumns.reverse_hit
#print axioms ConcreteForest.RandomColumn.initial_reverse
#print axioms ConcreteForest.RandomColumn.initial_reverse_hit
#print axioms ConcreteForest.RandomColumn.reverse_identity
#print axioms ConcreteForest.RandomColumn.twoPoint_gc
#print axioms ConcreteForest.RandomColumn.FreeColumns.project_right
#print axioms ConcreteForest.RandomColumn.FreeColumns.quotient
#print axioms ConcreteForest.RandomColumn.row_filter
#print axioms ConcreteForest.RandomColumn.box_charge
#print axioms ConcreteForest.RandomColumn.row_probability
#print axioms ConcreteForest.RandomColumn.ground_quotient
#print axioms ConcreteForest.RandomColumn.rows_unused
#print axioms ConcreteForest.RandomColumn.unused_free
#print axioms ConcreteForest.RandomColumn.mount_unused
#print axioms ConcreteForest.RandomColumn.positions_free
#print axioms ConcreteForest.RandomColumn.positions_quotient
#print axioms ConcreteForest.RandomColumn.open_filter
#print axioms ConcreteForest.RandomColumn.grid_inside
#print axioms ConcreteForest.RandomColumn.forest_probability
#print axioms ConcreteForest.RandomColumn.mounted_probability
#print axioms ConcreteForest.RandomColumn.pin_dense
#print axioms ConcreteForest.RandomColumn.installed_mark
#print axioms ConcreteForest.RandomColumn.single_law
#print axioms ConcreteForest.RandomColumn.slot_cone
#print axioms ConcreteForest.RandomColumn.slot_pin
#print axioms ConcreteForest.RandomColumn.install_possible
#print axioms ConcreteForest.RandomColumn.initial_both_at
#print axioms ConcreteForest.RandomColumn.initial_both
#print axioms ConcreteForest.RandomColumn.unitTest_compat
#print axioms ConcreteForest.RandomColumn.unitTest_span
#print axioms ConcreteForest.RandomColumn.unit_exists
#print axioms ConcreteForest.RandomColumn.singleRow_eq
#print axioms ConcreteForest.RandomColumn.single_sample
#print axioms ConcreteForest.RandomColumn.forced_split
#print axioms ConcreteForest.RandomColumn.split_dense
#print axioms ConcreteForest.RandomColumn.forestReal_bit
#print axioms ConcreteForest.RandomColumn.forestReal_measurable
#print axioms ConcreteForest.RandomColumn.forestReal_decided
#print axioms ConcreteForest.RandomColumn.forestReal_continuous
#print axioms ConcreteForest.RandomColumn.forestReal_injective
#print axioms ConcreteForest.RandomColumn.bits_no_point
#print axioms ConcreteForest.RandomColumn.keyZero_atomless
#print axioms ConcreteForest.RandomColumn.continuous_name
#print axioms ConcreteForest.RandomColumn.sample_name
#print axioms ConcreteForest.RandomColumn.box_measurable
#print axioms ConcreteForest.RandomColumn.boxes_generate
#print axioms ConcreteForest.RandomColumn.boxes_pi
#print axioms ConcreteForest.RandomColumn.box_ext
#print axioms ConcreteForest.RandomColumn.state_measure
#print axioms ConcreteForest.RandomColumn.input_measure
#print axioms ConcreteForest.RandomColumn.all_masks
#print axioms ConcreteForest.RandomColumn.forward_borel
#print axioms ConcreteForest.RandomColumn.SamplerFrame.row_inj
#print axioms ConcreteForest.RandomColumn.SamplerFrame.row_id
#print axioms ConcreteForest.RandomColumn.SamplerFrame.row_comp
#print axioms ConcreteForest.RandomColumn.forestJ_spec
#print axioms ConcreteForest.RandomColumn.forestV_spec
#print axioms ConcreteForest.RandomColumn.initial_data_at
#print axioms ConcreteForest.RandomColumn.initial_data
#print axioms ConcreteForest.RandomColumn.mass_base_full
#print axioms ConcreteForest.RandomColumn.one_cylinder
#print axioms ConcreteForest.RandomColumn.one_pinLaw
#print axioms ConcreteForest.RandomColumn.one_slotLaw
#print axioms ConcreteForest.RandomColumn.SamplerFrame.row_left
#print axioms ConcreteForest.RandomColumn.SamplerData.single_forward
#print axioms ConcreteForest.RandomColumn.SamplerData.single_reverse
#print axioms ConcreteForest.RandomColumn.SamplerData.both
#print axioms ConcreteForest.RandomColumn.FrameArrow.u_inj
#print axioms ConcreteForest.RandomColumn.FrameArrow.row
#print axioms ConcreteForest.RandomColumn.Coherent.trans
#print axioms ConcreteForest.RandomColumn.FrameArrow.preserve_id
#print axioms ConcreteForest.RandomColumn.FrameArrow.Preserves.trans
#print axioms ConcreteForest.RandomColumn.inputEvent_eq
#print axioms ConcreteForest.RandomColumn.joint_union
#print axioms ConcreteForest.RandomColumn.random_ext
#print axioms ConcreteForest.RandomColumn.rebase_test
#print axioms ConcreteForest.RandomColumn.change_test
#print axioms ConcreteForest.RandomColumn.exchange_first
#print axioms ConcreteForest.RandomColumn.exchange_second
#print axioms ConcreteForest.RandomColumn.exchange_action
#print axioms ConcreteForest.RandomColumn.cross_eq
#print axioms ConcreteForest.RandomColumn.cross_inj
#print axioms ConcreteForest.RandomColumn.cross_old
#print axioms ConcreteForest.RandomColumn.cross_pin
#print axioms ConcreteForest.RandomColumn.cross_lift
#print axioms ConcreteForest.RandomColumn.cross_motion
#print axioms ConcreteForest.RandomColumn.cross_inputs
#print axioms ConcreteForest.RandomColumn.asComplete_apply
#print axioms ConcreteForest.RandomColumn.exchange_test
#print axioms ConcreteForest.RandomColumn.split_base
#print axioms ConcreteForest.RandomColumn.split_rebase
#print axioms ConcreteForest.RandomColumn.split_exchange
#print axioms ConcreteForest.RandomColumn.StateName.over_coherent
#print axioms ConcreteForest.RandomColumn.StateName.lifted
#print axioms ConcreteForest.RandomColumn.StateName.raise_spec
#print axioms ConcreteForest.RandomColumn.StateName.raise_hit
#print axioms ConcreteForest.RandomColumn.StateName.over_mass
#print axioms ConcreteForest.RandomColumn.raise_support
#print axioms ConcreteForest.RandomColumn.Over.raise_coherent
#print axioms ConcreteForest.RandomColumn.StateName.exchange_old
#print axioms ConcreteForest.RandomColumn.SamplerData.fixed_possible
#print axioms ConcreteForest.RandomColumn.SamplerData.fixed_rho
#print axioms ConcreteForest.RandomColumn.SamplerData.fixed_tau
#print axioms ConcreteForest.RandomColumn.SamplerData.fixed_hit
#print axioms ConcreteForest.RandomColumn.SamplerData.fixed_preserves
#print axioms ConcreteForest.RandomColumn.unit_compress
#print axioms ConcreteForest.RandomColumn.splitIso_eq
#print axioms ConcreteForest.RandomColumn.split_action
#print axioms ConcreteForest.RandomColumn.split_fixed
#print axioms ConcreteForest.RandomColumn.pick_id
#print axioms ConcreteForest.RandomColumn.pick_id_hom
#print axioms ConcreteForest.RandomColumn.split_pick
#print axioms ConcreteForest.RandomColumn.SamplerFrame.row_surj
#print axioms ConcreteForest.RandomColumn.SamplerFrame.row_pre_range
#print axioms ConcreteForest.RandomColumn.SamplerFrame.row_right
#print axioms ConcreteForest.RandomColumn.SamplerFrame.row_swap
#print axioms ConcreteForest.RandomColumn.SamplerFrame.swap_natural
#print axioms ConcreteForest.RandomColumn.SamplerFrame.swap_pin
#print axioms ConcreteForest.RandomColumn.SamplerFrame.swap_extra
#print axioms ConcreteForest.RandomColumn.SamplerFrame.swap_old
#print axioms ConcreteForest.RandomColumn.SamplerFrame.diag_pin_map
#print axioms ConcreteForest.RandomColumn.SamplerFrame.diag_pick
#print axioms ConcreteForest.RandomColumn.SamplerFrame.diag_pin
#print axioms ConcreteForest.RandomColumn.SamplerFrame.diag_extra
#print axioms ConcreteForest.RandomColumn.SamplerFrame.diag_natural
#print axioms ConcreteForest.RandomColumn.SamplerFrame.diag_pin_fixed
#print axioms ConcreteForest.RandomColumn.SamplerFrame.diag_read_fixed
#print axioms ConcreteForest.RandomColumn.SamplerFrame.diag_old_pin
#print axioms ConcreteForest.RandomColumn.SamplerFrame.diag_old_read
#print axioms ConcreteForest.RandomColumn.mass_change
#print axioms ConcreteForest.RandomColumn.prod_preserving
#print axioms ConcreteForest.RandomColumn.swap_inside
#print axioms ConcreteForest.RandomColumn.flatten_outer
#print axioms ConcreteForest.RandomColumn.glue_meas
#print axioms ConcreteForest.RandomColumn.split_flat
#print axioms ConcreteForest.RandomColumn.split_integral
#print axioms ConcreteForest.RandomColumn.pick_comp
#print axioms ConcreteForest.RandomColumn.sum_ext
#print axioms ConcreteForest.RandomColumn.pick_swap_left
#print axioms ConcreteForest.RandomColumn.pick_swap_mid
#print axioms ConcreteForest.RandomColumn.pick_swap_end
#print axioms ConcreteForest.RandomColumn.split_three_paths
#print axioms ConcreteForest.RandomColumn.orderPins_law
#print axioms ConcreteForest.RandomColumn.orderPins_mask
#print axioms ConcreteForest.RandomColumn.orderPins_point
#print axioms ConcreteForest.RandomColumn.pin_paths
#print axioms ConcreteForest.RandomColumn.pin_integral
#print axioms ConcreteForest.RandomColumn.TableShift.single_ac
#print axioms ConcreteForest.RandomColumn.SamplerData.diag_forward_spec
#print axioms ConcreteForest.RandomColumn.SamplerData.diag_possible
#print axioms ConcreteForest.RandomColumn.SamplerData.diag_rho
#print axioms ConcreteForest.RandomColumn.SamplerData.diag_tau
#print axioms ConcreteForest.RandomColumn.SamplerData.diag_hit
#print axioms ConcreteForest.RandomColumn.SamplerData.diag_preserves
#print axioms ConcreteForest.RandomColumn.tile_foot
#print axioms ConcreteForest.RandomColumn.reduce_projection
#print axioms ConcreteForest.RandomColumn.carry_inj
#print axioms ConcreteForest.RandomColumn.carry_left
#print axioms ConcreteForest.RandomColumn.carry_right
#print axioms ConcreteForest.RandomColumn.carry_project
#print axioms ConcreteForest.RandomColumn.carry_dense
#print axioms ConcreteForest.RandomColumn.carry_strict
#print axioms ConcreteForest.RandomColumn.ProductRoot.a_inj
#print axioms ConcreteForest.RandomColumn.ProductRoot.a_fix
#print axioms ConcreteForest.RandomColumn.ProductRoot.pos
#print axioms ConcreteForest.RandomColumn.ProductRoot.in_sample
#print axioms ConcreteForest.RandomColumn.ProductRoot.sample
#print axioms ConcreteForest.RandomColumn.ProductRoot.u_inj
#print axioms ConcreteForest.RandomColumn.ProductRoot.row
#print axioms ConcreteForest.RandomColumn.ProductRoot.read
#print axioms ConcreteForest.RandomColumn.ProductRoot.pin
#print axioms ConcreteForest.RandomColumn.carry_action
#print axioms ConcreteForest.RandomColumn.carry_fixed
#print axioms ConcreteForest.RandomColumn.ProductRoot.sample_exists
#print axioms ConcreteForest.RandomColumn.ProductRoot.read_exists
#print axioms ConcreteForest.RandomColumn.ProductRoot.sample_left
#print axioms ConcreteForest.RandomColumn.ProductRoot.sample_right
#print axioms ConcreteForest.RandomColumn.ProductRoot.read_left
#print axioms ConcreteForest.RandomColumn.ProductRoot.read_right
#print axioms ConcreteForest.RandomColumn.carry_rebase
#print axioms ConcreteForest.RandomColumn.ProductRoot.new_pin
#print axioms ConcreteForest.RandomColumn.ProductRoot.new_extra
#print axioms ConcreteForest.RandomColumn.ProductRoot.new_pick
#print axioms ConcreteForest.RandomColumn.ProductRoot.new_natural
#print axioms ConcreteForest.RandomColumn.ProductRoot.ground_left
#print axioms ConcreteForest.RandomColumn.ProductRoot.ground_right
#print axioms ConcreteForest.RandomColumn.ProductRoot.position_ground
#print axioms ConcreteForest.RandomColumn.ProductRoot.position_pin
#print axioms ConcreteForest.RandomColumn.ProductRoot.forward_pin
#print axioms ConcreteForest.RandomColumn.ProductRoot.reverse_pin
#print axioms ConcreteForest.RandomColumn.ProductRoot.b_comm
#print axioms ConcreteForest.RandomColumn.ProductRoot.b_rect
#print axioms ConcreteForest.RandomColumn.ProductRoot.forward_exists
#print axioms ConcreteForest.RandomColumn.ProductRoot.reverse_exists
#print axioms ConcreteForest.RandomColumn.ProductRoot.possible
#print axioms ConcreteForest.RandomColumn.ProductRoot.hit
#print axioms ConcreteForest.RandomColumn.ProductRoot.rho
#print axioms ConcreteForest.RandomColumn.ProductRoot.tau
#print axioms ConcreteForest.RandomColumn.ProductRoot.preserves
#print axioms ConcreteForest.RandomColumn.ProductAction.full_fixed
#print axioms ConcreteForest.RandomColumn.opposite_quotients
#print axioms ConcreteForest.RandomColumn.SamplerData.activation_preserves
#print axioms ConcreteForest.RandomColumn.SamplerFrame.activation_agrees
#print axioms ConcreteForest.RandomColumn.SamplerFrame.activation_fixed
#print axioms ConcreteForest.RandomColumn.SamplerData.activation_strict
#print axioms ConcreteForest.RandomColumn.SamplerData.activation_old
#print axioms ConcreteForest.RandomColumn.BooleanChain.step_step
#print axioms ConcreteForest.RandomColumn.BooleanChain.step_ne
#print axioms ConcreteForest.RandomColumn.BooleanChain.down_step
#print axioms ConcreteForest.RandomColumn.BooleanChain.common
#print axioms ConcreteForest.RandomColumn.BooleanChain.lower_eq
#print axioms ConcreteForest.RandomColumn.BooleanChain.lower_at
#print axioms ConcreteForest.RandomColumn.BooleanChain.lower_up
#print axioms ConcreteForest.RandomColumn.BooleanChain.lower_ne
#print axioms ConcreteForest.RandomColumn.BooleanChain.lift_condition
#print axioms ConcreteForest.RandomColumn.BooleanChain.lower_projection
#print axioms ConcreteForest.RandomColumn.BooleanChain.into_inj
#print axioms ConcreteForest.RandomColumn.BooleanChain.project_into
#print axioms ConcreteForest.RandomColumn.BooleanChain.into_cone
#print axioms ConcreteForest.RandomColumn.BooleanChain.into_step
#print axioms ConcreteForest.RandomColumn.BooleanChain.into_old
#print axioms ConcreteForest.RandomColumn.BooleanChain.dense
#print axioms ConcreteForest.RandomColumn.BooleanChain.dense_ne
#print axioms ConcreteForest.RandomColumn.BooleanChain.ext_limit
#print axioms ConcreteForest.RandomColumn.BooleanChain.project_step
#print axioms ConcreteForest.RandomColumn.ChainMap.project_ne
#print axioms ConcreteForest.RandomColumn.ChainMap.down_projection
#print axioms ConcreteForest.RandomColumn.ChainMap.induced_inj
#print axioms ConcreteForest.RandomColumn.ChainMap.induced_old
#print axioms ConcreteForest.RandomColumn.ChainMap.induced_project
#print axioms ConcreteForest.RandomColumn.ChainAction.extend_exists
#print axioms ConcreteForest.RandomColumn.ChainAction.perm_old
#print axioms ConcreteForest.RandomColumn.ChainAction.dense
#print axioms ConcreteForest.RandomColumn.ChainAction.compress
#print axioms ConcreteForest.RandomColumn.ChainAction.natural
#print axioms ConcreteForest.RandomColumn.pull_coherent
#print axioms ConcreteForest.RandomColumn.ChainMap.probability
#print axioms ConcreteForest.RandomColumn.BooleanChain.state
#print axioms ConcreteForest.RandomColumn.BooleanChain.onto_fixed
#print axioms ConcreteForest.RandomColumn.BooleanChain.onto_ground
#print axioms ConcreteForest.RandomColumn.BooleanChain.onto_inputs
#print axioms ConcreteForest.RandomColumn.BooleanChain.factor_fixed
#print axioms ConcreteForest.RandomColumn.SamplerChain.pin_exists
#print axioms ConcreteForest.RandomColumn.SamplerChain.pin_old
#print axioms ConcreteForest.RandomColumn.SamplerChain.sample_exists
#print axioms ConcreteForest.RandomColumn.SamplerChain.sample_old
#print axioms ConcreteForest.RandomColumn.SamplerChain.read_exists
#print axioms ConcreteForest.RandomColumn.SamplerChain.read_old
#print axioms ConcreteForest.RandomColumn.SamplerChain.ground_old
#print axioms ConcreteForest.RandomColumn.SamplerChain.pos_old
#print axioms ConcreteForest.RandomColumn.SamplerChain.end_pos_id
#print axioms ConcreteForest.RandomColumn.SamplerChain.end_pos_comp
#print axioms ConcreteForest.RandomColumn.SamplerChain.end_ground
#print axioms ConcreteForest.RandomColumn.SamplerChain.row_exists
#print axioms ConcreteForest.RandomColumn.SamplerChain.row_old
#print axioms ConcreteForest.RandomColumn.SamplerChain.end_pin
#print axioms ConcreteForest.RandomColumn.SamplerChain.end_extra
#print axioms ConcreteForest.RandomColumn.SamplerChain.end_pick
#print axioms ConcreteForest.RandomColumn.SamplerChain.end_natural
#print axioms ConcreteForest.RandomColumn.SamplerChain.end_nested
#print axioms ConcreteForest.RandomColumn.SamplerChain.ground_exists
#print axioms ConcreteForest.RandomColumn.SamplerChain.pos_exists
#print axioms ConcreteForest.RandomColumn.SamplerChain.forward_exists
#print axioms ConcreteForest.RandomColumn.SamplerChain.reverse_exists
#print axioms ConcreteForest.RandomColumn.SamplerChain.shift_eq
#print axioms ConcreteForest.RandomColumn.SamplerChain.possible
#print axioms ConcreteForest.RandomColumn.SamplerChain.hit
#print axioms ConcreteForest.RandomColumn.SamplerChain.rho
#print axioms ConcreteForest.RandomColumn.SamplerChain.tau
#print axioms ConcreteForest.RandomColumn.SamplerChain.preserves
#print axioms ConcreteForest.RandomColumn.PathSquare.ident
#print axioms ConcreteForest.RandomColumn.PathSquare.trans
#print axioms ConcreteForest.RandomColumn.PathSquare.over
#print axioms ConcreteForest.RandomColumn.PathSquare.fixed_lower
#print axioms ConcreteForest.RandomColumn.PathSquare.enlarge
#print axioms ConcreteForest.RandomColumn.PathSquare.shrink
#print axioms ConcreteForest.RandomColumn.PathSquare.random
#print axioms ConcreteForest.RandomColumn.PathSquare.product
#print axioms ConcreteForest.RandomColumn.Over.follow_old
#print axioms ConcreteForest.RandomColumn.PathSquare.keep
#print axioms ConcreteForest.RandomColumn.read_factor
#print axioms ConcreteForest.RandomColumn.move_factor
#print axioms ConcreteForest.RandomColumn.enlarge_factor
#print axioms ConcreteForest.RandomColumn.PathSquare.extend_both
#print axioms ConcreteForest.RandomColumn.Endpoint.sample_inj
#print axioms ConcreteForest.RandomColumn.Endpoint.old_inj
#print axioms ConcreteForest.RandomColumn.Endpoint.link_inj
#print axioms ConcreteForest.RandomColumn.Endpoint.link_left
#print axioms ConcreteForest.RandomColumn.Endpoint.link_right
#print axioms ConcreteForest.RandomColumn.Endpoint.identified
#print axioms ConcreteForest.RandomColumn.Endpoint.square
#print axioms ConcreteForest.RandomColumn.Endpoint.old_strict
#print axioms ConcreteForest.RandomColumn.Endpoint.inserted_strict
#print axioms ConcreteForest.RandomColumn.EndpointMap.ext
#print axioms ConcreteForest.RandomColumn.EndpointMap.rebase_eq
#print axioms ConcreteForest.RandomColumn.EndpointMap.sample_eq
#print axioms ConcreteForest.RandomColumn.EndpointMap.square
#print axioms ConcreteForest.RandomColumn.EndpointMap.left
#print axioms ConcreteForest.RandomColumn.EndpointMap.right
#print axioms ConcreteForest.RandomColumn.EndpointMap.link
#print axioms ConcreteForest.RandomColumn.EndpointMap.comp_up
#print axioms ConcreteForest.RandomColumn.EndpointMap.compare
#print axioms ConcreteForest.RandomColumn.SamplerFrame.activate_fixed
#print axioms ConcreteForest.RandomColumn.Endpoint.agreement
#print axioms ConcreteForest.RandomColumn.Endpoint.prefix_agreement
#print axioms ConcreteForest.RandomColumn.Endpoint.before
#print axioms ConcreteForest.RandomColumn.Endpoint.replacement
#print axioms ConcreteForest.RandomColumn.Endpoint.paths
#print axioms ConcreteForest.RandomColumn.orbit_self
#print axioms ConcreteForest.RandomColumn.copy_strict
#print axioms ConcreteForest.RandomColumn.copy_endpoint
#print axioms ConcreteForest.RandomColumn.region_rep
#print axioms ConcreteForest.RandomColumn.region_ne
#print axioms ConcreteForest.RandomColumn.region_mono
#print axioms ConcreteForest.RandomColumn.region_inter
#print axioms ConcreteForest.RandomColumn.region_disjoint
#print axioms ConcreteForest.RandomColumn.region_ext
#print axioms ConcreteForest.RandomColumn.region_eq
#print axioms ConcreteForest.RandomColumn.region_dense
#print axioms ConcreteForest.RandomColumn.region_below
#print axioms ConcreteForest.RandomColumn.OpenArrow.back_open
#print axioms ConcreteForest.RandomColumn.OpenArrow.adj_open
#print axioms ConcreteForest.RandomColumn.OpenArrow.adj_exists
#print axioms ConcreteForest.RandomColumn.OpenArrow.up_open
#print axioms ConcreteForest.RandomColumn.OpenArrow.project_open
#print axioms ConcreteForest.RandomColumn.OpenArrow.inj
#print axioms ConcreteForest.RandomColumn.OpenArrow.comp
#print axioms ConcreteForest.RandomColumn.rootOf_cont
#print axioms ConcreteForest.RandomColumn.rootOf_open
#print axioms ConcreteForest.RandomColumn.rootOf_trace
#print axioms ConcreteForest.RandomColumn.rootOf_onto
#print axioms ConcreteForest.RandomColumn.Grove.patch_open
#print axioms ConcreteForest.RandomColumn.Grove.root_cont
#print axioms ConcreteForest.RandomColumn.Grove.tree_cont
#print axioms ConcreteForest.RandomColumn.Grove.small_open
#print axioms ConcreteForest.RandomColumn.Grove.small_dense
#print axioms ConcreteForest.RandomColumn.Grove.compact_patch
#print axioms ConcreteForest.RandomColumn.Grove.code_inj
#print axioms ConcreteForest.RandomColumn.rows_finite
#print axioms ConcreteForest.RandomColumn.forestMap_cont
#print axioms ConcreteForest.RandomColumn.Grove.root_surj
#print axioms ConcreteForest.RandomColumn.Grove.root_image
#print axioms ConcreteForest.RandomColumn.Grove.root_open
#print axioms ConcreteForest.RandomColumn.Grove.base_eq
#print axioms ConcreteForest.RandomColumn.Grove.base_inj
#print axioms ConcreteForest.RandomColumn.Grove.base_project
#print axioms ConcreteForest.RandomColumn.SpaceAction.op
#print axioms ConcreteForest.RandomColumn.SpaceAction.unit
#print axioms ConcreteForest.RandomColumn.SpaceAction.prod
#print axioms ConcreteForest.RandomColumn.SpaceAction.map_open
#print axioms ConcreteForest.RandomColumn.SpaceAction.comm
#print axioms ConcreteForest.RandomColumn.Grove.fixed
#print axioms ConcreteForest.RandomColumn.Grove.at_cont
#print axioms ConcreteForest.RandomColumn.Grove.at_surj
#print axioms ConcreteForest.RandomColumn.Grove.join_orbit
#print axioms ConcreteForest.RandomColumn.Grove.orbit
#print axioms ConcreteForest.RandomColumn.Grove.fixed_iff
#print axioms ConcreteForest.RandomColumn.Grove.compress
#print axioms ConcreteForest.RandomColumn.Atlas.isOpen
#print axioms ConcreteForest.RandomColumn.Atlas.cases
#print axioms ConcreteForest.RandomColumn.Atlas.detects
#print axioms ConcreteForest.RandomColumn.Atlas.inc_action
#print axioms ConcreteForest.RandomColumn.raw_compress
#print axioms ConcreteForest.RandomColumn.Atlas.compress
#print axioms ConcreteForest.RandomColumn.colour_iff
#print axioms ConcreteForest.RandomColumn.colour_cont
#print axioms ConcreteForest.RandomColumn.palette_iff
#print axioms ConcreteForest.RandomColumn.palette_colour
#print axioms ConcreteForest.RandomColumn.palette_clopen
#print axioms ConcreteForest.RandomColumn.palette_live
#print axioms ConcreteForest.RandomColumn.obsColour_eq
#print axioms ConcreteForest.RandomColumn.observe_ext
#print axioms ConcreteForest.RandomColumn.observe_surj
#print axioms ConcreteForest.RandomColumn.reduceColour_val
#print axioms ConcreteForest.RandomColumn.observe_const
#print axioms ConcreteForest.RandomColumn.observe_cont
#print axioms ConcreteForest.RandomColumn.observe_open
#print axioms ConcreteForest.RandomColumn.early_inj
#print axioms ConcreteForest.RandomColumn.early_action
#print axioms ConcreteForest.RandomColumn.palette_mono
#print axioms ConcreteForest.RandomColumn.observe_mono
#print axioms ConcreteForest.RandomColumn.early_nested
#print axioms ConcreteForest.RandomColumn.colour_decides
#print axioms ConcreteForest.RandomColumn.row_tests
#print axioms ConcreteForest.RandomColumn.patch_tests
#print axioms ConcreteForest.RandomColumn.observation_union
#print axioms ConcreteForest.RandomColumn.old_observation
#print axioms ConcreteForest.RandomColumn.joint_val
#print axioms ConcreteForest.RandomColumn.joint_le
#print axioms ConcreteForest.RandomColumn.joint_rep
#print axioms ConcreteForest.RandomColumn.OpenArrow.joint_up
#print axioms ConcreteForest.RandomColumn.SpaceAction.joint_motion
#print axioms ConcreteForest.RandomColumn.Atlas.joint_detects
#print axioms ConcreteForest.RandomColumn.Atlas.joint_le
#print axioms ConcreteForest.RandomColumn.catJoint_empty
#print axioms ConcreteForest.RandomColumn.catJoint_eq
#print axioms ConcreteForest.RandomColumn.catJoint_inter
#print axioms ConcreteForest.RandomColumn.raw_section_action
#print axioms ConcreteForest.RandomColumn.raw_fixed_piece
#print axioms ConcreteForest.RandomColumn.Atlas.fixed_piece
#print axioms ConcreteForest.RandomColumn.reads_map
#print axioms ConcreteForest.RandomColumn.flat_cont
#print axioms ConcreteForest.RandomColumn.tile_meas
#print axioms ConcreteForest.RandomColumn.tile_selected
#print axioms ConcreteForest.RandomColumn.tile_other
#print axioms ConcreteForest.RandomColumn.tile_inside
#print axioms ConcreteForest.RandomColumn.FibreRow.meas
#print axioms ConcreteForest.RandomColumn.FibreRow.sample_eq
#print axioms ConcreteForest.RandomColumn.tile_sample
#print axioms ConcreteForest.RandomColumn.sample_inside
#print axioms ConcreteForest.RandomColumn.FibreRow.invariant
#print axioms ConcreteForest.RandomColumn.Grove.draw
#print axioms ConcreteForest.RandomColumn.FibreRow.from_read
#print axioms ConcreteForest.RandomColumn.FibreRow.gate_read
#print axioms ConcreteForest.RandomColumn.FibreRow.gate_open
#print axioms ConcreteForest.RandomColumn.sample_pairs
#print axioms ConcreteForest.RandomColumn.FibreRow.block_open
#print axioms ConcreteForest.RandomColumn.FibrePoint.root_cont
#print axioms ConcreteForest.RandomColumn.FibrePoint.slot_cont
#print axioms ConcreteForest.RandomColumn.FibrePoint.raw_inj
#print axioms ConcreteForest.RandomColumn.FibrePoint.cont
#print axioms ConcreteForest.RandomColumn.tuple_span
#print axioms ConcreteForest.RandomColumn.grove_sampling
#print axioms ConcreteForest.RandomColumn.groveJ_inj
#print axioms ConcreteForest.RandomColumn.groveJ_fixed
#print axioms ConcreteForest.RandomColumn.groveJ_val
#print axioms ConcreteForest.RandomColumn.groveJ_read
#print axioms ConcreteForest.RandomColumn.FibrePoint.root_image
#print axioms ConcreteForest.RandomColumn.FibrePoint.root_open
#print axioms ConcreteForest.RandomColumn.tupleBase_inj
#print axioms ConcreteForest.RandomColumn.tuple_project
#print axioms ConcreteForest.RandomColumn.FibrePoint.pick_cont
#print axioms ConcreteForest.RandomColumn.FibrePoint.fill
#print axioms ConcreteForest.RandomColumn.FibrePoint.pick_open
#print axioms ConcreteForest.RandomColumn.tupleMap_inj
#print axioms ConcreteForest.RandomColumn.tupleMap_self
#print axioms ConcreteForest.RandomColumn.tupleMap_comp
#print axioms ConcreteForest.RandomColumn.tupleMap_base
#print axioms ConcreteForest.RandomColumn.FibreRow.push_in
#print axioms ConcreteForest.RandomColumn.FibreRow.push_out
#print axioms ConcreteForest.RandomColumn.FibreRow.pick_holds
#print axioms ConcreteForest.RandomColumn.FibreRow.pick_reads
#print axioms ConcreteForest.RandomColumn.FibreRow.push_val
#print axioms ConcreteForest.RandomColumn.groveJ_pick
#print axioms ConcreteForest.RandomColumn.baseRow_val
#print axioms ConcreteForest.RandomColumn.groveJ_base
#print axioms ConcreteForest.RandomColumn.tupleSingle_trace
#print axioms ConcreteForest.RandomColumn.tupleSingle_over
#print axioms ConcreteForest.RandomColumn.tupleSingle_val
#print axioms ConcreteForest.RandomColumn.groveJ_single
#print axioms ConcreteForest.RandomColumn.trim_projection
#print axioms ConcreteForest.RandomColumn.carryR_inj
#print axioms ConcreteForest.RandomColumn.carryR_left
#print axioms ConcreteForest.RandomColumn.carryR_right
#print axioms ConcreteForest.RandomColumn.carryR_project
#print axioms ConcreteForest.RandomColumn.carryR_strict
#print axioms ConcreteForest.RandomColumn.carryR_action
#print axioms ConcreteForest.RandomColumn.FibrePoint.combine
#print axioms ConcreteForest.RandomColumn.tuple_zero
#print axioms ConcreteForest.RandomColumn.tuple_concat
#print axioms ConcreteForest.RandomColumn.tuple_split
#print axioms ConcreteForest.RandomColumn.tuple_dense
#print axioms ConcreteForest.RandomColumn.tuple_ext
#print axioms ConcreteForest.RandomColumn.tuple_product
#print axioms ConcreteForest.RandomColumn.grovePos_left
#print axioms ConcreteForest.RandomColumn.grovePos_right
#print axioms ConcreteForest.RandomColumn.grovePos_self
#print axioms ConcreteForest.RandomColumn.grovePos_comp
#print axioms ConcreteForest.RandomColumn.grovePos_fix
#print axioms ConcreteForest.RandomColumn.grove_reading
#print axioms ConcreteForest.RandomColumn.groveRead_pin
#print axioms ConcreteForest.RandomColumn.groveRead_extra
#print axioms ConcreteForest.RandomColumn.tuple_left
#print axioms ConcreteForest.RandomColumn.tuple_right
#print axioms ConcreteForest.RandomColumn.groveRead_natural
#print axioms ConcreteForest.RandomColumn.groveFrame_fixed
#print axioms ConcreteForest.RandomColumn.groveFrame_prefix
#print axioms ConcreteForest.RandomColumn.groveFrame_pin
#print axioms ConcreteForest.RandomColumn.Over.of_bijective
#print axioms ConcreteForest.RandomColumn.tuple_equiv
#print axioms ConcreteForest.RandomColumn.tuple_empty
#print axioms ConcreteForest.RandomColumn.tuple_unit
#print axioms ConcreteForest.RandomColumn.tuple_add
#print axioms ConcreteForest.RandomColumn.tuple_change
#print axioms ConcreteForest.RandomColumn.tuple_probability
#print axioms ConcreteForest.RandomColumn.tuple_increment
#print axioms ConcreteForest.RandomColumn.grove_ground_prob
#print axioms ConcreteForest.RandomColumn.grove_position_prob
#print axioms ConcreteForest.RandomColumn.open_demands
#print axioms ConcreteForest.RandomColumn.open_substitute
#print axioms ConcreteForest.RandomColumn.paint_inside
#print axioms ConcreteForest.RandomColumn.pinned_eq
#print axioms ConcreteForest.RandomColumn.paint_states
#print axioms ConcreteForest.RandomColumn.grove_probability
#print axioms ConcreteForest.RandomColumn.relative_sampler
#print axioms ConcreteForest.RandomColumn.relative_sampler_hit
#print axioms ConcreteForest.RandomColumn.FibreRow.meet
#print axioms ConcreteForest.RandomColumn.tuple_identity
#print axioms ConcreteForest.RandomColumn.grove_tau
#print axioms ConcreteForest.RandomColumn.grove_rectangle
#print axioms ConcreteForest.RandomColumn.arrange_state
#print axioms ConcreteForest.RandomColumn.arranged_hit
#print axioms ConcreteForest.RandomColumn.grove_possible
#print axioms ConcreteForest.RandomColumn.arranged_open
#print axioms ConcreteForest.RandomColumn.fibre_decides
#print axioms ConcreteForest.RandomColumn.AtCat.clopen
#print axioms ConcreteForest.RandomColumn.AtCat.eval
#print axioms ConcreteForest.RandomColumn.pair_specialize
#print axioms ConcreteForest.RandomColumn.Arranges.specialize
#print axioms ConcreteForest.RandomColumn.arranged_resolved
#print axioms ConcreteForest.RandomColumn.paired_values
#print axioms ConcreteForest.RandomColumn.FibreRow.block_closed
#print axioms ConcreteForest.RandomColumn.AtCat.pinned
#print axioms ConcreteForest.RandomColumn.root_decision
#print axioms ConcreteForest.RandomColumn.AtCat.evaluate_row
#print axioms ConcreteForest.RandomColumn.row_keys
#print axioms ConcreteForest.RandomColumn.pin_ae
#print axioms ConcreteForest.RandomColumn.pin_keys
#print axioms ConcreteForest.RandomColumn.arranged_mass
#print axioms ConcreteForest.RandomColumn.grove_pin_read
#print axioms ConcreteForest.RandomColumn.grove_mount_read
#print axioms ConcreteForest.RandomColumn.grove_forward_rows
#print axioms ConcreteForest.RandomColumn.grove_rho
#print axioms ConcreteForest.RandomColumn.grove_data
#print axioms ConcreteForest.RandomColumn.grove_activation
#print axioms ConcreteForest.RandomColumn.single_project
#print axioms ConcreteForest.RandomColumn.pair_morphism
#print axioms ConcreteForest.RandomColumn.pair_unequal
#print axioms ConcreteForest.RandomColumn.side_open
#print axioms ConcreteForest.RandomColumn.pairSame_open
#print axioms ConcreteForest.RandomColumn.pairSame_value
#print axioms ConcreteForest.RandomColumn.pair_dense
#print axioms ConcreteForest.RandomColumn.different_open
#print axioms ConcreteForest.RandomColumn.separated_tuple
#print axioms ConcreteForest.RandomColumn.mesh_apart
#print axioms ConcreteForest.RandomColumn.mesh_code
#print axioms ConcreteForest.RandomColumn.mesh_refine
#print axioms ConcreteForest.RandomColumn.mesh_positive
#print axioms ConcreteForest.RandomColumn.mesh_select
#print axioms ConcreteForest.RandomColumn.grove_separate_at
#print axioms ConcreteForest.RandomColumn.grove_separate
#print axioms ConcreteForest.RandomColumn.grove_decides_key
#print axioms ConcreteForest.RandomColumn.grove_decides
#print axioms ConcreteForest.RandomColumn.grove_real_decided
#print axioms ConcreteForest.RandomColumn.grove_real_continuous
#print axioms ConcreteForest.RandomColumn.grove_real_injective
#print axioms ConcreteForest.RandomColumn.grove_continuous_name
#print axioms ConcreteForest.RandomColumn.grove_sample_name
#print axioms ConcreteForest.RandomColumn.zeroKeys_meas
#print axioms ConcreteForest.RandomColumn.zeroKeys_mass
#print axioms ConcreteForest.RandomColumn.evalAtZero_meas
#print axioms ConcreteForest.RandomColumn.zero_eq
#print axioms ConcreteForest.RandomColumn.zero_support
#print axioms ConcreteForest.RandomColumn.zero_meets
#print axioms ConcreteForest.RandomColumn.Endpoint.track
#print axioms ConcreteForest.RandomColumn.Endpoint.track_zero
#print axioms ConcreteForest.RandomColumn.Endpoint.test_zero
#print axioms ConcreteForest.RandomColumn.compact_maps_polish
#print axioms ConcreteForest.RandomColumn.cantor_maps_standard
#print axioms ConcreteForest.RandomColumn.cantor_maps_injective
#print axioms ConcreteForest.RandomColumn.applyCode_meas
#print axioms ConcreteForest.RandomColumn.code_test
#print axioms ConcreteForest.RandomColumn.CantorCode.run_up
#print axioms ConcreteForest.RandomColumn.CantorCode.atomless
#print axioms ConcreteForest.RandomColumn.stone_code
#print axioms ConcreteForest.RandomColumn.Tracks.up
#print axioms ConcreteForest.RandomColumn.Tracks.insert
#print axioms ConcreteForest.RandomColumn.grove_tracks
#print axioms ConcreteForest.RandomColumn.inTree_map
#print axioms ConcreteForest.RandomColumn.agree_compl
#print axioms ConcreteForest.RandomColumn.inTree_agree
#print axioms ConcreteForest.RandomColumn.branches_compact
#print axioms ConcreteForest.RandomColumn.branches_push
#print axioms ConcreteForest.RandomColumn.JointSet.compl
#print axioms ConcreteForest.RandomColumn.JointSet.union
#print axioms ConcreteForest.RandomColumn.JointSet.inter
#print axioms ConcreteForest.RandomColumn.JointSet.all
#print axioms ConcreteForest.RandomColumn.JointSet.any
#print axioms ConcreteForest.RandomColumn.JointSet.old
#print axioms ConcreteForest.RandomColumn.JointSet.input
#print axioms ConcreteForest.RandomColumn.JointSet.projection
#print axioms ConcreteForest.RandomColumn.JointSet.diffBit
#print axioms ConcreteForest.RandomColumn.JointSet.tree
#print axioms ConcreteForest.RandomColumn.CantorCode.tree_read
#print axioms ConcreteForest.RandomColumn.CantorCode.tree_mass
#print axioms ConcreteForest.RandomColumn.CantorCode.tree_support
#print axioms ConcreteForest.RandomColumn.CantorCode.tree_positive
#print axioms ConcreteForest.RandomColumn.CantorCode.positive_up
#print axioms ConcreteForest.RandomColumn.Tracks.inTree_eq
#print axioms ConcreteForest.RandomColumn.Tracks.hit
#print axioms ConcreteForest.RandomColumn.Tracks.hit_below
#print axioms ConcreteForest.RandomColumn.groveCopy_inj
#print axioms ConcreteForest.RandomColumn.groveCopy_base
#print axioms ConcreteForest.RandomColumn.groveCopy_prob
#print axioms ConcreteForest.RandomColumn.groveCopy_product
#print axioms ConcreteForest.RandomColumn.groveCopy_prefix
#print axioms ConcreteForest.RandomColumn.grove_probes
#print axioms ConcreteForest.RandomColumn.Charged.restrict
#print axioms ConcreteForest.RandomColumn.Charged.extend
#print axioms ConcreteForest.RandomColumn.Charged.countable_join
#print axioms ConcreteForest.RandomColumn.Charged.ccc
#print axioms ConcreteForest.RandomColumn.size_countable
#print axioms ConcreteForest.RandomColumn.size_prod
#print axioms ConcreteForest.RandomColumn.size_finset
#print axioms ConcreteForest.RandomColumn.Charged.size
#print axioms ConcreteForest.RandomColumn.size_extension
#print axioms ConcreteForest.RandomColumn.size_product
#print axioms ConcreteForest.RandomColumn.size_pi
#print axioms ConcreteForest.RandomColumn.size_sigma
#print axioms ConcreteForest.RandomColumn.size_tuple
#print axioms ConcreteForest.RandomColumn.size_grove
#print axioms ConcreteForest.RandomColumn.SamplerFrame.Small.row
#print axioms ConcreteForest.RandomColumn.SamplerFrame.Small.fixed
#print axioms ConcreteForest.RandomColumn.SamplerFrame.Small.diagonal
#print axioms ConcreteForest.RandomColumn.ProductRoot.small
#print axioms ConcreteForest.RandomColumn.grove_small
#print axioms ConcreteForest.RandomColumn.BooleanChain.size
#print axioms ConcreteForest.RandomColumn.SamplerChain.small
#print axioms ConcreteForest.RandomColumn.choose_thread
#print axioms ConcreteForest.RandomColumn.BooleanChain.Continuous.tail
#print axioms ConcreteForest.RandomColumn.ChainMap.same
#print axioms ConcreteForest.RandomColumn.ChainMap.interpolate
#print axioms ConcreteForest.RandomColumn.ChainMap.thread
#print axioms ConcreteForest.RandomColumn.BooleanChain.final_tail
#print axioms ConcreteForest.RandomColumn.ChainMap.path_limit
#print axioms ConcreteForest.RandomColumn.ChainMap.strict_limit
#print axioms ConcreteForest.RandomColumn.BooleanChain.flat_continuous
#print axioms ConcreteForest.RandomColumn.BooleanChain.fixed_path
#print axioms ConcreteForest.RandomColumn.seed_cases
#print axioms ConcreteForest.RandomColumn.seed_nat
#print axioms ConcreteForest.RandomColumn.Charged.nontrivial
#print axioms ConcreteForest.RandomColumn.Charged.seed_inj
#print axioms ConcreteForest.RandomColumn.seed_charged
#print axioms ConcreteForest.RandomColumn.Charged.over_seed
#print axioms ConcreteForest.RandomColumn.charged_iff
#print axioms ConcreteForest.RandomColumn.Absolute.extend
#print axioms ConcreteForest.RandomColumn.absolute_of_over
#print axioms ConcreteForest.RandomColumn.BooleanChain.absolute
#print axioms ConcreteForest.RandomColumn.BooleanChain.charged
#print axioms ConcreteForest.RandomColumn.BooleanChain.endpoint
#print axioms ConcreteForest.RandomColumn.Often.test
#print axioms ConcreteForest.RandomColumn.Often.hit
#print axioms ConcreteForest.RandomColumn.project_cut
#print axioms ConcreteForest.RandomColumn.Often.rectangles
#print axioms ConcreteForest.RandomColumn.Often.product
#print axioms ConcreteForest.RandomColumn.often_limit
#print axioms ConcreteForest.RandomColumn.joint_mass
#print axioms ConcreteForest.RandomColumn.joint_antitone
#print axioms ConcreteForest.RandomColumn.random_inf_mass
#print axioms ConcreteForest.RandomColumn.random_inf_pos
#print axioms ConcreteForest.RandomColumn.random_lower
#print axioms ConcreteForest.RandomColumn.Often.random
#print axioms ConcreteForest.RandomColumn.Grove.letter_disjoint
#print axioms ConcreteForest.RandomColumn.Grove.fresh
#print axioms ConcreteForest.RandomColumn.digits_complete
#print axioms ConcreteForest.RandomColumn.digit_sep
#print axioms ConcreteForest.RandomColumn.digit_full
#print axioms ConcreteForest.RandomColumn.grove_digits
#print axioms ConcreteForest.RandomColumn.countable_windows
#print axioms ConcreteForest.RandomColumn.windowAt_surj
#print axioms ConcreteForest.RandomColumn.chooseWindow_small
#print axioms ConcreteForest.RandomColumn.chooseWindow_onto
#print axioms ConcreteForest.RandomColumn.NullHull.cover_term
#print axioms ConcreteForest.RandomColumn.NullHull.cover_up
#print axioms ConcreteForest.RandomColumn.NullHull.cover_dec
#print axioms ConcreteForest.RandomColumn.NullHull.birth
#print axioms ConcreteForest.RandomColumn.Digits.above_dec
#print axioms ConcreteForest.RandomColumn.Digits.above_often
#print axioms ConcreteForest.RandomColumn.Digits.unbounded
#print axioms ConcreteForest.RandomColumn.pointName_bit
#print axioms ConcreteForest.RandomColumn.pointName_cont
#print axioms ConcreteForest.RandomColumn.trace_window
#print axioms ConcreteForest.RandomColumn.inWindow_mono
#print axioms ConcreteForest.RandomColumn.inWindow_up
#print axioms ConcreteForest.RandomColumn.inNull_up
#print axioms ConcreteForest.RandomColumn.NullHull.belongs_up
#print axioms ConcreteForest.RandomColumn.NullHull.use_term
#print axioms ConcreteForest.RandomColumn.NullHull.covered
#print axioms ConcreteForest.RandomColumn.stone_exists
#print axioms ConcreteForest.RandomColumn.stone_all
#print axioms ConcreteForest.RandomColumn.stone_limsup
#print axioms ConcreteForest.RandomColumn.windowLimsup_meas
#print axioms ConcreteForest.RandomColumn.budget_finite
#print axioms ConcreteForest.RandomColumn.windowLimsup_null
#print axioms ConcreteForest.RandomColumn.Digits.read_eq
#print axioms ConcreteForest.RandomColumn.windowHit_read
#print axioms ConcreteForest.RandomColumn.inNull_read
#print axioms ConcreteForest.RandomColumn.null_birth
#print axioms ConcreteForest.RandomColumn.NullTests.points
#print axioms ConcreteForest.RandomColumn.Digits.above_up
#print axioms ConcreteForest.RandomColumn.NullTests.random
#print axioms ConcreteForest.RandomColumn.NullTests.product
#print axioms ConcreteForest.RandomColumn.Digits.ext
#print axioms ConcreteForest.RandomColumn.NullHull.ext
#print axioms ConcreteForest.RandomColumn.BooleanChain.constant_value
#print axioms ConcreteForest.RandomColumn.null_threads
#print axioms ConcreteForest.RandomColumn.hullSet_meas
#print axioms ConcreteForest.RandomColumn.ValidHull.null
#print axioms ConcreteForest.RandomColumn.NullHull.decides
#print axioms ConcreteForest.RandomColumn.NullHull.valid
#print axioms ConcreteForest.RandomColumn.NullHull.belongs_read
#print axioms ConcreteForest.RandomColumn.small_window
#print axioms ConcreteForest.RandomColumn.small_partition
#print axioms ConcreteForest.RandomColumn.singleton_hull
#print axioms ConcreteForest.RandomColumn.hull_cofinal
#print axioms ConcreteForest.RandomColumn.hull_of_reading
#print axioms ConcreteForest.RandomColumn.CutMark.stable
#print axioms ConcreteForest.RandomColumn.CutMark.points
#print axioms ConcreteForest.RandomColumn.CutMap.inj
#print axioms ConcreteForest.RandomColumn.CutMap.correct
#print axioms ConcreteForest.RandomColumn.CutChain.fixed
#print axioms ConcreteForest.RandomColumn.CutChain.list_eq
#print axioms ConcreteForest.RandomColumn.CutChain.code_eq
#print axioms ConcreteForest.RandomColumn.CutMark.listing_over
#print axioms ConcreteForest.RandomColumn.CutMark.Small.lower
#print axioms ConcreteForest.RandomColumn.CutMark.Small.random
#print axioms ConcreteForest.RandomColumn.CutMark.Small.product
#print axioms ConcreteForest.RandomColumn.CutMark.Small.activate
#print axioms ConcreteForest.RandomColumn.CutMark.listing_small
#print axioms ConcreteForest.RandomColumn.CutMark.install_small
#print axioms ConcreteForest.RandomColumn.CutChain.small
#print axioms ConcreteForest.RandomColumn.Endpoint.ext
#print axioms ConcreteForest.RandomColumn.Endpoint.cancel
#print axioms ConcreteForest.RandomColumn.Endpoint.strict_id
#print axioms ConcreteForest.RandomColumn.Endpoint.Strict.trans
#print axioms ConcreteForest.RandomColumn.Endpoint.Strict.below
#print axioms ConcreteForest.RandomColumn.Endpoint.Strict.charge
#print axioms ConcreteForest.RandomColumn.Endpoint.keep
#print axioms ConcreteForest.RandomColumn.Endpoint.self
#print axioms ConcreteForest.RandomColumn.Endpoint.lift_strict
#print axioms ConcreteForest.RandomColumn.Endpoint.factor_eq
#print axioms ConcreteForest.RandomColumn.Endpoint.through_iff
#print axioms ConcreteForest.RandomColumn.Endpoint.Through.trans
#print axioms ConcreteForest.RandomColumn.CutMark.turn_strict
#print axioms ConcreteForest.RandomColumn.CutMap.lower
#print axioms ConcreteForest.RandomColumn.CutMap.turn
#print axioms ConcreteForest.RandomColumn.Endpoint.enter_strict
#print axioms ConcreteForest.RandomColumn.Endpoint.random_square
#print axioms ConcreteForest.RandomColumn.Endpoint.Strict.random
#print axioms ConcreteForest.RandomColumn.Endpoint.random_then
#print axioms ConcreteForest.RandomColumn.Endpoint.random_id
#print axioms ConcreteForest.RandomColumn.Endpoint.enter_comm
#print axioms ConcreteForest.RandomColumn.Endpoint.meetAt
#print axioms ConcreteForest.RandomColumn.Endpoint.pass_left
#print axioms ConcreteForest.RandomColumn.Endpoint.pass_right
#print axioms ConcreteForest.RandomColumn.Endpoint.pass_square
#print axioms ConcreteForest.RandomColumn.Endpoint.pass_strict
#print axioms ConcreteForest.RandomColumn.Endpoint.join_ext
#print axioms ConcreteForest.RandomColumn.Endpoint.pass_then
#print axioms ConcreteForest.RandomColumn.Endpoint.rightAt_strict
#print axioms ConcreteForest.RandomColumn.Endpoint.leftAt_strict
#print axioms ConcreteForest.RandomColumn.Endpoint.pass_id
#print axioms ConcreteForest.RandomColumn.Diagram.Good.upper
#print axioms ConcreteForest.RandomColumn.Diagram.Good.cross
#print axioms ConcreteForest.RandomColumn.DiagramMap.leg
#print axioms ConcreteForest.RandomColumn.Diagram.Good.random
#print axioms ConcreteForest.RandomColumn.DiagramBase.leg
#print axioms ConcreteForest.RandomColumn.Endpoint.pass_three
#print axioms ConcreteForest.RandomColumn.DiagramBase.factor_of_strict
#print axioms ConcreteForest.RandomColumn.DiagramBase.product_good
#print axioms ConcreteForest.RandomColumn.DiagramBase.right_end
#print axioms ConcreteForest.RandomColumn.DiagramBase.right_strict
#print axioms ConcreteForest.RandomColumn.Routes.First.seen
#print axioms ConcreteForest.RandomColumn.Diagram.first_enter
#print axioms ConcreteForest.RandomColumn.Diagram.first_end
#print axioms ConcreteForest.RandomColumn.CutMark.copy_end
#print axioms ConcreteForest.RandomColumn.Diagram.copy_factor
#print axioms ConcreteForest.RandomColumn.Diagram.copy_strict
#print axioms ConcreteForest.RandomColumn.Diagram.copy_size
#print axioms ConcreteForest.RandomColumn.Diagram.Good.pull
#print axioms ConcreteForest.RandomColumn.Diagram.stack_good
#print axioms ConcreteForest.RandomColumn.DiagramBase.stack_strict
#print axioms ConcreteForest.RandomColumn.DiagramBase.change_strict
#print axioms ConcreteForest.RandomColumn.DiagramMap.Fixes.path
#print axioms ConcreteForest.RandomColumn.DiagramBase.combined_good
#print axioms ConcreteForest.RandomColumn.DiagramBase.common_strict
#print axioms ConcreteForest.RandomColumn.DiagramBase.first_fixes
#print axioms ConcreteForest.RandomColumn.DiagramBase.second_fixes
#print axioms ConcreteForest.RandomColumn.DiagramBase.first_extends
#print axioms ConcreteForest.RandomColumn.DiagramBase.second_extends
#print axioms ConcreteForest.RandomColumn.DiagramBase.agree
#print axioms ConcreteForest.RandomColumn.DiagramBase.product_fixes
#print axioms ConcreteForest.RandomColumn.DiagramBase.product_extends
#print axioms ConcreteForest.RandomColumn.DiagramMap.Fixes.trans
#print axioms ConcreteForest.RandomColumn.DiagramMap.Fixes.change
#print axioms ConcreteForest.RandomColumn.DiagramMap.Extends.trans
#print axioms ConcreteForest.RandomColumn.Diagram.copy_fixes
#print axioms ConcreteForest.RandomColumn.Diagram.copy_extends
#print axioms ConcreteForest.RandomColumn.Diagram.twins_agree
#print axioms ConcreteForest.RandomColumn.equalReal_pre
#print axioms ConcreteForest.RandomColumn.Diagram.twin_diff
#print axioms ConcreteForest.RandomColumn.Diagram.twin_sample
#print axioms ConcreteForest.RandomColumn.Diagram.raise_good
#print axioms ConcreteForest.RandomColumn.DiagramBase.raise_strict
#print axioms ConcreteForest.RandomColumn.Diagram.shrink_good
#print axioms ConcreteForest.RandomColumn.CutMark.wrap_good
#print axioms ConcreteForest.RandomColumn.CutMark.before_strict
#print axioms ConcreteForest.RandomColumn.Diagram.child_end
#print axioms ConcreteForest.RandomColumn.Diagram.child_good
#print axioms ConcreteForest.RandomColumn.Diagram.child_strict
#print axioms ConcreteForest.RandomColumn.DiagramMap.child_end
#print axioms ConcreteForest.RandomColumn.identity_mass
#print axioms ConcreteForest.RandomColumn.Endpoint.ids
#print axioms ConcreteForest.RandomColumn.Diagram.empty_good
#print axioms ConcreteForest.RandomColumn.CutMark.empty_strict
#print axioms ConcreteForest.RandomColumn.CutMark.single_good
#print axioms ConcreteForest.RandomColumn.Diagram.append_good
#print axioms ConcreteForest.RandomColumn.DiagramBase.plant_low
#print axioms ConcreteForest.RandomColumn.DiagramBase.plant_small
#print axioms ConcreteForest.RandomColumn.DiagramBase.crown_strict
#print axioms ConcreteForest.RandomColumn.DiagramBase.nest_eq
#print axioms ConcreteForest.RandomColumn.DiagramBase.nest_strict
#print axioms ConcreteForest.RandomColumn.DiagramBase.nest_good
#print axioms ConcreteForest.RandomColumn.DiagramBase.nest_copy
#print axioms ConcreteForest.RandomColumn.DiagramBase.nest_fixes
#print axioms ConcreteForest.RandomColumn.DiagramBase.nest_extends
#print axioms ConcreteForest.RandomColumn.DiagramBase.planted_good
#print axioms ConcreteForest.RandomColumn.DiagramBase.planted_strict
#print axioms ConcreteForest.RandomColumn.Diagram.sprout_extends
#print axioms ConcreteForest.RandomColumn.Diagram.sprout_fixes
#print axioms ConcreteForest.RandomColumn.Diagram.sprout_read
#print axioms ConcreteForest.RandomColumn.Diagram.bud_sample
#print axioms ConcreteForest.RandomColumn.DiagramBase.bridge_end
#print axioms ConcreteForest.RandomColumn.DiagramBase.bridge_a
#print axioms ConcreteForest.RandomColumn.DiagramBase.bridge_strict
#print axioms ConcreteForest.RandomColumn.DiagramBase.bridge_over
#print axioms ConcreteForest.RandomColumn.DiagramMap.OverBase.trans
#print axioms ConcreteForest.RandomColumn.DiagramMap.OverBase.strict
#print axioms ConcreteForest.RandomColumn.DiagramBase.random_end
#print axioms ConcreteForest.RandomColumn.DiagramBase.random_over
#print axioms ConcreteForest.RandomColumn.Diagram.random_extends
#print axioms ConcreteForest.RandomColumn.Endpoint.factor_above
#print axioms ConcreteForest.RandomColumn.DiagramBase.factor_above
#print axioms ConcreteForest.RandomColumn.CutMark.activated_low
#print axioms ConcreteForest.RandomColumn.CutMark.activated_y
#print axioms ConcreteForest.RandomColumn.CutMark.tail_factor
#print axioms ConcreteForest.RandomColumn.CutMark.tail_good
#print axioms ConcreteForest.RandomColumn.CutMark.tail_extends
#print axioms ConcreteForest.RandomColumn.CutMark.tail_over
#print axioms ConcreteForest.RandomColumn.CutMark.tail_strict
#print axioms ConcreteForest.RandomColumn.CutMark.tail_old
#print axioms ConcreteForest.RandomColumn.CutMark.tail_link
#print axioms ConcreteForest.RandomColumn.CutMark.tail_inserted
#print axioms ConcreteForest.RandomColumn.Diagram.repack_good
#print axioms ConcreteForest.RandomColumn.Diagram.retained_turn
#print axioms ConcreteForest.RandomColumn.Diagram.retained_strict
#print axioms ConcreteForest.RandomColumn.Diagram.retained_good
#print axioms ConcreteForest.RandomColumn.Diagram.retained_extends
#print axioms ConcreteForest.RandomColumn.Diagram.insert_strict
#print axioms ConcreteForest.RandomColumn.Diagram.after_end
#print axioms ConcreteForest.RandomColumn.Diagram.after_strict
#print axioms ConcreteForest.RandomColumn.Diagram.front_good
#print axioms ConcreteForest.RandomColumn.Diagram.rest_good
#print axioms ConcreteForest.RandomColumn.Diagram.beyond_strict
#print axioms ConcreteForest.RandomColumn.Diagram.raised_good
#print axioms ConcreteForest.RandomColumn.Diagram.middle_strict
#print axioms ConcreteForest.RandomColumn.Diagram.insert_good
#print axioms ConcreteForest.RandomColumn.Diagram.insertChild_extends
#print axioms ConcreteForest.RandomColumn.Diagram.insertChild_image
#print axioms ConcreteForest.RandomColumn.Diagram.insertChild_fixes
#print axioms ConcreteForest.RandomColumn.Diagram.insertOld_extends
#print axioms ConcreteForest.RandomColumn.Diagram.insertOld_image
#print axioms ConcreteForest.RandomColumn.DiagramMap.fixes_first
#print axioms ConcreteForest.RandomColumn.Routes.wrap_first
#print axioms ConcreteForest.RandomColumn.Diagram.insertOld_fixes
#print axioms ConcreteForest.RandomColumn.Diagram.insert_agree
#print axioms ConcreteForest.RandomColumn.Diagram.gap_main
#print axioms ConcreteForest.RandomColumn.Diagram.gap_good
#print axioms ConcreteForest.RandomColumn.Diagram.gap_top
#print axioms ConcreteForest.RandomColumn.Diagram.gap_end
#print axioms ConcreteForest.RandomColumn.Diagram.safe_stack
#print axioms ConcreteForest.RandomColumn.Diagram.Safe.of_map
#print axioms ConcreteForest.RandomColumn.Diagram.Safe.merge
#print axioms ConcreteForest.RandomColumn.Diagram.later_good
#print axioms ConcreteForest.RandomColumn.Diagram.replace_good
#print axioms ConcreteForest.RandomColumn.Diagram.whole_agree
#print axioms ConcreteForest.RandomColumn.Diagram.complete_good
#print axioms ConcreteForest.RandomColumn.Endpoint.transfer
#print axioms ConcreteForest.RandomColumn.Diagram.replace_main
#print axioms ConcreteForest.RandomColumn.Diagram.replace_end
#print axioms ConcreteForest.RandomColumn.DiagramMap.replace_agrees
#print axioms ConcreteForest.RandomColumn.Diagram.wholeOld_image
#print axioms ConcreteForest.RandomColumn.Diagram.wholeChild_image
#print axioms ConcreteForest.RandomColumn.Diagram.test_reading
#print axioms ConcreteForest.RandomColumn.Diagram.hit
#print axioms ConcreteForest.RandomColumn.DenseCone.eq_old
#print axioms ConcreteForest.RandomColumn.DenseCone.tail
#print axioms ConcreteForest.RandomColumn.DenseCone.to_end
#print axioms ConcreteForest.RandomColumn.DenseCone.forward
#print axioms ConcreteForest.RandomColumn.DenseCone.reverse
#print axioms ConcreteForest.RandomColumn.DenseCone.ext
#print axioms ConcreteForest.RandomColumn.ChainMap.across_apply
#print axioms ConcreteForest.RandomColumn.ChainMap.across_project
#print axioms ConcreteForest.RandomColumn.ChainMap.across_path
#print axioms ConcreteForest.RandomColumn.BooleanChain.tail_cont
#print axioms ConcreteForest.RandomColumn.BooleanChain.tail_ext
#print axioms ConcreteForest.RandomColumn.Schedule.eventual_ext
#print axioms ConcreteForest.RandomColumn.Diagram.project_leg
#print axioms ConcreteForest.RandomColumn.DiagramMap.leg_project
#print axioms ConcreteForest.RandomColumn.Growing.top_old
#print axioms ConcreteForest.RandomColumn.Growing.path_old
#print axioms ConcreteForest.RandomColumn.Growing.leg_old
#print axioms ConcreteForest.RandomColumn.Growing.new_self
#print axioms ConcreteForest.RandomColumn.Endpoint.rows
#print axioms ConcreteForest.RandomColumn.Growing.new_top_eq
#print axioms ConcreteForest.RandomColumn.Growing.new_path_eq
#print axioms ConcreteForest.RandomColumn.Growing.top_respects
#print axioms ConcreteForest.RandomColumn.Growing.path_respects
#print axioms ConcreteForest.RandomColumn.Growing.top_square
#print axioms ConcreteForest.RandomColumn.Growing.path_square
#print axioms ConcreteForest.RandomColumn.Growing.absolute_top
#print axioms ConcreteForest.RandomColumn.Growing.absolute_end
#print axioms ConcreteForest.RandomColumn.Growing.charged_end
#print axioms ConcreteForest.RandomColumn.Growing.good_limit
#print axioms ConcreteForest.RandomColumn.DiagramMap.eq_of
#print axioms ConcreteForest.RandomColumn.CutMap.eq_of
#print axioms ConcreteForest.RandomColumn.Growing.into_step
#print axioms ConcreteForest.RandomColumn.Growing.dense_top
#print axioms ConcreteForest.RandomColumn.Growing.dense_y
#print axioms ConcreteForest.RandomColumn.Growing.dense_x
#print axioms ConcreteForest.RandomColumn.Growing.dense_pos
#print axioms ConcreteForest.RandomColumn.Growing.dense_u
#print axioms ConcreteForest.RandomColumn.Diagram.Good.along
#print axioms ConcreteForest.RandomColumn.RouteMap.ext
#print axioms ConcreteForest.RandomColumn.Diagram.ext
#print axioms ConcreteForest.RandomColumn.DiagramMap.exists_out
#print axioms ConcreteForest.RandomColumn.DiagramMap.from_eq
#print axioms ConcreteForest.RandomColumn.DiagramMap.then_along
#print axioms ConcreteForest.RandomColumn.Diagram.stack_along
#print axioms ConcreteForest.RandomColumn.Diagram.stack_sub
#print axioms ConcreteForest.RandomColumn.DiagramBase.along_strict
#print axioms ConcreteForest.RandomColumn.DiagramMap.along_extends
#print axioms ConcreteForest.RandomColumn.Diagram.Placed.trans
#print axioms ConcreteForest.RandomColumn.Diagram.Placed.self
#print axioms ConcreteForest.RandomColumn.Diagram.Placed.along
#print axioms ConcreteForest.RandomColumn.Diagram.Placed.equal
#print axioms ConcreteForest.RandomColumn.Diagram.Placed.pull
#print axioms ConcreteForest.RandomColumn.Diagram.Placed.arrow
#print axioms ConcreteForest.RandomColumn.Diagram.Placed.prepend
#print axioms ConcreteForest.RandomColumn.Diagram.place_old
#print axioms ConcreteForest.RandomColumn.Diagram.place_child
#print axioms ConcreteForest.RandomColumn.Routes.index_meet
#print axioms ConcreteForest.RandomColumn.Diagram.first_id
#print axioms ConcreteForest.RandomColumn.Diagram.after_gap_good
#print axioms ConcreteForest.RandomColumn.Diagram.copied_good
#print axioms ConcreteForest.RandomColumn.Diagram.twins_good
#print axioms ConcreteForest.RandomColumn.Diagram.twin_first
#print axioms ConcreteForest.RandomColumn.Diagram.twin_second
#print axioms ConcreteForest.RandomColumn.Diagram.place_left
#print axioms ConcreteForest.RandomColumn.Diagram.place_right
#print axioms ConcreteForest.RandomColumn.Diagram.birth_good
#print axioms ConcreteForest.RandomColumn.Diagram.birth_image
#print axioms ConcreteForest.RandomColumn.Diagram.template_prefix
#print axioms ConcreteForest.RandomColumn.Diagram.template_child
#print axioms ConcreteForest.RandomColumn.Diagram.template_read
#print axioms ConcreteForest.RandomColumn.Diagram.template_good
#print axioms ConcreteForest.RandomColumn.Diagram.recovered_read
#print axioms ConcreteForest.RandomColumn.Diagram.arrives
#print axioms ConcreteForest.RandomColumn.Diagram.arrival_x
#print axioms ConcreteForest.RandomColumn.Diagram.arrival_hit
#print axioms ConcreteForest.RandomColumn.DiagramBase.start_low
#print axioms ConcreteForest.RandomColumn.DiagramMap.below
#print axioms ConcreteForest.RandomColumn.Diagram.Placed.low
#print axioms ConcreteForest.RandomColumn.Diagram.Low.mono
#print axioms ConcreteForest.RandomColumn.Diagram.Low.above
#print axioms ConcreteForest.RandomColumn.Diagram.stack_low
#print axioms ConcreteForest.RandomColumn.Diagram.keep_low
#print axioms ConcreteForest.RandomColumn.Diagram.twins_common
#print axioms ConcreteForest.RandomColumn.Diagram.twins_below
#print axioms ConcreteForest.RandomColumn.Diagram.insert_before
#print axioms ConcreteForest.RandomColumn.Diagram.insert_after
#print axioms ConcreteForest.RandomColumn.Diagram.read_common
#print axioms ConcreteForest.RandomColumn.CutMap.meet
#print axioms ConcreteForest.RandomColumn.Diagram.arrival_agreement
#print axioms ConcreteForest.RandomColumn.TagBook.Maps.ident
#print axioms ConcreteForest.RandomColumn.TagBook.Maps.up
#print axioms ConcreteForest.RandomColumn.TagBook.Maps.trans
#print axioms ConcreteForest.RandomColumn.TagBook.Maps.unique
#print axioms ConcreteForest.RandomColumn.TagBook.Sound.up
#print axioms ConcreteForest.RandomColumn.TagBook.Sound.along
#print axioms ConcreteForest.RandomColumn.TagBook.Sound.factor
#print axioms ConcreteForest.RandomColumn.TagBook.Maps.through
#print axioms ConcreteForest.RandomColumn.small_union
#print axioms ConcreteForest.RandomColumn.small_iUnion
#print axioms ConcreteForest.RandomColumn.TagBook.merge_left
#print axioms ConcreteForest.RandomColumn.TagBook.merge_right
#print axioms ConcreteForest.RandomColumn.TagBook.Sound.merge
#print axioms ConcreteForest.RandomColumn.TagBook.Sound.fill
#print axioms ConcreteForest.RandomColumn.Growing.Tags.agree
#print axioms ConcreteForest.RandomColumn.Growing.Tags.limit
#print axioms ConcreteForest.RandomColumn.Growing.tag_supply
#print axioms ConcreteForest.RandomColumn.TagBook.pair
#print axioms ConcreteForest.RandomColumn.small_sum
#print axioms ConcreteForest.RandomColumn.Diagram.twin_tags
#print axioms ConcreteForest.RandomColumn.Diagram.insertion_tags
#print axioms ConcreteForest.RandomColumn.small_option
#print axioms ConcreteForest.RandomColumn.Diagram.gap_low
#print axioms ConcreteForest.RandomColumn.Diagram.birth_tags
#print axioms ConcreteForest.RandomColumn.Diagram.keep_original
#print axioms ConcreteForest.RandomColumn.Diagram.add_list_tags
#print axioms ConcreteForest.RandomColumn.bound_small
#print axioms ConcreteForest.RandomColumn.room_of_cof
#print axioms ConcreteForest.RandomColumn.TagBook.fresh_mark
#print axioms ConcreteForest.RandomColumn.label_size
#print axioms ConcreteForest.RandomColumn.MarkSupport.node_size
#print axioms ConcreteForest.RandomColumn.MarkSupport.sub
#print axioms ConcreteForest.RandomColumn.MarkSupport.main
#print axioms ConcreteForest.RandomColumn.MarkSupport.heads
#print axioms ConcreteForest.RandomColumn.MarkSupport.first
#print axioms ConcreteForest.RandomColumn.PrepArrow.unique_top
#print axioms ConcreteForest.RandomColumn.Prep.sites
#print axioms ConcreteForest.RandomColumn.Prep.tags_up
#print axioms ConcreteForest.RandomColumn.Prep.up_self
#print axioms ConcreteForest.RandomColumn.Prep.up_trans
#print axioms ConcreteForest.RandomColumn.Prep.extends_of_placed
#print axioms ConcreteForest.RandomColumn.Prep.supply
#print axioms ConcreteForest.RandomColumn.Prep.exists_initial
#print axioms ConcreteForest.RandomColumn.Prep.extend_same
#print axioms ConcreteForest.RandomColumn.PrepArrow.ext
#print axioms ConcreteForest.RandomColumn.PrepArrow.assoc
#print axioms ConcreteForest.RandomColumn.PrepArrow.left_id
#print axioms ConcreteForest.RandomColumn.PrepArrow.right_id
#print axioms ConcreteForest.RandomColumn.PrepChain.sub
#print axioms ConcreteForest.RandomColumn.Exhausts.pre
#print axioms ConcreteForest.RandomColumn.Schedule.lower_limit
#print axioms ConcreteForest.RandomColumn.PrepChain.regular
#print axioms ConcreteForest.RandomColumn.PrepChain.coherent_tags
#print axioms ConcreteForest.RandomColumn.PrepChain.final_book
#print axioms ConcreteForest.RandomColumn.PrepChain.cone
#print axioms ConcreteForest.RandomColumn.Incoming.ext_arrow
#print axioms ConcreteForest.RandomColumn.HistoryStage.next_link
#print axioms ConcreteForest.RandomColumn.HistoryStage.push_next
#print axioms ConcreteForest.RandomColumn.History.arrows
#print axioms ConcreteForest.RandomColumn.History.get
#print axioms ConcreteForest.RandomColumn.History.middle
#print axioms ConcreteForest.RandomColumn.History.continuous
#print axioms ConcreteForest.RandomColumn.History.smooth_cap
#print axioms ConcreteForest.RandomColumn.History.link_cap
#print axioms ConcreteForest.RandomColumn.History.extend_limit
#print axioms ConcreteForest.RandomColumn.History.extend
#print axioms ConcreteForest.RandomColumn.History.thread
#print axioms ConcreteForest.RandomColumn.HistoryStage.Link.le
#print axioms ConcreteForest.RandomColumn.Prep.play
#print axioms ConcreteForest.RandomColumn.Prep.meet
#print axioms ConcreteForest.RandomColumn.Charged.no_intervals
#print axioms ConcreteForest.RandomColumn.Prep.up_apply
#print axioms ConcreteForest.RandomColumn.Endpoint.strict_map
#print axioms ConcreteForest.RandomColumn.Prep.stabilize_at
#print axioms ConcreteForest.RandomColumn.Prep.stabilize
#print axioms ConcreteForest.RandomColumn.Prep.decides
#print axioms ConcreteForest.RandomColumn.Prep.ne_bot
#print axioms ConcreteForest.RandomColumn.Joint.nonempty
#print axioms ConcreteForest.RandomColumn.Joint.below
#print axioms ConcreteForest.RandomColumn.Joint.same
#print axioms ConcreteForest.RandomColumn.Endpoint.pos_map
#print axioms ConcreteForest.RandomColumn.Joint.lift_le
#print axioms ConcreteForest.RandomColumn.Prep.cell_pos
#print axioms ConcreteForest.RandomColumn.Prep.cell_bot
#print axioms ConcreteForest.RandomColumn.Prep.cell_top
#print axioms ConcreteForest.RandomColumn.Prep.cell_zero
#print axioms ConcreteForest.RandomColumn.Prep.cell_le
#print axioms ConcreteForest.RandomColumn.Prep.cell_mono
#print axioms ConcreteForest.RandomColumn.Prep.cell_zone
#print axioms ConcreteForest.RandomColumn.Prep.zone_mono
#print axioms ConcreteForest.RandomColumn.Joint.cell_val
#print axioms ConcreteForest.RandomColumn.Joint.shared
#print axioms ConcreteForest.RandomColumn.Joint.inf_le
#print axioms ConcreteForest.RandomColumn.Prep.cell_step_inf
#print axioms ConcreteForest.RandomColumn.Prep.cell_inf
#print axioms ConcreteForest.RandomColumn.Prep.cell_step
#print axioms ConcreteForest.RandomColumn.Prep.cell_le_iff
#print axioms ConcreteForest.RandomColumn.Prep.cell_inj
#print axioms ConcreteForest.RandomColumn.Prep.cell_iSup
#print axioms ConcreteForest.RandomColumn.Prep.inside_le
#print axioms ConcreteForest.RandomColumn.Prep.le_inside
#print axioms ConcreteForest.RandomColumn.Prep.inside_mono
#print axioms ConcreteForest.RandomColumn.Prep.read_of_stable
#print axioms ConcreteForest.RandomColumn.Prep.read_dense
#print axioms ConcreteForest.RandomColumn.Prep.Read.up
#print axioms ConcreteForest.RandomColumn.Prep.read_many
#print axioms ConcreteForest.RandomColumn.Prep.cell_sup
#print axioms ConcreteForest.RandomColumn.Prep.cell_compl
#print axioms ConcreteForest.RandomColumn.Prep.Read.unique
#print axioms ConcreteForest.RandomColumn.Prep.read_cell
#print axioms ConcreteForest.RandomColumn.Prep.read_top
#print axioms ConcreteForest.RandomColumn.Prep.read_bot
#print axioms ConcreteForest.RandomColumn.Prep.Read.inf
#print axioms ConcreteForest.RandomColumn.Prep.Read.sup
#print axioms ConcreteForest.RandomColumn.Prep.Read.compl
#print axioms ConcreteForest.RandomColumn.Prep.read_iSup
#print axioms ConcreteForest.RandomColumn.Prep.read_iInf
#print axioms ConcreteForest.RandomColumn.Prep.Read.mono
#print axioms ConcreteForest.RandomColumn.Prep.Read.nonzero
#print axioms ConcreteForest.RandomColumn.Prep.read_countable
#print axioms ConcreteForest.RandomColumn.Prep.read_same
#print axioms ConcreteForest.RandomColumn.Prep.read_tree
#print axioms ConcreteForest.RandomColumn.Prep.read_inTree
#print axioms ConcreteForest.RandomColumn.Prep.Read.view
#print axioms ConcreteForest.RandomColumn.Prep.view_bits
#print axioms ConcreteForest.RandomColumn.Prep.read_of_view
#print axioms ConcreteForest.RandomColumn.Prep.read_inWindow
#print axioms ConcreteForest.RandomColumn.Prep.ReadHull.up
#print axioms ConcreteForest.RandomColumn.Prep.ReadHull.member
#print axioms ConcreteForest.RandomColumn.Prep.read_hull
#print axioms ConcreteForest.RandomColumn.Prep.read_hulls
#print axioms ConcreteForest.RandomColumn.Prep.read_biSup
#print axioms ConcreteForest.RandomColumn.Prep.ReadDigits.up
#print axioms ConcreteForest.RandomColumn.Prep.ReadDigits.member
#print axioms ConcreteForest.RandomColumn.Prep.put_digits
#print axioms ConcreteForest.RandomColumn.le_sameBits
#print axioms ConcreteForest.RandomColumn.sameBits_refl
#print axioms ConcreteForest.RandomColumn.sameBits_map
#print axioms ConcreteForest.RandomColumn.sameBits_equalReal
#print axioms ConcreteForest.RandomColumn.pointName_agree
#print axioms ConcreteForest.RandomColumn.inWindow_agree
#print axioms ConcreteForest.RandomColumn.inNull_agree
#print axioms ConcreteForest.RandomColumn.NullHull.belongs_agree
#print axioms ConcreteForest.RandomColumn.combineBits_yes
#print axioms ConcreteForest.RandomColumn.combineBits_no
#print axioms ConcreteForest.RandomColumn.combineBits_map
#print axioms ConcreteForest.RandomColumn.Digits.bin_pair
#print axioms ConcreteForest.RandomColumn.Digits.bin_map
#print axioms ConcreteForest.RandomColumn.Digits.above_sep
#print axioms ConcreteForest.RandomColumn.Digits.fresh
#print axioms ConcreteForest.RandomColumn.pull_agree
#print axioms ConcreteForest.RandomColumn.Digits.pushed_fresh
#print axioms ConcreteForest.RandomColumn.CutMark.rule
#print axioms ConcreteForest.RandomColumn.cut_separation
#print axioms ConcreteForest.RandomColumn.CutMap.atTop
#print axioms ConcreteForest.RandomColumn.CutMap.testAt
#print axioms ConcreteForest.RandomColumn.CutMap.escape
#print axioms ConcreteForest.RandomColumn.restrict_bits
#print axioms ConcreteForest.RandomColumn.CutMark.padded_fresh
#print axioms ConcreteForest.RandomColumn.CutMap.padded
#print axioms ConcreteForest.RandomColumn.Diagram.escape_fresh
#print axioms ConcreteForest.RandomColumn.Diagram.Fresh.twins
#print axioms ConcreteForest.RandomColumn.Diagram.Fresh.sampler
#print axioms ConcreteForest.RandomColumn.Diagram.escape_sampler
#print axioms ConcreteForest.RandomColumn.RealFamily.agree
#print axioms ConcreteForest.RandomColumn.RealFamily.maximum
#print axioms ConcreteForest.RandomColumn.RealFamily.Evades.witness
#print axioms ConcreteForest.RandomColumn.Prep.Read.recover
#print axioms ConcreteForest.RandomColumn.Prep.member_of_read
#print axioms ConcreteForest.RandomColumn.Prep.Member.replace
#print axioms ConcreteForest.RandomColumn.Prep.Member.up
#print axioms ConcreteForest.RandomColumn.Prep.Read.disjoint
#print axioms ConcreteForest.RandomColumn.Prep.listed_up
#print axioms ConcreteForest.RandomColumn.Prep.digits_up
#print axioms ConcreteForest.RandomColumn.Prep.get_escape
#print axioms ConcreteForest.RandomColumn.Charged.subjoin
#print axioms ConcreteForest.RandomColumn.Prep.Member.select
#print axioms ConcreteForest.RandomColumn.CutMark.New.up
#print axioms ConcreteForest.RandomColumn.Diagram.fresh_of_new
#print axioms ConcreteForest.RandomColumn.Prep.fresh_member
#print axioms ConcreteForest.RandomColumn.Ink.read_order
#print axioms ConcreteForest.RandomColumn.Ink.find
#print axioms ConcreteForest.RandomColumn.Ink.onto
#print axioms ConcreteForest.RandomColumn.Ink.same
#print axioms ConcreteForest.RandomColumn.Ink.square
#print axioms ConcreteForest.RandomColumn.Ink.value
#print axioms ConcreteForest.RandomColumn.Ink.stone_mem
#print axioms ConcreteForest.RandomColumn.Ink.pull
#print axioms ConcreteForest.RandomColumn.Ink.coherent
#print axioms ConcreteForest.RandomColumn.Ink.Agrees.random
#print axioms ConcreteForest.RandomColumn.Endpoint.reflect
#print axioms ConcreteForest.RandomColumn.Endpoint.iso_project
#print axioms ConcreteForest.RandomColumn.Endpoint.isomorphic
#print axioms ConcreteForest.RandomColumn.Endpoint.iso_absolute
#print axioms ConcreteForest.RandomColumn.MarkInk.xeq
#print axioms ConcreteForest.RandomColumn.MarkInk.yeq
#print axioms ConcreteForest.RandomColumn.MarkInk.aeq
#print axioms ConcreteForest.RandomColumn.MarkInk.zeq
#print axioms ConcreteForest.RandomColumn.MarkInk.preserve
#print axioms ConcreteForest.RandomColumn.DiagramInk.outer_eq
#print axioms ConcreteForest.RandomColumn.DiagramInk.mark_eq
#print axioms ConcreteForest.RandomColumn.DiagramInk.image
#print axioms ConcreteForest.RandomColumn.DiagramInk.surj
#print axioms ConcreteForest.RandomColumn.RouteMap.Plain.trans
#print axioms ConcreteForest.RandomColumn.RouteMap.Plain.eq
#print axioms ConcreteForest.RandomColumn.RouteMap.plain_id
#print axioms ConcreteForest.RandomColumn.RouteMap.plain_pull
#print axioms ConcreteForest.RandomColumn.RouteMap.plain_left
#print axioms ConcreteForest.RandomColumn.RouteMap.plain_right
#print axioms ConcreteForest.RandomColumn.RouteMap.Plain.stack
#print axioms ConcreteForest.RandomColumn.RouteIso.plain
#print axioms ConcreteForest.RandomColumn.RouteIso.cancel
#print axioms ConcreteForest.RandomColumn.RouteIso.cancel'
#print axioms ConcreteForest.RandomColumn.RouteIso.surj
#print axioms ConcreteForest.RandomColumn.RouteIso.roll
#print axioms ConcreteForest.RandomColumn.RouteIso.lift
#print axioms ConcreteForest.RandomColumn.MarkSupport.Before.lt
#print axioms ConcreteForest.RandomColumn.MarkSupport.Before.ne
#print axioms ConcreteForest.RandomColumn.MarkSupport.Before.pair
#print axioms ConcreteForest.RandomColumn.MarkSupport.split
#print axioms ConcreteForest.RandomColumn.MarkSupport.Pair.left
#print axioms ConcreteForest.RandomColumn.MarkSupport.Pair.right
#print axioms ConcreteForest.RandomColumn.MarkSupport.Pair.bij
#print axioms ConcreteForest.RandomColumn.Address.injective
#print axioms ConcreteForest.RandomColumn.Address.cover
#print axioms ConcreteForest.RandomColumn.Address.lt_of_before
#print axioms ConcreteForest.RandomColumn.Address.before_of_lt
#print axioms ConcreteForest.RandomColumn.Address.stack_mark
#print axioms ConcreteForest.RandomColumn.Address.stack_loc
#print axioms ConcreteForest.RandomColumn.Address.Matches.trans
#print axioms ConcreteForest.RandomColumn.Address.Matches.sub
#print axioms ConcreteForest.RandomColumn.Address.Matches.map
#print axioms ConcreteForest.RandomColumn.Address.Matches.pull
#print axioms ConcreteForest.RandomColumn.Address.sound
#print axioms ConcreteForest.RandomColumn.Address.restored
#print axioms ConcreteForest.RandomColumn.Address.into
#print axioms ConcreteForest.RandomColumn.Prep.proper
#print axioms ConcreteForest.RandomColumn.Address.extension
#print axioms ConcreteForest.RandomColumn.Address.unpack
#print axioms ConcreteForest.RandomColumn.Address.inherited
#print axioms ConcreteForest.RandomColumn.Address.matched_left
#print axioms ConcreteForest.RandomColumn.Address.matched_right
#print axioms ConcreteForest.RandomColumn.MarkSupport.promise
#print axioms ConcreteForest.RandomColumn.MarkSupport.layout
#print axioms ConcreteForest.RandomColumn.Layout.slot_size
#print axioms ConcreteForest.RandomColumn.Layout.single_bij
#print axioms ConcreteForest.RandomColumn.Layout.only_seen
#print axioms ConcreteForest.RandomColumn.Layout.only_prior
#print axioms ConcreteForest.RandomColumn.Layout.single_loc
#print axioms ConcreteForest.RandomColumn.Address.installed_list
#print axioms ConcreteForest.RandomColumn.Prep.high_list
#print axioms ConcreteForest.RandomColumn.Prep.unbounded_witness
#print axioms ConcreteForest.RandomColumn.EscapeAt.read
#print axioms ConcreteForest.RandomColumn.EscapeAt.positive
#print axioms ConcreteForest.RandomColumn.CutMark.New.relist
#print axioms ConcreteForest.RandomColumn.RouteIso.pull_new
#print axioms ConcreteForest.RandomColumn.Address.join_mark
#print axioms ConcreteForest.RandomColumn.Address.join_loc
#print axioms ConcreteForest.RandomColumn.Address.join_sound
#print axioms ConcreteForest.RandomColumn.Address.index_map
#print axioms ConcreteForest.RandomColumn.WideOrder.large
#print axioms ConcreteForest.RandomColumn.WideOrder.uncountable
#print axioms ConcreteForest.RandomColumn.WideOrder.press
#print axioms ConcreteForest.RandomColumn.WideOrder.choose
#print axioms ConcreteForest.RandomColumn.WideOrder.limit
#print axioms ConcreteForest.RandomColumn.wide_successor
#print axioms ConcreteForest.RandomColumn.wide_window
#print axioms ConcreteForest.RandomColumn.bounded_prod
#print axioms ConcreteForest.RandomColumn.bounded_option
#print axioms ConcreteForest.RandomColumn.parts_size
#print axioms ConcreteForest.RandomColumn.Prep.used_small
#print axioms ConcreteForest.RandomColumn.Prep.used_site
#print axioms ConcreteForest.RandomColumn.Prep.used_mono
#print axioms ConcreteForest.RandomColumn.Prep.Pressed.tag
#print axioms ConcreteForest.RandomColumn.Prep.Pressed.site
#print axioms ConcreteForest.RandomColumn.Prep.Pressed.root
#print axioms ConcreteForest.RandomColumn.WideOrder.root
#print axioms ConcreteForest.RandomColumn.template_big
#print axioms ConcreteForest.RandomColumn.enough_tables
#print axioms ConcreteForest.RandomColumn.index_wide
#print axioms ConcreteForest.RandomColumn.WideOrder.uniform
#print axioms ConcreteForest.RandomColumn.MarkSupport.ext
#print axioms ConcreteForest.RandomColumn.Exhibit.pair
#print axioms ConcreteForest.RandomColumn.Exhibit.good
#print axioms ConcreteForest.RandomColumn.Exhibit.sound
#print axioms ConcreteForest.RandomColumn.Exhibit.low
#print axioms ConcreteForest.RandomColumn.Exhibit.high
#print axioms ConcreteForest.RandomColumn.Exhibit.shared
#print axioms ConcreteForest.RandomColumn.Exhibit.private_tag
#print axioms ConcreteForest.RandomColumn.Exhibit.first
#print axioms ConcreteForest.RandomColumn.Exhibit.fresh
#print axioms ConcreteForest.RandomColumn.Prep.tag_index
#print axioms ConcreteForest.RandomColumn.WideOrder.cohort
#print axioms ConcreteForest.RandomColumn.Cohort.choose
#print axioms ConcreteForest.RandomColumn.Exhibit.link_point
#print axioms ConcreteForest.RandomColumn.Exhibit.link_tag
#print axioms ConcreteForest.RandomColumn.Exhibit.link_part
#print axioms ConcreteForest.RandomColumn.Exhibit.link_sound
#print axioms ConcreteForest.RandomColumn.Exhibit.original
#print axioms ConcreteForest.RandomColumn.Exhibit.root_birth
#print axioms ConcreteForest.RandomColumn.Layout.sampler_loc
#print axioms ConcreteForest.RandomColumn.Cohort.before
#print axioms ConcreteForest.RandomColumn.Cohort.site_loc
#print axioms ConcreteForest.RandomColumn.Cohort.seed
#print axioms ConcreteForest.RandomColumn.SamplerStage.extends
#print axioms ConcreteForest.RandomColumn.SamplerStage.inherited
#print axioms ConcreteForest.RandomColumn.SamplerStage.present
#print axioms ConcreteForest.RandomColumn.SamplerStage.prefix_sub
#print axioms ConcreteForest.RandomColumn.SamplerStage.remainder
#print axioms ConcreteForest.RandomColumn.SamplerStage.view_good
#print axioms ConcreteForest.RandomColumn.SamplerStage.view_sound
#print axioms ConcreteForest.RandomColumn.SamplerStage.side_loc
#print axioms ConcreteForest.RandomColumn.SamplerStage.front_match
#print axioms ConcreteForest.RandomColumn.SamplerStage.factor
#print axioms ConcreteForest.RandomColumn.SamplerStage.map
#print axioms ConcreteForest.RandomColumn.Cohort.petal
#print axioms ConcreteForest.RandomColumn.Petal.left
#print axioms ConcreteForest.RandomColumn.Petal.right
#print axioms ConcreteForest.RandomColumn.Petal.overlap
#print axioms ConcreteForest.RandomColumn.Petal.new_tag
#print axioms ConcreteForest.RandomColumn.Petal.before_side
#print axioms ConcreteForest.RandomColumn.Petal.after_front
#print axioms ConcreteForest.RandomColumn.Petal.position
#print axioms ConcreteForest.RandomColumn.Address.back_match
#print axioms ConcreteForest.RandomColumn.Petal.retain
#print axioms ConcreteForest.RandomColumn.Petal.receive
#print axioms ConcreteForest.RandomColumn.SamplerStage.retain_map
#print axioms ConcreteForest.RandomColumn.SamplerStage.receive_map
#print axioms ConcreteForest.RandomColumn.Petal.coincide
#print axioms ConcreteForest.RandomColumn.Petal.tags
#print axioms ConcreteForest.RandomColumn.Petal.extensions
#print axioms ConcreteForest.RandomColumn.SamplerStage.copy_bits
#print axioms ConcreteForest.RandomColumn.SamplerStage.top
#print axioms ConcreteForest.RandomColumn.SamplerStage.capture
#print axioms ConcreteForest.RandomColumn.Cohort.captures
#print axioms ConcreteForest.RandomColumn.Prep.read_positive
#print axioms ConcreteForest.RandomColumn.Prep.zones
#print axioms ConcreteForest.RandomColumn.Prep.test_dense
#print axioms ConcreteForest.RandomColumn.WideOrder.capture
#print axioms ConcreteForest.RandomColumn.WindowBound.limsup_up
#print axioms ConcreteForest.RandomColumn.BoundedHull.ext
#print axioms ConcreteForest.RandomColumn.BoundedHull.term
#print axioms ConcreteForest.RandomColumn.BoundedHull.cover_up
#print axioms ConcreteForest.RandomColumn.BoundedHull.cover_dec
#print axioms ConcreteForest.RandomColumn.BoundedHull.birth
#print axioms ConcreteForest.RandomColumn.BoundedHull.use_term
#print axioms ConcreteForest.RandomColumn.BoundedHull.covered
#print axioms ConcreteForest.RandomColumn.bound_birth
#print axioms ConcreteForest.RandomColumn.BoundTests.points
#print axioms ConcreteForest.RandomColumn.BoundTests.random
#print axioms ConcreteForest.RandomColumn.BoundTests.product
#print axioms ConcreteForest.RandomColumn.bound_threads
#print axioms ConcreteForest.RandomColumn.Prep.ReadBound.up
#print axioms ConcreteForest.RandomColumn.Prep.ReadBounded.up
#print axioms ConcreteForest.RandomColumn.Prep.read_bound
#print axioms ConcreteForest.RandomColumn.Prep.read_bounded
#print axioms ConcreteForest.RandomColumn.Prep.read_boundeds
#print axioms ConcreteForest.RandomColumn.Prep.ReadDigits.bounded
#print axioms ConcreteForest.RandomColumn.WindowBound.limsup_agree
#print axioms ConcreteForest.RandomColumn.WindowBound.constant_reads
#print axioms ConcreteForest.RandomColumn.WindowBound.constant_diffuse
#print axioms ConcreteForest.RandomColumn.WindowBound.realize
#print axioms ConcreteForest.RandomColumn.CantorCode.meas_mass
#print axioms ConcreteForest.RandomColumn.CantorCode.comparisons
#print axioms ConcreteForest.RandomColumn.Prep.open_local
#print axioms ConcreteForest.RandomColumn.Prep.residual_local
#print axioms ConcreteForest.RandomColumn.Prep.Read.point
#print axioms ConcreteForest.RandomColumn.Prep.extend_bound
#print axioms ConcreteForest.RandomColumn.budget_sum
#print axioms ConcreteForest.RandomColumn.budget_shift
#print axioms ConcreteForest.RandomColumn.budget_zero_lt
#print axioms ConcreteForest.RandomColumn.budget_half
#print axioms ConcreteForest.RandomColumn.BoundedHull.valid
#print axioms ConcreteForest.RandomColumn.ValidHull.level
#print axioms ConcreteForest.RandomColumn.removed_lt
#print axioms ConcreteForest.RandomColumn.prefix_in_window
#print axioms ConcreteForest.RandomColumn.excluded_push
#print axioms ConcreteForest.RandomColumn.excluded_complement
#print axioms ConcreteForest.RandomColumn.point_on_tree
#print axioms ConcreteForest.RandomColumn.excluded_disjoint
#print axioms ConcreteForest.RandomColumn.RealFamily.NullAt.mono
#print axioms ConcreteForest.RandomColumn.RealFamily.UniversallyNull.mono
#print axioms ConcreteForest.RandomColumn.WindowBound.Reads.up
#print axioms ConcreteForest.RandomColumn.WindowBound.unique
#print axioms ConcreteForest.RandomColumn.CantorCode.excluded_positive
#print axioms ConcreteForest.RandomColumn.Prep.Member.cover
#print axioms ConcreteForest.RandomColumn.Prep.Member.excludes
#print axioms ConcreteForest.RandomColumn.Prep.Captures.no_hulls
#print axioms ConcreteForest.RandomColumn.Prep.Captures.impossible
#print axioms ConcreteForest.RandomColumn.WideOrder.no_escape
#print axioms ConcreteForest.RandomColumn.Digits.mix
#print axioms ConcreteForest.RandomColumn.WindowBound.mix
#print axioms ConcreteForest.RandomColumn.RealFamily.test_or_escape
#print axioms ConcreteForest.RandomColumn.WindowBound.select_eq
#print axioms ConcreteForest.RandomColumn.WindowBound.select_meas
#print axioms ConcreteForest.RandomColumn.WindowBound.select_small
#print axioms ConcreteForest.RandomColumn.WindowBound.hit_read
#print axioms ConcreteForest.RandomColumn.tailWindows_mono
#print axioms ConcreteForest.RandomColumn.tailWindows_meas
#print axioms ConcreteForest.RandomColumn.tailWindows_valid
#print axioms ConcreteForest.RandomColumn.tailWindows_mem
#print axioms ConcreteForest.RandomColumn.WindowBound.limsup_mem
#print axioms ConcreteForest.RandomColumn.WindowBound.limsup_hull
#print axioms ConcreteForest.RandomColumn.RealFamily.null_of_no_escape
#print axioms ConcreteForest.RandomColumn.WideOrder.universal_union
#print axioms ConcreteForest.RandomColumn.WideOrder.universal_union_of_embedding
#print axioms ConcreteForest.RandomColumn.index_universal_union
#print axioms ConcreteForest.RandomColumn.budget_pos
#print axioms ConcreteForest.RandomColumn.positive_window
#print axioms ConcreteForest.RandomColumn.bitRow_cont
#print axioms ConcreteForest.RandomColumn.bitRow_law
#print axioms ConcreteForest.RandomColumn.row_mass
#print axioms ConcreteForest.RandomColumn.row_indep
#print axioms ConcreteForest.RandomColumn.skipRows_mass
#print axioms ConcreteForest.RandomColumn.skip_bound
#print axioms ConcreteForest.RandomColumn.incidence_total
#print axioms ConcreteForest.RandomColumn.charge_incidence
#print axioms ConcreteForest.RandomColumn.charge_rare
#print axioms ConcreteForest.RandomColumn.NullHull.remainder_closed
#print axioms ConcreteForest.RandomColumn.NullHull.remainder_graph
#print axioms ConcreteForest.RandomColumn.NullHull.mass_meas
#print axioms ConcreteForest.RandomColumn.NullHull.remainder_pos
#print axioms ConcreteForest.RandomColumn.NullHull.remainder_avoids
#print axioms ConcreteForest.RandomColumn.budget_tendsto
#print axioms ConcreteForest.RandomColumn.small_budget
#print axioms ConcreteForest.RandomColumn.NullHull.misses_meas
#print axioms ConcreteForest.RandomColumn.NullHull.thin
#print axioms ConcreteForest.RandomColumn.decreasing_charge
#print axioms ConcreteForest.RandomColumn.NullHull.dense_windows
#print axioms ConcreteForest.RandomColumn.NullHull.split_bit
#print axioms ConcreteForest.RandomColumn.ClopenChoice.test
#print axioms ConcreteForest.RandomColumn.ClopenChoice.select
#print axioms ConcreteForest.RandomColumn.NullHull.Hits.refine
#print axioms ConcreteForest.RandomColumn.NullHull.step_choices
#print axioms ConcreteForest.RandomColumn.NullHull.path
#print axioms ConcreteForest.RandomColumn.NullHull.branch
#print axioms ConcreteForest.RandomColumn.NullHull.path_name
#print axioms ConcreteForest.RandomColumn.groundLimsup_null
#print axioms ConcreteForest.RandomColumn.groundLimsup_full
#print axioms ConcreteForest.RandomColumn.BoundedHull.escape_ground
#print axioms ConcreteForest.RandomColumn.CutLaw.diffuse
#print axioms ConcreteForest.RandomColumn.oldNullFamily_null
#print axioms ConcreteForest.RandomColumn.Prep.read_ground
#print axioms ConcreteForest.RandomColumn.ordinary_union_full
#print axioms ConcreteForest.RandomColumn.fairCoin_singleton
#print axioms ConcreteForest.RandomColumn.keyLaw_pos
#print axioms ConcreteForest.RandomColumn.fairCoin_xor
#print axioms ConcreteForest.RandomColumn.cantorHaar_invariant
#print axioms ConcreteForest.RandomColumn.cantorHaar_prefix
#print axioms ConcreteForest.RandomColumn.final_proper
#print axioms ConcreteForest.RandomColumn.boolean_separation
#print axioms ConcreteForest.RandomColumn.boolean_separation_exists
#print axioms ConcreteForest.RandomColumn.clopen_ring
#print axioms ConcreteForest.RandomColumn.clopen_generate
#print axioms ConcreteForest.RandomColumn.clopen_subadditive
#print axioms ConcreteForest.RandomColumn.clopen_extension
#print axioms ConcreteForest.RandomColumn.mem_prefixCell
#print axioms ConcreteForest.RandomColumn.prefixCell_narrow
#print axioms ConcreteForest.RandomColumn.finite_refinement
#print axioms ConcreteForest.RandomColumn.window_determined
#print axioms ConcreteForest.RandomColumn.narrow_haar
#print axioms ConcreteForest.RandomColumn.narrow_diffuse
#print axioms ConcreteForest.RandomColumn.closed_unit_real
#print axioms ConcreteForest.RandomColumn.ClosedUnitCut.real
#print axioms ConcreteForest.RandomColumn.cut_sum
#print axioms ConcreteForest.RandomColumn.precision_budget
#print axioms ConcreteForest.RandomColumn.precision_iff
#print axioms ConcreteForest.RandomColumn.lawCuts_precision
#print axioms ConcreteForest.RandomColumn.lawCuts_valid
#print axioms ConcreteForest.RandomColumn.CutValid.realize
#print axioms ConcreteForest.RandomColumn.cutValid_iff
#print axioms ConcreteForest.RandomColumn.CutTable.bounds_read
#print axioms ConcreteForest.RandomColumn.CutTable.Valid.diffuse
#print axioms ConcreteForest.RandomColumn.CutTable.fixed_profile
#print axioms ConcreteForest.RandomColumn.CutTable.fixed_valid
#print axioms ConcreteForest.RandomColumn.CutTable.fixed_bounds
#print axioms ConcreteForest.RandomColumn.CutTable.patch
#print axioms ConcreteForest.RandomColumn.CantorCode.cut_table
#print axioms ConcreteForest.RandomColumn.Prep.extend_cuts
#print axioms ConcreteForest.RandomColumn.Prep.Captures.excludes_cuts
#print axioms ConcreteForest.RandomColumn.WideOrder.cut_union
#print axioms ConcreteForest.RandomColumn.final_cut_union
#print axioms ConcreteForest.RandomColumn.OpenLevel.replace
#print axioms ConcreteForest.RandomColumn.NullHull.row_read
#print axioms ConcreteForest.RandomColumn.NullHull.row_level
#print axioms ConcreteForest.RandomColumn.RealFamily.NullAt.levels
#print axioms ConcreteForest.RandomColumn.rowApprox_mono
#print axioms ConcreteForest.RandomColumn.rowApprox_meas
#print axioms ConcreteForest.RandomColumn.OpenLevel.approx_small
#print axioms ConcreteForest.RandomColumn.OpenLevel.approx_cover
#print axioms ConcreteForest.RandomColumn.RealFamily.null_of_levels
#print axioms ConcreteForest.RandomColumn.RealFamily.null_iff_levels
#print axioms ConcreteForest.RandomColumn.RealFamily.CutNull.local_levels
#print axioms ConcreteForest.RandomColumn.RealFamily.cutNull_iff
#print axioms ConcreteForest.RandomColumn.value_unique
#print axioms ConcreteForest.RandomColumn.value_eq
#print axioms ConcreteForest.RandomColumn.Visible.read
#print axioms ConcreteForest.RandomColumn.Visible.congr
#print axioms ConcreteForest.RandomColumn.Visible.rel
#print axioms ConcreteForest.RandomColumn.Visible.equal
#print axioms ConcreteForest.RandomColumn.Visible.neg
#print axioms ConcreteForest.RandomColumn.Visible.conj
#print axioms ConcreteForest.RandomColumn.Visible.disj
#print axioms ConcreteForest.RandomColumn.Visible.imp
#print axioms ConcreteForest.RandomColumn.Visible.iff
#print axioms ConcreteForest.RandomColumn.Visible.all
#print axioms ConcreteForest.RandomColumn.Visible.ex
#print axioms ConcreteForest.RandomColumn.under_iff
#print axioms ConcreteForest.RandomColumn.Visible.under
#print axioms ConcreteForest.RandomColumn.under_congr
#print axioms ConcreteForest.RandomColumn.Under.mono
#print axioms ConcreteForest.RandomColumn.under_and
#print axioms ConcreteForest.RandomColumn.under_imp
#print axioms ConcreteForest.RandomColumn.under_ex
#print axioms ConcreteForest.RandomColumn.letter_inj
#print axioms ConcreteForest.RandomColumn.packet_in
#print axioms ConcreteForest.RandomColumn.packet_all
#print axioms ConcreteForest.RandomColumn.packet_ex
#print axioms ConcreteForest.RandomColumn.under_packet
#print axioms ConcreteForest.RandomColumn.under_family
#print axioms ConcreteForest.RandomColumn.compute_packet_ex
#print axioms ConcreteForest.RandomColumn.OnStone.visible
#print axioms ConcreteForest.RandomColumn.OnStone.eval
#print axioms ConcreteForest.RandomColumn.OnStone.under
#print axioms ConcreteForest.RandomColumn.OnStone.from_read
#print axioms ConcreteForest.RandomColumn.OnStone.const
#print axioms ConcreteForest.RandomColumn.OnStone.congr
#print axioms ConcreteForest.RandomColumn.OnStone.neg
#print axioms ConcreteForest.RandomColumn.OnStone.conj
#print axioms ConcreteForest.RandomColumn.OnStone.imp
#print axioms ConcreteForest.RandomColumn.OnStone.iff
#print axioms ConcreteForest.RandomColumn.OnStone.packet_all
#print axioms ConcreteForest.RandomColumn.OnStone.packet_ex
#print axioms ConcreteForest.RandomColumn.Visible.pair
#print axioms ConcreteForest.RandomColumn.exists_namePair
#print axioms ConcreteForest.RandomColumn.pair_proj
#print axioms ConcreteForest.RandomColumn.proj_pair_iff
#print axioms ConcreteForest.RandomColumn.edge_read
#print axioms ConcreteForest.RandomColumn.Visible.edge
#print axioms ConcreteForest.RandomColumn.ternary_proj
#print axioms ConcreteForest.RandomColumn.Visible.ternary
#print axioms ConcreteForest.RandomColumn.SeparatedNames.letter
#print axioms ConcreteForest.RandomColumn.SeparatedNames.pair
#print axioms ConcreteForest.RandomColumn.mem_written
#print axioms ConcreteForest.RandomColumn.SeparatedNames.row
#print axioms ConcreteForest.RandomColumn.grid_read
#print axioms ConcreteForest.RandomColumn.testGrid_iff
#print axioms ConcreteForest.RandomColumn.Viewer.empty_check
#print axioms ConcreteForest.RandomColumn.Viewer.check_succ
#print axioms ConcreteForest.RandomColumn.Viewer.lt_check
#print axioms ConcreteForest.RandomColumn.Viewer.check_injective
#print axioms ConcreteForest.RandomColumn.Viewer.mem_check
#print axioms ConcreteForest.RandomColumn.Viewer.check_mem
#print axioms ConcreteForest.RandomColumn.Viewer.omega_packet
#print axioms ConcreteForest.RandomColumn.checkNat_separated
#print axioms ConcreteForest.RandomColumn.bitArray_bitSet
#print axioms ConcreteForest.RandomColumn.bitSet_mem
#print axioms ConcreteForest.RandomColumn.bitSet_eq
#print axioms ConcreteForest.RandomColumn.Visible.sub
#print axioms ConcreteForest.RandomColumn.Viewer.bitSet_sub
#print axioms ConcreteForest.RandomColumn.Viewer.as_bitSet
#print axioms ConcreteForest.RandomColumn.Viewer.powerName_power
#print axioms ConcreteForest.RandomColumn.Viewer.all_bitSets
#print axioms ConcreteForest.RandomColumn.RealFamily.extensional
#print axioms ConcreteForest.RandomColumn.RealFamily.archive_mem
#print axioms ConcreteForest.RandomColumn.RealFamily.archive_sub
#print axioms ConcreteForest.RandomColumn.RealFamily.archive_point
#print axioms ConcreteForest.RandomColumn.Viewer.as_archive
#print axioms ConcreteForest.RandomColumn.RealFamily.archive_all
#print axioms ConcreteForest.RandomColumn.row_indexed
#print axioms ConcreteForest.RandomColumn.familyRows_indexed
#print axioms ConcreteForest.RandomColumn.row_point
#print axioms ConcreteForest.RandomColumn.union_point
#print axioms ConcreteForest.RandomColumn.plainBits_point
#print axioms ConcreteForest.RandomColumn.Viewer.bit_mem
#print axioms ConcreteForest.RandomColumn.Viewer.window_mem
#print axioms ConcreteForest.RandomColumn.Viewer.ground_mem
#print axioms ConcreteForest.RandomColumn.window_separated
#print axioms ConcreteForest.RandomColumn.Viewer.window_sub
#print axioms ConcreteForest.RandomColumn.Viewer.check_cases
#print axioms ConcreteForest.RandomColumn.Viewer.prefix_eq
#print axioms ConcreteForest.RandomColumn.Viewer.thin_iff
#print axioms ConcreteForest.RandomColumn.Viewer.determined
#print axioms ConcreteForest.RandomColumn.Viewer.apart_iff
#print axioms ConcreteForest.RandomColumn.Viewer.join_cell
#print axioms ConcreteForest.RandomColumn.Viewer.join_iff
#print axioms ConcreteForest.RandomColumn.every_packet
#print axioms ConcreteForest.RandomColumn.Viewer.empty_window
#print axioms ConcreteForest.RandomColumn.Viewer.full_window
#print axioms ConcreteForest.RandomColumn.Viewer.bit_cell
#print axioms ConcreteForest.RandomColumn.Viewer.opp_cell
#print axioms ConcreteForest.RandomColumn.Viewer.windows
#print axioms ConcreteForest.RandomColumn.Viewer.rat_in
#print axioms ConcreteForest.RandomColumn.Viewer.rat_eq
#print axioms ConcreteForest.RandomColumn.Viewer.rat_ext
#print axioms ConcreteForest.RandomColumn.Viewer.lt_iff
#print axioms ConcreteForest.RandomColumn.Viewer.sum_iff
#print axioms ConcreteForest.RandomColumn.Viewer.half_iff
#print axioms ConcreteForest.RandomColumn.Viewer.next_iff
#print axioms ConcreteForest.RandomColumn.every_rat
#print axioms ConcreteForest.RandomColumn.every_index
#print axioms ConcreteForest.RandomColumn.Viewer.scale_order
#print axioms ConcreteForest.RandomColumn.Viewer.scale_sum
#print axioms ConcreteForest.RandomColumn.Viewer.scale_assoc
#print axioms ConcreteForest.RandomColumn.Viewer.scale_shift
#print axioms ConcreteForest.RandomColumn.Viewer.repeated
#print axioms ConcreteForest.RandomColumn.Viewer.reciprocals
#print axioms ConcreteForest.RandomColumn.integral_balance
#print axioms ConcreteForest.RandomColumn.Viewer.fractions
#print axioms ConcreteForest.RandomColumn.Viewer.scale_arch
#print axioms ConcreteForest.RandomColumn.precision_double
#print axioms ConcreteForest.RandomColumn.Viewer.scale_half
#print axioms ConcreteForest.RandomColumn.Viewer.scale
#print axioms ConcreteForest.RandomColumn.CutTable.read_write
#print axioms ConcreteForest.RandomColumn.cut_entry
#print axioms ConcreteForest.RandomColumn.Viewer.precision_unique
#print axioms ConcreteForest.RandomColumn.budget_read
#print axioms ConcreteForest.RandomColumn.stone_rat
#print axioms ConcreteForest.RandomColumn.stone_window
#print axioms ConcreteForest.RandomColumn.unit_cut_read
#print axioms ConcreteForest.RandomColumn.sum_at_read
#print axioms ConcreteForest.RandomColumn.sums_read
#print axioms ConcreteForest.RandomColumn.diffuse_test_read
#print axioms ConcreteForest.RandomColumn.fair_test_read
#print axioms ConcreteForest.RandomColumn.probability_read
#print axioms ConcreteForest.RandomColumn.probability_iff
#print axioms ConcreteForest.RandomColumn.haar_name_valid
#print axioms ConcreteForest.RandomColumn.haar_name_fair
#print axioms ConcreteForest.RandomColumn.read_write_row
#print axioms ConcreteForest.RandomColumn.under_given
#print axioms ConcreteForest.RandomColumn.under_window
#print axioms ConcreteForest.RandomColumn.under_index
#print axioms ConcreteForest.RandomColumn.under_power
#print axioms ConcreteForest.RandomColumn.join_closed_value
#print axioms ConcreteForest.RandomColumn.row_small_value
#print axioms ConcreteForest.RandomColumn.rowHit_read
#print axioms ConcreteForest.RandomColumn.row_covers_value
#print axioms ConcreteForest.RandomColumn.layer_value
#print axioms ConcreteForest.RandomColumn.layer_visible
#print axioms ConcreteForest.RandomColumn.layer_exists
#print axioms ConcreteForest.RandomColumn.under_names
#print axioms ConcreteForest.RandomColumn.layer_some_visible
#print axioms ConcreteForest.RandomColumn.outer_visible
#print axioms ConcreteForest.RandomColumn.allLaws_visible
#print axioms ConcreteForest.RandomColumn.outer_levels
#print axioms ConcreteForest.RandomColumn.haar_outer_value
#print axioms ConcreteForest.RandomColumn.allLaws_value
#print axioms ConcreteForest.RandomColumn.Viewer.fiber
#print axioms ConcreteForest.RandomColumn.Viewer.fiber_eq
#print axioms ConcreteForest.RandomColumn.Viewer.total
#print axioms ConcreteForest.RandomColumn.Viewer.total_eq
#print axioms ConcreteForest.RandomColumn.Viewer.test_iff
#print axioms ConcreteForest.RandomColumn.Viewer.haar_iff
#print axioms ConcreteForest.RandomColumn.test_visible
#print axioms ConcreteForest.RandomColumn.haarRow_visible
#print axioms ConcreteForest.RandomColumn.RealFamily.union_comp
#print axioms ConcreteForest.RandomColumn.IndexedSeparation.reindex
#print axioms ConcreteForest.RandomColumn.final_indexed
#print axioms ConcreteForest.RandomColumn.allRows_visible
#print axioms ConcreteForest.RandomColumn.rows_value
#print axioms ConcreteForest.RandomColumn.under_not_of_bottom
#print axioms ConcreteForest.RandomColumn.haar_break
#print axioms ConcreteForest.RandomColumn.IndexedSeparation.closed
#print axioms ConcreteForest.RandomColumn.IndexedSeparation.witness
#print axioms ConcreteForest.RandomColumn.IndexedSeparation.realize
#print axioms ConcreteForest.RandomColumn.IndexedSeparation.sentence_top
#print axioms ConcreteForest.RandomColumn.IndexedSeparation.consistent
#print axioms ConcreteForest.RandomColumn.strict_top
#print axioms ConcreteForest.RandomColumn.strict_model
#print axioms ConcreteForest.RandomColumn.strict_consistency
#print axioms ConcreteForest.RandomColumn.fairCuts_haar
#print axioms ConcreteForest.RandomColumn.fair_window_le
#print axioms ConcreteForest.RandomColumn.fair_unique
#print axioms ConcreteForest.RandomColumn.fair_cuts_iff
#print axioms ConcreteForest.RandomColumn.CutOuter.of_zero
#print axioms ConcreteForest.RandomColumn.CutOuter.zero
#print axioms ConcreteForest.RandomColumn.cutOuter_iff
#print axioms ConcreteForest.RandomColumn.allCutNull_iff
#print axioms ConcreteForest.RandomColumn.FailsUnion.upper
#print axioms ConcreteForest.RandomColumn.ClosedUnion.lower
#print axioms ConcreteForest.RandomColumn.strict_add_iff
#print axioms ConcreteForest.RandomColumn.haar_admissible
#print axioms ConcreteForest.RandomColumn.universal_admissible
#print axioms ConcreteForest.RandomColumn.universal_outer_hulls
#print axioms ConcreteForest.RandomColumn.universal_chart_test
#print axioms ConcreteForest.RandomColumn.code_gap_iff
#print axioms ConcreteForest.RandomColumn.classical_strict_iff
#print axioms ConcreteForest.RandomColumn.least_bad_exists
#print axioms ConcreteForest.RandomColumn.least_bad_bound
#print axioms ConcreteForest.RandomColumn.edge_entry
#print axioms ConcreteForest.RandomColumn.collect_ideals
#print axioms ConcreteForest.RandomColumn.collect_fibers
#print axioms ConcreteForest.RandomColumn.total_union
#print axioms ConcreteForest.RandomColumn.ordinary_internal_bad
#print axioms ConcreteForest.RandomColumn.two_cells_join
#print axioms ConcreteForest.RandomColumn.subsingleton_laws
#print axioms ConcreteForest.RandomColumn.bad_singletons
#print axioms ConcreteForest.RandomColumn.scatter_family
#print axioms ConcreteForest.RandomColumn.internal_closed
#print axioms ConcreteForest.RandomColumn.internal_additivity
#print axioms ConcreteForest.RandomColumn.read_internal_additivity
#print axioms ConcreteForest.RandomColumn.derives_cardinalReduction
#print axioms ConcreteForest.RandomColumn.Viewer.has_cells
#print axioms ConcreteForest.RandomColumn.IndexedSeparation.with_cells
#print axioms ConcreteForest.RandomColumn.IndexedSeparation.cardinal_values
#print axioms ConcreteForest.RandomColumn.cardinalGap_top
#print axioms ConcreteForest.RandomColumn.cardinalGap_every_point
#print axioms ConcreteForest.RandomColumn.cardinalGap_model
#print axioms ConcreteForest.RandomColumn.common_model
#print axioms ConcreteForest.RandomColumn.cardinalGap_consistency
#print axioms ConcreteForest.RandomColumn.PinDomain.shape_injective
#print axioms ConcreteForest.RandomColumn.PinDomain.represents
#print axioms ConcreteForest.RandomColumn.PinDomain.represents_map
#print axioms ConcreteForest.RandomColumn.packSingle_inj
#print axioms ConcreteForest.RandomColumn.packPair_inj
#print axioms ConcreteForest.RandomColumn.packArrows_inj
#print axioms ConcreteForest.RandomColumn.MarkTable.pack_inj
#print axioms ConcreteForest.RandomColumn.DiagramTable.pack_inj
#print axioms ConcreteForest.RandomColumn.WitnessTable.pack_inj
#print axioms ConcreteForest.RandomColumn.small_all_tables
#print axioms ConcreteForest.RandomColumn.smallBound_big
#print axioms ConcreteForest.RandomColumn.small_enough
#print axioms ConcreteForest.RandomColumn.small_wide
#print axioms ConcreteForest.RandomColumn.small_record
#print axioms ConcreteForest.RandomColumn.Joint.record_le
#print axioms ConcreteForest.RandomColumn.Joint.record_cone
#print axioms ConcreteForest.RandomColumn.CodedJoint.repr_spec
#print axioms ConcreteForest.RandomColumn.CodedJoint.encode_repr
#print axioms ConcreteForest.RandomColumn.Joint.encode_record
#print axioms ConcreteForest.RandomColumn.Joint.encode_lower
#print axioms ConcreteForest.RandomColumn.Joint.encode_upper
#print axioms ConcreteForest.RandomColumn.Joint.encode_iff
#print axioms ConcreteForest.RandomColumn.Joint.monotone_encode
#print axioms ConcreteForest.RandomColumn.coded_cone
#print axioms ConcreteForest.RandomColumn.iso_sameBits
#print axioms ConcreteForest.RandomColumn.RealFamily.rename_inv
#print axioms ConcreteForest.RandomColumn.RealFamily.rename_union
#print axioms ConcreteForest.RandomColumn.iso_hit
#print axioms ConcreteForest.RandomColumn.CutTable.rename_inv
#print axioms ConcreteForest.RandomColumn.CutTable.rename_valid
#print axioms ConcreteForest.RandomColumn.OpenLevel.rename
#print axioms ConcreteForest.RandomColumn.RealFamily.rename_null
#print axioms ConcreteForest.RandomColumn.RealFamily.rename_cut
#print axioms ConcreteForest.RandomColumn.CutTable.rename_fixed
#print axioms ConcreteForest.RandomColumn.RealFamily.rename_haar
#print axioms ConcreteForest.RandomColumn.IndexedSeparation.rename
#print axioms ConcreteForest.RandomColumn.indexed_before_coding
#print axioms ConcreteForest.RandomColumn.set_indexed
#print axioms ConcreteForest.RandomColumn.set_proper
#print axioms ConcreteForest.RandomColumn.set_forcing_exists
#print axioms ConcreteForest.RandomColumn.set_cardinal_top
#print axioms ConcreteForest.RandomColumn.set_union_top
#print axioms ConcreteForest.RandomColumn.set_forces_both
#print axioms ConcreteForest.RandomColumn.set_common_model
#print axioms ConcreteForest.RandomColumn.set_consistency
#print axioms ConcreteForest.RandomColumn.point_prop
#print axioms ConcreteForest.RandomColumn.plain_window
#print axioms ConcreteForest.RandomColumn.plain_agree
#print axioms ConcreteForest.RandomColumn.plainSet_plainName
#print axioms ConcreteForest.RandomColumn.plainName_plainSet
#print axioms ConcreteForest.RandomColumn.plain_union
#print axioms ConcreteForest.RandomColumn.plain_valid
#print axioms ConcreteForest.RandomColumn.plain_row
#print axioms ConcreteForest.RandomColumn.plain_levels
#print axioms ConcreteForest.RandomColumn.plain_null
#print axioms ConcreteForest.RandomColumn.plain_haar
#print axioms ConcreteForest.RandomColumn.plain_universal
#print axioms ConcreteForest.RandomColumn.plain_false
#print axioms ConcreteForest.RandomColumn.plain_cases
#print axioms ConcreteForest.RandomColumn.plain_failure
#print axioms ConcreteForest.RandomColumn.plain_closure
#print axioms ConcreteForest.RandomColumn.plain_indexed_iff
#print axioms ConcreteForest.RandomColumn.indexed_additivity_iff
#print axioms ConcreteForest.RandomColumn.cardinalGap_of_classical
#print axioms ConcreteForest.RandomColumn.UnitFraction.common
#print axioms ConcreteForest.RandomColumn.UnitFraction.lt
#print axioms ConcreteForest.RandomColumn.UnitFraction.unique
#print axioms ConcreteForest.RandomColumn.UnitFraction.add
#print axioms ConcreteForest.RandomColumn.UnitFraction.of_denominator
#print axioms ConcreteForest.RandomColumn.UnitFraction.of_difference
#print axioms ConcreteForest.RandomColumn.Viewer.holds_prop
#print axioms ConcreteForest.RandomColumn.Viewer.small_packet
#print axioms ConcreteForest.RandomColumn.Viewer.small_range
#print axioms ConcreteForest.RandomColumn.Viewer.small_edges
#print axioms ConcreteForest.RandomColumn.Viewer.ordinary_nat
#print axioms ConcreteForest.RandomColumn.Viewer.ordinary_window
#print axioms ConcreteForest.RandomColumn.Ruler.Entry.inj
#print axioms ConcreteForest.RandomColumn.Ruler.order
#print axioms ConcreteForest.RandomColumn.Ruler.sum
#print axioms ConcreteForest.RandomColumn.Ruler.assoc
#print axioms ConcreteForest.RandomColumn.Ruler.shift
#print axioms ConcreteForest.RandomColumn.Ruler.half
#print axioms ConcreteForest.RandomColumn.Ruler.recips
#print axioms ConcreteForest.RandomColumn.Ruler.fractions
#print axioms ConcreteForest.RandomColumn.Ruler.unit_pos
#print axioms ConcreteForest.RandomColumn.Ruler.sum_value
#print axioms ConcreteForest.RandomColumn.Ruler.add_spec
#print axioms ConcreteForest.RandomColumn.Ruler.plus_zero
#print axioms ConcreteForest.RandomColumn.Ruler.plus_comm
#print axioms ConcreteForest.RandomColumn.Ruler.plus_assoc
#print axioms ConcreteForest.RandomColumn.Ruler.plus_neg
#print axioms ConcreteForest.RandomColumn.Ruler.less_value
#print axioms ConcreteForest.RandomColumn.Ruler.repeated_value
#print axioms ConcreteForest.RandomColumn.Ruler.denominators
#print axioms ConcreteForest.RandomColumn.Ruler.represents
#print axioms ConcreteForest.RandomColumn.Ruler.rat_spec
#print axioms ConcreteForest.RandomColumn.Ruler.rat_lt
#print axioms ConcreteForest.RandomColumn.Ruler.rat_injective
#print axioms ConcreteForest.RandomColumn.Ruler.rat_surjective
#print axioms ConcreteForest.RandomColumn.Ruler.rat_zero
#print axioms ConcreteForest.RandomColumn.Ruler.rat_one
#print axioms ConcreteForest.RandomColumn.Ruler.rat_add
#print axioms ConcreteForest.RandomColumn.Ruler.num_mem
#print axioms ConcreteForest.RandomColumn.Ruler.num_all
#print axioms ConcreteForest.RandomColumn.Ruler.num_inj
#print axioms ConcreteForest.RandomColumn.Ruler.num_zero
#print axioms ConcreteForest.RandomColumn.Ruler.num_one
#print axioms ConcreteForest.RandomColumn.Ruler.num_lt
#print axioms ConcreteForest.RandomColumn.Ruler.num_sum
#print axioms ConcreteForest.RandomColumn.Ruler.half_some
#print axioms ConcreteForest.RandomColumn.Ruler.half_at
#print axioms ConcreteForest.RandomColumn.Ruler.half_exact
#print axioms ConcreteForest.RandomColumn.Ruler.budget_iff
#print axioms ConcreteForest.RandomColumn.WindowClosure.both
#print axioms ConcreteForest.RandomColumn.WindowClosure.slot
#print axioms ConcreteForest.RandomColumn.WindowClosure.prefix
#print axioms ConcreteForest.RandomColumn.WindowClosure.finite_join
#print axioms ConcreteForest.RandomColumn.WindowClosure.realizes
#print axioms ConcreteForest.RandomColumn.WindowClosure.all
#print axioms ConcreteForest.RandomColumn.Viewer.real_mem
#print axioms ConcreteForest.RandomColumn.Viewer.all_plain
#print axioms ConcreteForest.RandomColumn.Viewer.real_prefix
#print axioms ConcreteForest.RandomColumn.Viewer.store_sub
#print axioms ConcreteForest.RandomColumn.Viewer.mem_storeSet
#print axioms ConcreteForest.RandomColumn.Viewer.trace_store
#print axioms ConcreteForest.RandomColumn.Viewer.trace_injective
#print axioms ConcreteForest.RandomColumn.Viewer.store_trace
#print axioms ConcreteForest.RandomColumn.Viewer.trace_windowName
#print axioms ConcreteForest.RandomColumn.Viewer.windows_closed
#print axioms ConcreteForest.RandomColumn.Viewer.from_determined
#print axioms ConcreteForest.RandomColumn.Viewer.unique_clopens
#print axioms ConcreteForest.RandomColumn.Viewer.windows_rigid
#print axioms ConcreteForest.RandomColumn.Ruler.forall_num
#print axioms ConcreteForest.RandomColumn.Ruler.write_law
#print axioms ConcreteForest.RandomColumn.Ruler.unit_test
#print axioms ConcreteForest.RandomColumn.Ruler.sum_test
#print axioms ConcreteForest.RandomColumn.Ruler.sums_test
#print axioms ConcreteForest.RandomColumn.Ruler.diffuse_test
#print axioms ConcreteForest.RandomColumn.Ruler.probability_test
#print axioms ConcreteForest.RandomColumn.Ruler.fair_test
#print axioms ConcreteForest.RandomColumn.Viewer.write_row
#print axioms ConcreteForest.RandomColumn.Ruler.layer_test
#print axioms ConcreteForest.RandomColumn.Ruler.outer_test
#print axioms ConcreteForest.RandomColumn.Ruler.all_laws_test
#print axioms ConcreteForest.RandomColumn.Ruler.decoded_ideals
#print axioms ConcreteForest.RandomColumn.Viewer.codesIdeal.entry
#print axioms ConcreteForest.RandomColumn.Viewer.store_inj
#print axioms ConcreteForest.RandomColumn.Viewer.real_inj
#print axioms ConcreteForest.RandomColumn.Viewer.codesIdeal.family
#print axioms ConcreteForest.RandomColumn.Viewer.family_trace
#print axioms ConcreteForest.RandomColumn.Viewer.trace_union
#print axioms ConcreteForest.RandomColumn.Viewer.codesIdeal.bad
#print axioms ConcreteForest.RandomColumn.Viewer.write_family
#print axioms ConcreteForest.RandomColumn.Viewer.bound_family
#print axioms ConcreteForest.RandomColumn.Viewer.codesIdeal.closed
#print axioms ConcreteForest.RandomColumn.Viewer.minimum_gap
#print axioms ConcreteForest.RandomColumn.Viewer.classical_gap
#print axioms ConcreteForest.RandomColumn.classical_of_cardinalGap
#print axioms ConcreteForest.RandomColumn.classical_cardinalGap_iff
#print axioms ConcreteForest.RandomColumn.Joint.painted_le
#print axioms ConcreteForest.RandomColumn.recordPick_mem
#print axioms ConcreteForest.RandomColumn.Joint.record_painted
#print axioms ConcreteForest.RandomColumn.StandardWorld.index_start
#print axioms ConcreteForest.RandomColumn.StandardWorld.forall_nat
#print axioms ConcreteForest.RandomColumn.StandardWorld.exists_nat
#print axioms ConcreteForest.RandomColumn.StandardWorld.forall_clopen
#print axioms ConcreteForest.RandomColumn.StandardWorld.row_joins
#print axioms ConcreteForest.RandomColumn.StandardWorld.row_covers
#print axioms ConcreteForest.RandomColumn.Viewer.real_read
#print axioms ConcreteForest.RandomColumn.Viewer.world_trace
#print axioms ConcreteForest.RandomColumn.coded_cone_eq
#print axioms ConcreteForest.RandomColumn.coded_dense_below
#print axioms ConcreteForest.RandomColumn.coded_dense_test
#print axioms ConcreteForest.RandomColumn.coded_order_iff
#print axioms ConcreteForest.RandomColumn.palette_cone
#print axioms ConcreteForest.RandomColumn.groundLabel_mem
#print axioms ConcreteForest.RandomColumn.groundLabel_injective
#print axioms ConcreteForest.RandomColumn.groundCarrier_iff
#print axioms ConcreteForest.RandomColumn.groundLabel_in
#print axioms ConcreteForest.RandomColumn.ground_entry
#print axioms ConcreteForest.RandomColumn.ground_boolean
#print axioms ConcreteForest.RandomColumn.ground_conditions
#print axioms ConcreteForest.RandomColumn.ground_below
#print axioms ConcreteForest.RandomColumn.below_labeled
#print axioms ConcreteForest.RandomColumn.groundName_mem
#print axioms ConcreteForest.RandomColumn.groundName_entry
#print axioms ConcreteForest.RandomColumn.groundName_valid
#print axioms ConcreteForest.RandomColumn.groundName_onto
#print axioms ConcreteForest.RandomColumn.ground_neg_iff
#print axioms ConcreteForest.RandomColumn.ground_dense_iff
#print axioms ConcreteForest.RandomColumn.groundSearch_iff
#print axioms ConcreteForest.RandomColumn.ground_search_dense
#print axioms ConcreteForest.RandomColumn.ground_match_iff
#print axioms ConcreteForest.RandomColumn.ground_eq_iff
#print axioms ConcreteForest.RandomColumn.ground_mem_iff
#print axioms ConcreteForest.RandomColumn.CodeWeight.neg
#print axioms ConcreteForest.RandomColumn.CodeWeight.conj
#print axioms ConcreteForest.RandomColumn.CodeWeight.imp
#print axioms ConcreteForest.RandomColumn.CodeWeight.disj
#print axioms ConcreteForest.RandomColumn.CodeWeight.all
#print axioms ConcreteForest.RandomColumn.CodeWeight.ex
#print axioms ConcreteForest.RandomColumn.GroundAssignment.push
#print axioms ConcreteForest.RandomColumn.CodeWeight.mem
#print axioms ConcreteForest.RandomColumn.CodeWeight.eqv
#print axioms ConcreteForest.RandomColumn.CodeWeight.sub
#print axioms ConcreteForest.RandomColumn.ground_formula
#print axioms ConcreteForest.RandomColumn.ground_sentence_iff
#print axioms ConcreteForest.RandomColumn.reflect_condition
#print axioms ConcreteForest.RandomColumn.reflect_algebra
#print axioms ConcreteForest.RandomColumn.ReflectedGround.wellFounded
#print axioms ConcreteForest.RandomColumn.ReflectedGround.countable
#print axioms ConcreteForest.RandomColumn.ReflectedGround.one_mem
#print axioms ConcreteForest.RandomColumn.ReflectedGround.one_ne
#print axioms ConcreteForest.RandomColumn.ReflectedGround.condition
#print axioms ConcreteForest.RandomColumn.ReflectedGround.force_top
#print axioms ConcreteForest.RandomColumn.ReflectedGround.generic
#print axioms ConcreteForest.RandomColumn.ReflectedGround.someName
#print axioms ConcreteForest.RandomColumn.ReflectedGround.val_range
#print axioms ConcreteForest.RandomColumn.ReflectedGround.extension_countable
#print axioms ConcreteForest.RandomColumn.ReflectedGround.extension_transitive
#print axioms ConcreteForest.RandomColumn.ReflectedGround.extension_wf
#print axioms ConcreteForest.RandomColumn.ReflectedGround.satisfies_at
#print axioms ConcreteForest.RandomColumn.ReflectedGround.satisfies
#print axioms ConcreteForest.RandomColumn.ReflectedGround.extension_zfc
#print axioms ConcreteForest.RandomColumn.ReflectedGround.collapse_inj
#print axioms ConcreteForest.RandomColumn.ReflectedGround.collapse_mem
#print axioms ConcreteForest.RandomColumn.ReflectedGround.old_transitive
#print axioms ConcreteForest.RandomColumn.ReflectedGround.checked
#print axioms ConcreteForest.RandomColumn.ReflectedGround.contains
#print axioms ConcreteForest.RandomColumn.ReflectedGround.generic_set
#print axioms ConcreteForest.RandomColumn.ground_splits
#print axioms ConcreteForest.RandomColumn.ReflectedGround.splits
#print axioms ConcreteForest.RandomColumn.split_generic_new
#print axioms ConcreteForest.RandomColumn.ReflectedGround.new_filter
#print axioms ConcreteForest.RandomColumn.ReflectedGround.strict_inclusion
#print axioms ConcreteForest.RandomColumn.Prep.add_late_tag
#print axioms ConcreteForest.RandomColumn.Joint.split_tags
#print axioms ConcreteForest.RandomColumn.CodedJoint.split_tags
#print axioms ConcreteForest.RandomColumn.set_splits
#print axioms ConcreteForest.RandomColumn.all_ground_forces
#print axioms ConcreteForest.RandomColumn.ground_witness
#print axioms ConcreteForest.RandomColumn.ReflectedGround.witness
#print axioms ConcreteForest.RandomColumn.ReflectedGround.extension_gap
#print axioms ConcreteForest.RandomColumn.generic_extension
#print axioms ConcreteForest.RandomColumn.transitive_extension
#print axioms ConcreteForest.RandomColumn.generic_consistency
#print axioms ConcreteForest.RandomColumn.ground_plain_force
#print axioms ConcreteForest.RandomColumn.ground_plain_sentence
#print axioms ConcreteForest.RandomColumn.ground_cardinalGap_iff
#print axioms ConcreteForest.RandomColumn.force_closed_at
#print axioms ConcreteForest.RandomColumn.witness_model
#print axioms ConcreteForest.RandomColumn.relative_to_gapWitness
#print axioms ConcreteForest.RandomColumn.witness_reduction
#print axioms ConcreteForest.RandomColumn.witness_derivation_iff
#print axioms ConcreteForest.RandomColumn.ground_witness_consistent
#print axioms ConcreteForest.RandomColumn.StandardWorld.kp
#print axioms ConcreteForest.RandomColumn.StandardWorld.extensional
#print axioms ConcreteForest.RandomColumn.StandardWorld.number
#print axioms ConcreteForest.RandomColumn.StandardWorld.empty_check
#print axioms ConcreteForest.RandomColumn.StandardWorld.check_mem
#print axioms ConcreteForest.RandomColumn.StandardWorld.ordinary_nat
#print axioms ConcreteForest.RandomColumn.StandardWorld.check_cases
#print axioms ConcreteForest.RandomColumn.StandardWorld.check_injective
#print axioms ConcreteForest.RandomColumn.StandardWorld.mem_check
#print axioms ConcreteForest.RandomColumn.StandardWorld.lt_check
#print axioms ConcreteForest.RandomColumn.StandardWorld.next_iff
#print axioms ConcreteForest.RandomColumn.StandardWorld.digit
#print axioms ConcreteForest.RandomColumn.StandardWorld.prefix_eq
#print axioms ConcreteForest.RandomColumn.StandardWorld.read_inj
#print axioms ConcreteForest.RandomColumn.StandardWorld.trace_mem
#print axioms ConcreteForest.RandomColumn.StandardWorld.finite_bits
#print axioms ConcreteForest.RandomColumn.StandardWorld.pattern
#print axioms ConcreteForest.RandomColumn.StandardWorld.closed
#print axioms ConcreteForest.RandomColumn.StandardWorld.win_mem
#print axioms ConcreteForest.RandomColumn.StandardWorld.win_spec
#print axioms ConcreteForest.RandomColumn.StandardWorld.full_window
#print axioms ConcreteForest.RandomColumn.StandardWorld.empty_window
#print axioms ConcreteForest.RandomColumn.StandardWorld.from_determined
#print axioms ConcreteForest.RandomColumn.StandardWorld.ordinary_window
#print axioms ConcreteForest.RandomColumn.StandardWorld.match_point
#print axioms ConcreteForest.RandomColumn.StandardWorld.win_mono
#print axioms ConcreteForest.RandomColumn.StandardWorld.win_inj
#print axioms ConcreteForest.RandomColumn.StandardWorld.apart_iff
#print axioms ConcreteForest.RandomColumn.StandardWorld.join_iff
#print axioms ConcreteForest.RandomColumn.StandardWorld.thin_iff
#print axioms ConcreteForest.RandomColumn.full_rows
#print axioms ConcreteForest.RandomColumn.restrict_row
#print axioms ConcreteForest.RandomColumn.StandardWorld.finite_rows
#print axioms ConcreteForest.RandomColumn.StandardWorld.open_mem
#print axioms ConcreteForest.RandomColumn.StandardWorld.open_actual
#print axioms ConcreteForest.RandomColumn.StandardWorld.open_mass
#print axioms ConcreteForest.RandomColumn.StandardWorld.outer_le
#print axioms ConcreteForest.RandomColumn.StandardWorld.measure_le_outer
#print axioms ConcreteForest.RandomColumn.StandardWorld.outer_zero
#print axioms ConcreteForest.RandomColumn.lawCuts_le
#print axioms ConcreteForest.RandomColumn.lawCuts_unique
#print axioms ConcreteForest.RandomColumn.Ruler.measure_test
#print axioms ConcreteForest.RandomColumn.Ruler.open_layer
#print axioms ConcreteForest.RandomColumn.Ruler.outer_iff
#print axioms ConcreteForest.RandomColumn.Ruler.universal_iff
#print axioms ConcreteForest.RandomColumn.StandardWorld.trace_union
#print axioms ConcreteForest.RandomColumn.StandardWorld.represents.breaks_iff
#print axioms ConcreteForest.RandomColumn.StandardWorld.represents.minimum_iff
#print axioms ConcreteForest.RandomColumn.StandardWorld.addsAt.closure
#print axioms ConcreteForest.RandomColumn.Ruler.represented
#print axioms ConcreteForest.RandomColumn.Ruler.separation.satisfies
#print axioms ConcreteForest.RandomColumn.measureGap_of_standard
#print axioms ConcreteForest.RandomColumn.measureGap_iff
#print axioms ConcreteForest.RandomColumn.Ruler.separation.at_lower_cardinal
#print axioms ConcreteForest.RandomColumn.ReflectedGround.measure_gap
#print axioms ConcreteForest.RandomColumn.measure_extension
#print axioms ConcreteForest.RandomColumn.Ruler.repeated_at
#print axioms ConcreteForest.RandomColumn.Ruler.rat_mul_nat
#print axioms ConcreteForest.RandomColumn.Ruler.rat_nat
#print axioms ConcreteForest.RandomColumn.Ruler.ratio_iff
#print axioms ConcreteForest.RandomColumn.Ruler.ratio_exists
#print axioms ConcreteForest.RandomColumn.post_table
#print axioms ConcreteForest.RandomColumn.collect_table
#print axioms ConcreteForest.RandomColumn.Ruler.coded_iff
#print axioms ConcreteForest.RandomColumn.Ruler.coded_invariant
#print axioms ConcreteForest.RandomColumn.Ruler.universal_eq
#print axioms ConcreteForest.RandomColumn.window_transfer
#print axioms ConcreteForest.RandomColumn.StandardWorld.model_inj
#print axioms ConcreteForest.RandomColumn.Ruler.separation_iff
#print axioms ConcreteForest.RandomColumn.measureGap.strict
#print axioms ConcreteForest.RandomColumn.StandardWorld.strict.unions
#print axioms ConcreteForest.RandomColumn.ReflectedGround.final_world
#print axioms ConcreteForest.RandomColumn.final_extension
#print axioms ConcreteForest.RandomColumn.StandardWorld.embedding
#print axioms ConcreteForest.RandomColumn.StandardWorld.finite_elements
#print axioms ConcreteForest.RandomColumn.StandardWorld.finite_set
#print axioms ConcreteForest.RandomColumn.StandardWorld.finite_bound
#print axioms ConcreteForest.RandomColumn.StandardWorld.agree_iff
#print axioms ConcreteForest.RandomColumn.StandardWorld.window_clopen
#print axioms ConcreteForest.RandomColumn.StandardWorld.clopen_window
#print axioms ConcreteForest.RandomColumn.StandardWorld.clopen_iff
#print axioms ConcreteForest.RandomColumn.StandardWorld.win_subset
#print axioms ConcreteForest.RandomColumn.StandardWorld.trace_subset
#print axioms ConcreteForest.RandomColumn.StandardWorld.win_trace
#print axioms ConcreteForest.RandomColumn.collect_window_rows
#print axioms ConcreteForest.RandomColumn.subordinate_windows
#print axioms ConcreteForest.RandomColumn.StandardWorld.read_open
#print axioms ConcreteForest.RandomColumn.StandardWorld.write_open
#print axioms ConcreteForest.RandomColumn.StandardWorld.finite_row
#print axioms ConcreteForest.RandomColumn.StandardWorld.compact_cover
#print axioms ConcreteForest.RandomColumn.StandardWorld.rows_mono
#print axioms ConcreteForest.RandomColumn.StandardWorld.code_row
#print axioms ConcreteForest.RandomColumn.StandardWorld.codedOpen_iff
#print axioms ConcreteForest.RandomColumn.StandardWorld.measure_row
#print axioms ConcreteForest.RandomColumn.StandardWorld.window_mass
#print axioms ConcreteForest.RandomColumn.StandardWorld.full_mass
#print axioms ConcreteForest.RandomColumn.StandardWorld.read_outer
#print axioms ConcreteForest.RandomColumn.StandardWorld.atMost_iff_card
#print axioms ConcreteForest.RandomColumn.StandardWorld.finite_product
#print axioms ConcreteForest.RandomColumn.StandardWorld.upper_count
#print axioms ConcreteForest.RandomColumn.StandardWorld.prefix_inj
#print axioms ConcreteForest.RandomColumn.StandardWorld.finite_prefix
#print axioms ConcreteForest.RandomColumn.StandardWorld.cube_size
#print axioms ConcreteForest.RandomColumn.StandardWorld.word_size
#print axioms ConcreteForest.RandomColumn.reads_at_later
#print axioms ConcreteForest.RandomColumn.reads_at_some
#print axioms ConcreteForest.RandomColumn.haar_finite_count
#print axioms ConcreteForest.RandomColumn.haar_word_bound
#print axioms ConcreteForest.RandomColumn.StandardWorld.upper_haar
#print axioms ConcreteForest.RandomColumn.StandardWorld.nat_subset
#print axioms ConcreteForest.RandomColumn.StandardWorld.tiny_iff
#print axioms ConcreteForest.RandomColumn.StandardWorld.light_iff
#print axioms ConcreteForest.RandomColumn.StandardWorld.library_null
#print axioms ConcreteForest.RandomColumn.StandardWorld.library_unbounded
#print axioms ConcreteForest.RandomColumn.StandardWorld.library_add
#print axioms ConcreteForest.RandomColumn.library_extension
#print axioms ConcreteForest.RandomColumn.choose_layers
#print axioms ConcreteForest.RandomColumn.Ruler.choose_open_rows
#print axioms ConcreteForest.RandomColumn.collect_common_windows
#print axioms ConcreteForest.RandomColumn.StandardWorld.inter_open
#print axioms ConcreteForest.RandomColumn.StandardWorld.partial_open
#print axioms ConcreteForest.RandomColumn.StandardWorld.outer_le_inter
#print axioms ConcreteForest.RandomColumn.decode_hull
#print axioms ConcreteForest.RandomColumn.StandardWorld.codedGdelta.gdelta
#print axioms ConcreteForest.RandomColumn.StandardWorld.codedGdelta.internal
#print axioms ConcreteForest.RandomColumn.StandardWorld.codedGdelta.outer_le
#print axioms ConcreteForest.RandomColumn.Ruler.hull_iff
#print axioms ConcreteForest.RandomColumn.Ruler.all_hulls
#print axioms ConcreteForest.RandomColumn.singleton_range
#print axioms ConcreteForest.RandomColumn.StandardWorld.outer_mono
#print axioms ConcreteForest.RandomColumn.StandardWorld.singleton_null
#print axioms ConcreteForest.RandomColumn.StandardWorld.small_null
#print axioms ConcreteForest.RandomColumn.StandardWorld.haar_uncountable
#print axioms ConcreteForest.RandomColumn.StandardWorld.aleph_one_le
#print axioms ConcreteForest.RandomColumn.positive_minimum
#print axioms ConcreteForest.RandomColumn.StandardWorld.non_bound
#print axioms ConcreteForest.RandomColumn.StandardWorld.aleph_two_le
#print axioms ConcreteForest.RandomColumn.StandardWorld.aleph_one_closed
#print axioms ConcreteForest.RandomColumn.separation_extension
#print axioms ConcreteForest.RandomColumn.hull_is_borel
#print axioms ConcreteForest.RandomColumn.StandardWorld.codedGdelta.borel
#print axioms ConcreteForest.RandomColumn.Ruler.borel_null
#print axioms ConcreteForest.RandomColumn.StandardWorld.open_univ
#print axioms ConcreteForest.RandomColumn.StandardWorld.union_open
#print axioms ConcreteForest.RandomColumn.StandardWorld.outer_finite
#print axioms ConcreteForest.RandomColumn.StandardWorld.cost_eq_zero
#print axioms ConcreteForest.RandomColumn.StandardWorld.cost_mono
#print axioms ConcreteForest.RandomColumn.StandardWorld.cost_le
#print axioms ConcreteForest.RandomColumn.StandardWorld.cost_bounds
#print axioms ConcreteForest.RandomColumn.StandardWorld.cost_approx
#print axioms ConcreteForest.RandomColumn.StandardWorld.cost_submodular
#print axioms ConcreteForest.RandomColumn.StandardWorld.price_space
#print axioms ConcreteForest.RandomColumn.StandardWorld.trace_sub
#print axioms ConcreteForest.RandomColumn.StandardWorld.cost_zero
#print axioms ConcreteForest.RandomColumn.StandardWorld.cover_cost
#print axioms ConcreteForest.RandomColumn.StandardWorld.balanced_empty
#print axioms ConcreteForest.RandomColumn.StandardWorld.balanced_window
#print axioms ConcreteForest.RandomColumn.StandardWorld.balanced.split
#print axioms ConcreteForest.RandomColumn.StandardWorld.balanced.union
#print axioms ConcreteForest.RandomColumn.StandardWorld.balanced.diff
#print axioms ConcreteForest.RandomColumn.StandardWorld.covered_row
#print axioms ConcreteForest.RandomColumn.StandardWorld.row_bound
#print axioms ConcreteForest.RandomColumn.Ruler.row_le
#print axioms ConcreteForest.RandomColumn.Ruler.price_lt
#print axioms ConcreteForest.RandomColumn.Ruler.approx_row
#print axioms ConcreteForest.RandomColumn.Ruler.approx_exists
#print axioms ConcreteForest.RandomColumn.approximate_selection
#print axioms ConcreteForest.RandomColumn.Ruler.selected_opens
#print axioms ConcreteForest.RandomColumn.price_tail_sum
#print axioms ConcreteForest.RandomColumn.StandardWorld.replace_cost
#print axioms ConcreteForest.RandomColumn.StandardWorld.finite_cost
#print axioms ConcreteForest.RandomColumn.StandardWorld.finite_open
#print axioms ConcreteForest.RandomColumn.StandardWorld.cost_open
#print axioms ConcreteForest.RandomColumn.finite_subunion_bound
#print axioms ConcreteForest.RandomColumn.small_precision
#print axioms ConcreteForest.RandomColumn.Ruler.finite_union_bound
#print axioms ConcreteForest.RandomColumn.StandardWorld.price_mono
#print axioms ConcreteForest.RandomColumn.Ruler.directed_cost
#print axioms ConcreteForest.RandomColumn.balanced_collection
#print axioms ConcreteForest.RandomColumn.price_relative_compl
#print axioms ConcreteForest.RandomColumn.StandardWorld.trace_diff
#print axioms ConcreteForest.RandomColumn.Ruler.balanced_iff
#print axioms ConcreteForest.RandomColumn.Ruler.balanced_class
#print axioms ConcreteForest.RandomColumn.StandardWorld.windows_countable
#print axioms ConcreteForest.RandomColumn.StandardWorld.open_basis
#print axioms ConcreteForest.RandomColumn.StandardWorld.price_window
#print axioms ConcreteForest.RandomColumn.StandardWorld.price_zero
#print axioms ConcreteForest.RandomColumn.Ruler.balanced_union
#print axioms ConcreteForest.RandomColumn.Ruler.borel_price
#print axioms ConcreteForest.RandomColumn.Ruler.price_difference
#print axioms ConcreteForest.RandomColumn.StandardWorld.grid_val
#print axioms ConcreteForest.RandomColumn.StandardWorld.grid_all
#print axioms ConcreteForest.RandomColumn.StandardWorld.unitCode.digit_eq
#print axioms ConcreteForest.RandomColumn.StandardWorld.unitCode.entry
#print axioms ConcreteForest.RandomColumn.StandardWorld.unitCode.cap
#print axioms ConcreteForest.RandomColumn.StandardWorld.unitCode.compare
#print axioms ConcreteForest.RandomColumn.StandardWorld.unitCode.read_entry
#print axioms ConcreteForest.RandomColumn.remove_mesh_error
#print axioms ConcreteForest.RandomColumn.StandardWorld.unitCode.endpoint_le
#print axioms ConcreteForest.RandomColumn.StandardWorld.unitCode.value_le_of
#print axioms ConcreteForest.RandomColumn.StandardWorld.unitCode.endpoint_lower
#print axioms ConcreteForest.RandomColumn.StandardWorld.unitCode.bounds
#print axioms ConcreteForest.RandomColumn.StandardWorld.unitCode.enclosure
#print axioms ConcreteForest.RandomColumn.StandardWorld.unitCode.value_eq
#print axioms ConcreteForest.RandomColumn.StandardWorld.unitCode.positive
#print axioms ConcreteForest.RandomColumn.StandardWorld.unitCode.order
#print axioms ConcreteForest.RandomColumn.StandardWorld.unitCode.sum
#print axioms ConcreteForest.RandomColumn.StandardWorld.floor_unit
#print axioms ConcreteForest.RandomColumn.Ruler.ratio_zero
#print axioms ConcreteForest.RandomColumn.Ruler.price_digit
#print axioms ConcreteForest.RandomColumn.price_function
#print axioms ConcreteForest.RandomColumn.price_relation
#print axioms ConcreteForest.RandomColumn.Ruler.price_function_exists
#print axioms ConcreteForest.RandomColumn.Ruler.price_function_read
#print axioms ConcreteForest.RandomColumn.StandardWorld.price_atom
#print axioms ConcreteForest.RandomColumn.Ruler.write_borel_law
#print axioms ConcreteForest.RandomColumn.StandardWorld.agrees.zero
#print axioms ConcreteForest.RandomColumn.Ruler.of_outer_zero
#print axioms ConcreteForest.RandomColumn.unit_identity
#print axioms ConcreteForest.RandomColumn.StandardWorld.unit_one
#print axioms ConcreteForest.RandomColumn.read_law
#print axioms ConcreteForest.RandomColumn.StandardWorld.borel_window
#print axioms ConcreteForest.RandomColumn.LawReading.bounds
#print axioms ConcreteForest.RandomColumn.LawReading.space
#print axioms ConcreteForest.RandomColumn.LawReading.subtract
#print axioms ConcreteForest.RandomColumn.LawReading.probability
#print axioms ConcreteForest.RandomColumn.restrict_law
#print axioms ConcreteForest.RandomColumn.Ruler.digit_order
#print axioms ConcreteForest.RandomColumn.Ruler.price_order
#print axioms ConcreteForest.RandomColumn.LawReading.coded
#print axioms ConcreteForest.RandomColumn.LawReading.open_bound
#print axioms ConcreteForest.RandomColumn.LawReading.borel_bound
#print axioms ConcreteForest.RandomColumn.LawReading.agreement
#print axioms ConcreteForest.RandomColumn.collect_cheap
#print axioms ConcreteForest.RandomColumn.StandardWorld.closed_point
#print axioms ConcreteForest.RandomColumn.StandardWorld.agrees.diffuse
#print axioms ConcreteForest.RandomColumn.StandardWorld.agrees.unique
#print axioms ConcreteForest.RandomColumn.Ruler.read_borel_law
#print axioms ConcreteForest.RandomColumn.Ruler.unique_borel_law
#print axioms ConcreteForest.RandomColumn.Ruler.law_equivalence
#print axioms ConcreteForest.RandomColumn.Ruler.outerZero_iff
#print axioms ConcreteForest.RandomColumn.top_iff_reflected
#print axioms ConcreteForest.RandomColumn.Ruler.chart_iff
#print axioms ConcreteForest.RandomColumn.Ruler.measure_break_iff
#print axioms ConcreteForest.RandomColumn.Ruler.measure_add_iff
#print axioms ConcreteForest.RandomColumn.StandardWorld.only_omega
#print axioms ConcreteForest.RandomColumn.StandardWorld.strict_of_cardinalGap
#print axioms ConcreteForest.RandomColumn.Ruler.project_spec
#print axioms ConcreteForest.RandomColumn.Ruler.project_iff
#print axioms ConcreteForest.RandomColumn.Viewer.all_coded
#print axioms ConcreteForest.RandomColumn.Viewer.project_gap
#print axioms ConcreteForest.RandomColumn.plain_project_eq
#print axioms ConcreteForest.RandomColumn.classical_projectGap_iff
#print axioms ConcreteForest.RandomColumn.ground_projectGap_iff
#print axioms ConcreteForest.RandomColumn.ReflectedGround.project
#print axioms ConcreteForest.RandomColumn.set_project_top
#print axioms ConcreteForest.RandomColumn.project_forcing
#print axioms ConcreteForest.RandomColumn.project_consistency
#print axioms ConcreteForest.RandomColumn.project_extension
#print axioms ConcreteForest.RandomColumn.countable_rows
#print axioms ConcreteForest.RandomColumn.Viewer.row_value
#print axioms ConcreteForest.RandomColumn.every_label
#print axioms ConcreteForest.RandomColumn.Viewer.label_rows
#print axioms ConcreteForest.RandomColumn.LabelRows_d.countable
#print axioms ConcreteForest.RandomColumn.LabelRows_d.cover
#print axioms ConcreteForest.RandomColumn.LabelRows_d.bound
#print axioms ConcreteForest.RandomColumn.IndexedSeparation.rows_top
#print axioms ConcreteForest.RandomColumn.set_rows_top
#print axioms ConcreteForest.RandomColumn.StandardWorld.listed_bound
#print axioms ConcreteForest.RandomColumn.StandardWorld.first_minimum
#print axioms ConcreteForest.RandomColumn.ReflectedGround.first_gap
#print axioms ConcreteForest.RandomColumn.set_first_top
#print axioms ConcreteForest.RandomColumn.first_consistency
#print axioms ConcreteForest.RandomColumn.first_extension
#print axioms ConcreteForest.RandomColumn.Digits.jump_up
#print axioms ConcreteForest.RandomColumn.Digits.jump_agree
#print axioms ConcreteForest.RandomColumn.Growth.up
#print axioms ConcreteForest.RandomColumn.CutMap.growth
#print axioms ConcreteForest.RandomColumn.growth_separation
#print axioms ConcreteForest.RandomColumn.CutMark.growth_fresh
#print axioms ConcreteForest.RandomColumn.Diagram.growth_fresh
#print axioms ConcreteForest.RandomColumn.threshold_read
#print axioms ConcreteForest.RandomColumn.charge_finite
#print axioms ConcreteForest.RandomColumn.Ink.coherent_tests
#print axioms ConcreteForest.RandomColumn.LabelFits.of_size
#print axioms ConcreteForest.RandomColumn.FitsTable.bound
#print axioms ConcreteForest.RandomColumn.FitsTable.inj
#print axioms ConcreteForest.RandomColumn.layout_estimate
#print axioms ConcreteForest.RandomColumn.promise_estimate
#print axioms ConcreteForest.RandomColumn.slot_estimate
#print axioms ConcreteForest.RandomColumn.item_estimate
#print axioms ConcreteForest.RandomColumn.mark_estimate
#print axioms ConcreteForest.RandomColumn.diagram_estimate
#print axioms ConcreteForest.RandomColumn.witness_estimate
#print axioms ConcreteForest.RandomColumn.continuum_enough
#print axioms ConcreteForest.RandomColumn.Prep.read_join_inside
#print axioms ConcreteForest.RandomColumn.Prep.short_join
#print axioms ConcreteForest.RandomColumn.Prep.select_any
#print axioms ConcreteForest.RandomColumn.positive_ordinary_test
#print axioms ConcreteForest.RandomColumn.high_member
#print axioms ConcreteForest.RandomColumn.HighMember.relabel
#print axioms ConcreteForest.RandomColumn.WideOrder.fixed_part
#print axioms ConcreteForest.RandomColumn.WideOrder.no_high_null
#print axioms ConcreteForest.RandomColumn.WideOrder.covered_null
#print axioms ConcreteForest.RandomColumn.WideOrder.excludes_cover
#print axioms ConcreteForest.RandomColumn.ExcludesCover.rename
#print axioms ConcreteForest.RandomColumn.cover_size
#print axioms ConcreteForest.RandomColumn.cover_excluded
#print axioms ConcreteForest.RandomColumn.Prep.read_tag
#print axioms ConcreteForest.RandomColumn.tag_values_exhaust
#print axioms ConcreteForest.RandomColumn.ReadsEveryReal.rename
#print axioms ConcreteForest.RandomColumn.set_reads_all
#print axioms ConcreteForest.RandomColumn.tag_lists
#print axioms ConcreteForest.RandomColumn.no_listing
#print axioms ConcreteForest.RandomColumn.NoListing.rename
#print axioms ConcreteForest.RandomColumn.set_no_listing
#print axioms ConcreteForest.RandomColumn.NoListing.internal
#print axioms ConcreteForest.RandomColumn.ExcludesCover.internal
#print axioms ConcreteForest.RandomColumn.Viewer.pair_value
#print axioms ConcreteForest.RandomColumn.Viewer.pair_table
#print axioms ConcreteForest.RandomColumn.oneReal_hit
#print axioms ConcreteForest.RandomColumn.oneReal_functional
#print axioms ConcreteForest.RandomColumn.size_by_relation
#print axioms ConcreteForest.RandomColumn.ReadsEveryReal.internal
#print axioms ConcreteForest.RandomColumn.set_cover_window
#print axioms ConcreteForest.RandomColumn.Ruler.single_cover
#print axioms ConcreteForest.RandomColumn.Ruler.scatter_cover
#print axioms ConcreteForest.RandomColumn.StandardWorld.cover_data
#print axioms ConcreteForest.RandomColumn.StandardWorld.cardinal_maps
#print axioms ConcreteForest.RandomColumn.StandardWorld.into_hartogs
#print axioms ConcreteForest.RandomColumn.StandardWorld.above_hartogs
#print axioms ConcreteForest.RandomColumn.StandardWorld.cardinal_sub
#print axioms ConcreteForest.RandomColumn.Ruler.cover_size
#print axioms ConcreteForest.RandomColumn.ReflectedGround.high_gap
#print axioms ConcreteForest.RandomColumn.set_high_top
#print axioms ConcreteForest.RandomColumn.high_consistency
#print axioms ConcreteForest.RandomColumn.high_extension
#print axioms ConcreteForest.RandomColumn.wordBit_meas
#print axioms ConcreteForest.RandomColumn.inputWord_rebase
#print axioms ConcreteForest.RandomColumn.inputWord_low
#print axioms ConcreteForest.RandomColumn.inputWord_eq
#print axioms ConcreteForest.RandomColumn.inputWord_test
#print axioms ConcreteForest.RandomColumn.inputWord_window
#print axioms ConcreteForest.RandomColumn.guardEvent_meas
#print axioms ConcreteForest.RandomColumn.guardEvent_le
#print axioms ConcreteForest.RandomColumn.BoundedHull.guard_avoids
#print axioms ConcreteForest.RandomColumn.vacant_word
#print axioms ConcreteForest.RandomColumn.Prep.random_word
#print axioms ConcreteForest.RandomColumn.PositiveArray.rename
#print axioms ConcreteForest.RandomColumn.positive_array
#print axioms ConcreteForest.RandomColumn.guard_count
#print axioms ConcreteForest.RandomColumn.set_positive_array
#print axioms ConcreteForest.RandomColumn.guard_lists
#print axioms ConcreteForest.RandomColumn.PositiveArray.internal
#print axioms ConcreteForest.RandomColumn.set_guard_window
#print axioms ConcreteForest.RandomColumn.StandardWorld.guard_bound
#print axioms ConcreteForest.RandomColumn.StandardWorld.second_minimum
#print axioms ConcreteForest.RandomColumn.second_extension
#print axioms ConcreteForest.RandomColumn.tags_over_guards
#print axioms ConcreteForest.RandomColumn.set_height_window
#print axioms ConcreteForest.RandomColumn.StandardWorld.step_size
#print axioms ConcreteForest.RandomColumn.StandardWorld.height_bound
#print axioms ConcreteForest.RandomColumn.StandardWorld.height_eq
#print axioms ConcreteForest.RandomColumn.ReflectedGround.spectrum
#print axioms ConcreteForest.RandomColumn.cover_index_count
#print axioms ConcreteForest.RandomColumn.set_spectrum_top
#print axioms ConcreteForest.RandomColumn.spectrum_consistency
#print axioms ConcreteForest.RandomColumn.spectrum_extension
#print axioms ConcreteForest.RandomColumn.set_covered_null
#print axioms ConcreteForest.RandomColumn.set_small_intersection
#print axioms ConcreteForest.RandomColumn.oneReal_cut
#print axioms ConcreteForest.RandomColumn.set_small_union
#print axioms ConcreteForest.RandomColumn.Digits.major_iff
#print axioms ConcreteForest.RandomColumn.DomList.witness
#print axioms ConcreteForest.RandomColumn.Prep.ReadDigits.growth
#print axioms ConcreteForest.RandomColumn.Prep.mark_bound
#print axioms ConcreteForest.RandomColumn.high_bound
#print axioms ConcreteForest.RandomColumn.WideOrder.no_dom
#print axioms ConcreteForest.RandomColumn.Digits.rename_major
#print axioms ConcreteForest.RandomColumn.NoDom.rename
#print axioms ConcreteForest.RandomColumn.set_no_dom
#print axioms ConcreteForest.RandomColumn.Digits.leStar_major
#print axioms ConcreteForest.RandomColumn.Digits.major_local
#print axioms ConcreteForest.RandomColumn.NoDom.escape
#print axioms ConcreteForest.RandomColumn.NoDom.internal
#print axioms ConcreteForest.RandomColumn.hartogs_successor
#print axioms ConcreteForest.RandomColumn.list_index_lower
#print axioms ConcreteForest.RandomColumn.lower_dom_mono
#print axioms ConcreteForest.RandomColumn.Viewer.full_spectrum
#print axioms ConcreteForest.RandomColumn.set_measure_separation
#print axioms ConcreteForest.RandomColumn.paper_consistency
#print axioms ConcreteForest.RandomColumn.recover_chart_statement
#print axioms ConcreteForest.RandomColumn.set_chart_separation
#print axioms ConcreteForest.RandomColumn.paper_extension
#print axioms ConcreteForest.RandomColumn.joint_paper_consistency
#print axioms ConcreteForest.RandomColumn.CutMark.padded_fresh_of
#print axioms ConcreteForest.RandomColumn.LabelRows_d.bound_infinite
#print axioms ConcreteForest.RandomColumn.cover_window_of
#print axioms ConcreteForest.RandomColumn.guard_window_of
#print axioms ConcreteForest.RandomColumn.height_window_of
#print axioms ConcreteForest.RandomColumn.Ruler.window_spectrum
#print axioms ConcreteForest.RandomColumn.measure_separation_of
#print axioms ConcreteForest.RandomColumn.chart_separation_of
#print axioms ConcreteForest.RandomColumn.History.side_step
#print axioms ConcreteForest.RandomColumn.Prep.side_thread
#print axioms ConcreteForest.RandomColumn.Prep.side_play
#print axioms ConcreteForest.RandomColumn.Prep.side_meet
#print axioms ConcreteForest.RandomColumn.Prep.side_stable
#print axioms ConcreteForest.RandomColumn.Boxes.step
#print axioms ConcreteForest.RandomColumn.Boxes.refine
#print axioms ConcreteForest.RandomColumn.Boxes.reflect
#print axioms ConcreteForest.RandomColumn.Boxes.find
#print axioms ConcreteForest.RandomColumn.Boxes.add_base
#print axioms ConcreteForest.RandomColumn.Boxes.below_spec
#print axioms ConcreteForest.RandomColumn.Boxes.le_below
#print axioms ConcreteForest.RandomColumn.Boxes.below_mono
#print axioms ConcreteForest.RandomColumn.Boxes.Local.narrow
#print axioms ConcreteForest.RandomColumn.Boxes.Local.true_of
#print axioms ConcreteForest.RandomColumn.Boxes.Local.compl
#print axioms ConcreteForest.RandomColumn.Boxes.Local.inf
#print axioms ConcreteForest.RandomColumn.Boxes.Local.sup
#print axioms ConcreteForest.RandomColumn.Boxes.Local.iSup
#print axioms ConcreteForest.RandomColumn.Boxes.Local.iInf
#print axioms ConcreteForest.RandomColumn.Boxes.Local.compare
#print axioms ConcreteForest.RandomColumn.Boxes.Local.lift
#print axioms ConcreteForest.RandomColumn.Boxes.steady_dense
#print axioms ConcreteForest.RandomColumn.Boxes.steady_many
#print axioms ConcreteForest.RandomColumn.ChainBounds.meet_countable
#print axioms ConcreteForest.RandomColumn.Charged.strict_real
#print axioms ConcreteForest.RandomColumn.Charged.on_cone
#print axioms ConcreteForest.RandomColumn.Boxes.of_constant
#print axioms ConcreteForest.RandomColumn.Boxes.decide_one
#print axioms ConcreteForest.RandomColumn.Boxes.decide_row
#print axioms ConcreteForest.RandomColumn.Boxes.uniform_old
#print axioms ConcreteForest.RandomColumn.Boxes.Uniform.read
#print axioms ConcreteForest.RandomColumn.RealFamily.null_dense
#print axioms ConcreteForest.RandomColumn.onto_indices
#print axioms ConcreteForest.RandomColumn.set_covered_at
#print axioms ConcreteForest.RandomColumn.Boxes.part_member
#print axioms ConcreteForest.RandomColumn.Boxes.Uniform.pick
#print axioms ConcreteForest.RandomColumn.Boxes.Uniform.detect
#print axioms ConcreteForest.RandomColumn.Boxes.push_valid
#print axioms ConcreteForest.RandomColumn.Boxes.LawAt.valid
#print axioms ConcreteForest.RandomColumn.Boxes.LawAt.narrow
#print axioms ConcreteForest.RandomColumn.Boxes.Uniform.read_law
#print axioms ConcreteForest.RandomColumn.Boxes.ReadRow.hit
#print axioms ConcreteForest.RandomColumn.Boxes.ReadRow.level
#print axioms ConcreteForest.RandomColumn.Boxes.ReadRow.cover
#print axioms ConcreteForest.RandomColumn.Boxes.Uniform.down_null
#print axioms ConcreteForest.RandomColumn.Boxes.Uniform.down_cut
#print axioms ConcreteForest.RandomColumn.Boxes.push_haar
#print axioms ConcreteForest.RandomColumn.Boxes.Uniform.down_haar
#print axioms ConcreteForest.RandomColumn.Boxes.Uniform.up_null
#print axioms ConcreteForest.RandomColumn.Boxes.ReadRow.envelope
#print axioms ConcreteForest.RandomColumn.Boxes.below_join
#print axioms ConcreteForest.RandomColumn.Boxes.part_union
#print axioms ConcreteForest.RandomColumn.Boxes.envelope_cover
#print axioms ConcreteForest.RandomColumn.Boxes.Uniform.envelopes
#print axioms ConcreteForest.RandomColumn.Boxes.envelope_sub
#print axioms ConcreteForest.RandomColumn.Boxes.Uniform.old_union
#print axioms ConcreteForest.RandomColumn.Boxes.Uniform.covered
#print axioms ConcreteForest.RandomColumn.Boxes.Uniform.universal
#print axioms ConcreteForest.RandomColumn.Boxes.Uniform.positive
#print axioms ConcreteForest.RandomColumn.Boxes.Uniform.ordinary
#print axioms ConcreteForest.RandomColumn.Boxes.proper
#print axioms ConcreteForest.RandomColumn.Boxes.Uniform.indexed
#print axioms ConcreteForest.RandomColumn.Boxes.Uniform.reads
#print axioms ConcreteForest.RandomColumn.ExcludesCover.smaller
#print axioms ConcreteForest.RandomColumn.Boxes.Uniform.excludes
#print axioms ConcreteForest.RandomColumn.Boxes.canonical
#print axioms ConcreteForest.RandomColumn.Digits.major_up
#print axioms ConcreteForest.RandomColumn.NoDom.smaller
#print axioms ConcreteForest.RandomColumn.Boxes.Uniform.no_dom
#print axioms ConcreteForest.RandomColumn.PositiveArray.no_listing
#print axioms ConcreteForest.RandomColumn.PartialMatching.ext_graph
#print axioms ConcreteForest.RandomColumn.PartialMatching.chain
#print axioms ConcreteForest.RandomColumn.PartialMatching.fresh
#print axioms ConcreteForest.RandomColumn.PartialMatching.extend
#print axioms ConcreteForest.RandomColumn.PartialMatching.domain
#print axioms ConcreteForest.RandomColumn.PartialMatching.range_dense
#print axioms ConcreteForest.RandomColumn.PartialMatching.bound
#print axioms ConcreteForest.RandomColumn.first_count
#print axioms ConcreteForest.RandomColumn.small_side_size
#print axioms ConcreteForest.RandomColumn.guard_le_cover
#print axioms ConcreteForest.RandomColumn.large_side_size
#print axioms ConcreteForest.RandomColumn.matchValue.total
#print axioms ConcreteForest.RandomColumn.matchValue.unique
#print axioms ConcreteForest.RandomColumn.WeightedRows.entry
#print axioms ConcreteForest.RandomColumn.WeightedRows.covers
#print axioms ConcreteForest.RandomColumn.WeightedRows.internal
#print axioms ConcreteForest.RandomColumn.spectrum_uniform
#print axioms ConcreteForest.RandomColumn.spectrum_indexed
#print axioms ConcreteForest.RandomColumn.spectrum_positive
#print axioms ConcreteForest.RandomColumn.spectrum_names
#print axioms ConcreteForest.RandomColumn.spectrum_size
#print axioms ConcreteForest.RandomColumn.spectrum_excludes
#print axioms ConcreteForest.RandomColumn.spectrum_no_dom
#print axioms ConcreteForest.RandomColumn.spectrum_no_listing
#print axioms ConcreteForest.RandomColumn.Boxes.splits
#print axioms ConcreteForest.RandomColumn.spectrum_splits
#print axioms ConcreteForest.RandomColumn.spectrum_first_rows
#print axioms ConcreteForest.RandomColumn.spectrum_second_rows
#print axioms ConcreteForest.RandomColumn.product_listed
#print axioms ConcreteForest.RandomColumn.product_guard
#print axioms ConcreteForest.RandomColumn.product_height
#print axioms ConcreteForest.RandomColumn.product_cover
#print axioms ConcreteForest.RandomColumn.ReflectedGround.product_measure
#print axioms ConcreteForest.RandomColumn.ReflectedGround.product_minimum
#print axioms ConcreteForest.RandomColumn.product_project_top
#print axioms ConcreteForest.RandomColumn.product_minimum_top
#print axioms ConcreteForest.RandomColumn.product_measure_top
#print axioms ConcreteForest.RandomColumn.product_chart_top
#print axioms ConcreteForest.RandomColumn.spectrum_forcing
#print axioms ConcreteForest.RandomColumn.ReflectedGround.product_theory
#print axioms ConcreteForest.RandomColumn.haarRows_visible
#print axioms ConcreteForest.RandomColumn.haarRows_value
#print axioms ConcreteForest.RandomColumn.RealFamily.intersection_eq
#print axioms ConcreteForest.RandomColumn.spectrum_intersection
#print axioms ConcreteForest.RandomColumn.spectrum_intersection_internal
#print axioms ConcreteForest.RandomColumn.spectrum_slice_top
#print axioms ConcreteForest.RandomColumn.StandardWorld.empty_outer
#print axioms ConcreteForest.RandomColumn.StandardWorld.scatter_test
#print axioms ConcreteForest.RandomColumn.Ruler.slice_test
#print axioms ConcreteForest.RandomColumn.Ruler.slice_singletons
#print axioms ConcreteForest.RandomColumn.StandardWorld.read_slice
#print axioms ConcreteForest.RandomColumn.ReflectedGround.name_evaluation
#print axioms ConcreteForest.RandomColumn.ReflectedGround.quotient_wf
#print axioms ConcreteForest.RandomColumn.ReflectedGround.quotient_satisfies
#print axioms ConcreteForest.RandomColumn.ReflectedGround.quotient_spectrum
#print axioms ConcreteForest.RandomColumn.StandardWorld.last_two
#print axioms ConcreteForest.RandomColumn.Ruler.spectrum_families
#print axioms ConcreteForest.RandomColumn.ground_spectrum_anchor
#print axioms ConcreteForest.RandomColumn.ReflectedGround.spectrum_anchor
#print axioms ConcreteForest.RandomColumn.spectrum_anchor_model
#print axioms ConcreteForest.RandomColumn.relative_to_spectrum_anchor
#print axioms ConcreteForest.RandomColumn.spectrum_ground_consistency
#print axioms ConcreteForest.RandomColumn.spectrum_anchor_iff
#print axioms ConcreteForest.RandomColumn.full_spectrum_extension
#print axioms ConcreteForest.RandomColumn.full_spectrum_consistency
#print axioms ConcreteForest.RandomColumn.full_paper_consistency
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
