import InfinitaryCombinatorics.MAD.DetectionBound
import InfinitaryCombinatorics.MAD.BlockPresentation

/-!
# Universal detection of positive traces

Fix the tests before choosing the Fσ ideal, the almost disjoint family,
the finite-to-one map or the domain. The ordinary detection problem is
recovered using Fin, the empty family and the identity. The same cuts
that give the ordinary upper bound work simultaneously for every input.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set Cardinal Invariants MADTheory

def UniversallyDetectsChain (D : ℕ → Set ℕ) (C : Set (Set ℕ)) : Prop :=
  (∀ c ∈ C, (chainPIdeal D).Small (· ∈ c)) ∧
    ∀ (J : SetIdeal ℕ) (A : Set (Set ℕ)) (p : ℕ → ℕ) (Y : Set ℕ),
      Admissible J → FSigma J → ADMod J A → FiniteToOne p →
        ((∃ Z ⊆ Y, Positive (generatedMod J A) Z ∧ (chainPIdeal D).Small (· ∈ p '' Z)) ↔
          ∃ c ∈ C, Positive (generatedMod J A) (Y ∩ p ⁻¹' c))

variable {D : ℕ → Set ℕ} {C : Set (Set ℕ)}

theorem UniversallyDetectsChain.detectsChain (h : UniversallyDetectsChain D C) :
    DetectsChain D C := by
  refine ⟨h.1,fun s inf small => ?_⟩
  let J := PcfProject.Ideal.finiteSet ℕ
  have hj : Admissible J := ⟨PcfProject.Ideal.finiteSet_isProper,fun _ => finite_singleton _⟩
  have ha : ADMod J ∅ := ⟨fun _ m => False.elim m,fun _ m => False.elim m⟩
  have eq : generatedMod J ∅ = J :=
    generatedMod_eq_of_smallFamily (fun _ m => False.elim m)
  have test := h.2 J ∅ id s hj finiteSet_presentation.fsigma ha (fun _ fin => fin)
  rw [eq] at test
  have hs : (chainPIdeal D).Small (· ∈ id '' s) := by simpa using small
  obtain ⟨c,mem,hit⟩ := test.mp ⟨s,Subset.rfl,inf,hs⟩
  exact ⟨c,mem,hit⟩

/-- Any unbounded family yields one system of tests for all the domains. -/
theorem universal_chain_cuts {X : Type} (dec : Antitone D) (f : X → ℕ → ℕ)
    (unb : ∀ g : ℕ → ℕ, ∃ i, {n | g n < f i n}.Infinite) :
    UniversallyDetectsChain D (range fun i => chainCut D (f i)) := by
  constructor
  · rintro _ ⟨i,rfl⟩
    exact chainCut_small dec (f i)
  intro J A p Y hj fs ha hp
  rw [ha.detect_chain hj fs hp dec f unb Y]
  constructor
  · rintro ⟨i,hit⟩
    exact ⟨_,mem_range_self i,hit⟩
  rintro ⟨_,⟨i,rfl⟩,hit⟩
  exact ⟨i,hit⟩

theorem universal_detection_upper (dec : Antitone D) :
    ∃ C, UniversallyDetectsChain D C ∧ #C ≤ boundingNumber := by
  obtain ⟨F,unb,size⟩ := (show boundingNumber ∈ unboundedCardinals from
    csInf_mem unboundedCardinals_nonempty)
  have large (g : ℕ → ℕ) : ∃ i : F, {n | g n < i.val n}.Infinite := by
    by_contra miss
    apply unb
    refine ⟨g,fun f hf => ?_⟩
    have fin : {n | g n < f n}.Finite :=
      Classical.byContradiction fun inf => miss ⟨⟨f,hf⟩,inf⟩
    obtain ⟨N,upper⟩ := fin.bddAbove
    exact ⟨N+1,fun n hn => le_of_not_gt fun lt => Nat.not_succ_le_self N (hn.trans (upper lt))⟩
  exact ⟨_,universal_chain_cuts dec (fun i : F => i.val) large,mk_range_le.trans_eq size⟩

theorem UniversallyDetectsChain.boundingNumber_le (h : UniversallyDetectsChain D C)
    (dec : Antitone D) (gap : ∀ n, ∃ m > n, (D n \ D m).Infinite) :
    boundingNumber ≤ #C := by
  rw [← (chain_detection_minimum dec gap).1]
  exact minimumSize_le h.detectsChain

/-- Universal detection has exactly the same minimum as ordinary detection
when the decreasing chain never stabilizes modulo finite sets. -/
theorem universal_detection_minimum (dec : Antitone D)
    (gap : ∀ n, ∃ m > n, (D n \ D m).Infinite) :
    minimumSize (UniversallyDetectsChain D) = boundingNumber ∧
      ∃ C, UniversallyDetectsChain D C ∧ #C = boundingNumber := by
  obtain ⟨B,detect,size⟩ := universal_detection_upper dec
  obtain ⟨C,hc,eq⟩ := minimumSize_attained (P := UniversallyDetectsChain D) ⟨B,detect⟩
  have exactSize := le_antisymm ((minimumSize_le detect).trans size)
    ((hc.boundingNumber_le dec gap).trans_eq eq)
  exact ⟨exactSize,C,hc,eq.trans exactSize⟩

/-- Finite-to-one pullback preserves the finite error at a stable level. -/
theorem universal_detection_stable (dec : Antitone D) {n : ℕ}
    (stable : ∀ m > n, (D n \ D m).Finite) : UniversallyDetectsChain D {D n} := by
  have tests := (chain_detection_stable dec stable).1
  refine ⟨tests,fun J A p Y hj _ _ hp => ?_⟩
  constructor
  · rintro ⟨Z,sub,pos,small⟩
    refine ⟨D n,mem_singleton _,fun miss => pos ?_⟩
    have fin := hp _ ((chainPIdeal_small D _).mp small n)
    apply (generatedMod J A).subset_small
      ((generatedMod J A).union_small miss (le_generatedMod J A _ (hj.finite_small fin)))
    intro x hx
    by_cases m : p x ∈ D n
    · exact Or.inl ⟨sub hx,m⟩
    exact Or.inr ⟨mem_image_of_mem p hx,m⟩
  rintro ⟨c,mem,hit⟩
  refine ⟨Y ∩ p ⁻¹' c,inter_subset_left,hit,?_⟩
  apply (chainPIdeal D).subset_small (tests c mem)
  rintro _ ⟨x,hx,rfl⟩
  exact hx.2

end InfinitaryCombinatorics.SetIdeal
