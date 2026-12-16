import InfinitaryCombinatorics.MAD.WeakTightTest

/-!
# Strong tightness and the precise hitting tests

Brendle–Guzmán–Hrušák–Raghavan, arXiv:2206.14936,
Definition 18(1–3) and Lemma 20(1–2). The conclusion of the
strong test demands one point in *each* row, not infinitely many.
In the ordinary positive-set test the two formulations agree.

These notions are for ideals of subsets of ℕ, not for a family of
eventually different functions.
-/

namespace InfinitaryCombinatorics
open Set

namespace SetIdeal
variable {I J : SetIdeal ℕ}

/-- The one-point form of tightness for positive tests. -/
def TightIdeal (I : SetIdeal ℕ) : Prop :=
  ∀ X : ℕ → Set ℕ, (∀ n, Positive I (X n)) →
    ∃ b : Set ℕ, I.Small (· ∈ b) ∧ ∀ n, (X n ∩ b).Nonempty

/-- Rows are infinite, but need not be positive. An old small set can
almost contain only finitely many rows, counted with multiplicity. -/
def StrongTest (I : SetIdeal ℕ) (X : ℕ → Set ℕ) : Prop :=
  (∀ n, (X n).Infinite) ∧
    ∀ b : Set ℕ, I.Small (· ∈ b) → {n | AlmostSubset (X n) b}.Finite

def StronglyTight (I : SetIdeal ℕ) : Prop :=
  ∀ X, StrongTest I X → ∃ b : Set ℕ, I.Small (· ∈ b) ∧ ∀ n, (X n ∩ b).Nonempty

theorem StrongTest.of_positive (hi : Admissible I) {X : ℕ → Set ℕ}
    (h : ∀ n, Positive I (X n)) : StrongTest I X := by
  refine ⟨fun n fin => h n (hi.finite_small fin),fun b hb => finite_empty.subset ?_⟩
  intro n hn
  apply False.elim
  apply h n
  apply I.subset_small (I.union_small hb (hi.finite_small (show (X n \ b).Finite from hn)))
  intro x hx
  exact or_iff_not_imp_left.mpr (fun h => ⟨hx,h⟩)

theorem StronglyTight.tight (h : StronglyTight I) (hi : Admissible I) : TightIdeal I :=
  fun X hx => h X (StrongTest.of_positive hi hx)

/-- Enumerate every tail of every test; no repetition trick is
assumed valid for the stronger test with possibly small rows. -/
theorem TightIdeal.infinite_hits (h : TightIdeal I) (hi : Admissible I)
    {X : ℕ → Set ℕ} (hx : ∀ n, Positive I (X n)) :
    ∃ b : Set ℕ, I.Small (· ∈ b) ∧ ∀ n, (X n ∩ b).Infinite := by
  let Y (m : ℕ) := X (Nat.unpair m).1 \ Iic (Nat.unpair m).2
  have hy (m : ℕ) : Positive I (Y m) := by
    intro sm
    apply hx (Nat.unpair m).1
    apply I.subset_small (I.union_small sm (hi.finite_small (finite_Iic (Nat.unpair m).2)))
    intro x hx
    exact or_iff_not_imp_right.mpr (fun out => ⟨hx,out⟩)
  obtain ⟨b,hb,hit⟩ := h Y hy
  refine ⟨b,hb,fun n fin => ?_⟩
  obtain ⟨k,hk⟩ := fin.bddAbove
  have good := hit (Nat.pair n k)
  simp only [Y,Nat.unpair_pair] at good
  obtain ⟨x,⟨hx,late⟩,xb⟩ := good
  exact late (hk (show x ∈ X n ∩ b from ⟨hx,xb⟩))

theorem TightIdeal.weak (h : TightIdeal I) (hi : Admissible I) : WeakTightIdeal I := by
  intro X hx
  obtain ⟨b,hb,hit⟩ := h.infinite_hits hi hx
  exact ⟨b,hb,infinite_univ.mono (fun n _ => hit n)⟩

theorem ShelahSteprans.tightIdeal (h : ShelahSteprans I) : TightIdeal I := by
  intro X hx
  obtain ⟨b,hb,hit⟩ := h.infinite_hits X hx
  exact ⟨b,hb,fun n => (hit n).nonempty⟩

theorem TightIdeal.of_katetov (h : TightIdeal I) (hk : Katetov I J) : TightIdeal J := by
  obtain ⟨f,hf⟩ := hk
  intro X hx
  obtain ⟨b,hb,hit⟩ := h (fun n => f '' X n)
    (fun n => katetovMap_iff_image.mp hf (X n) (hx n))
  refine ⟨f ⁻¹' b,hf b hb,fun n => ?_⟩
  obtain ⟨_,⟨x,hx,rfl⟩,mem⟩ := hit n
  exact ⟨x,hx,mem⟩

/-- Finite-to-one is needed for the direct image argument on
strong tests; Katětov maps alone do not ensure infinite images. -/
theorem StrongTest.image {f : ℕ → ℕ} (fin : FiniteToOne f) (hf : KatetovMap I J f)
    {X : ℕ → Set ℕ} (hx : StrongTest J X) : StrongTest I (fun n => f '' X n) := by
  refine ⟨fun n e => hx.1 n ((fin _ e).subset (subset_preimage_image _ _)),
    fun b hb => (hx.2 _ (hf b hb)).subset ?_⟩
  intro n hn
  exact (fin _ (show (f '' X n \ b).Finite from hn)).subset
    (fun x h => ⟨mem_image_of_mem _ h.1,h.2⟩)

theorem StronglyTight.of_kb (h : StronglyTight I) (hk : KatetovBlass I J) :
    StronglyTight J := by
  obtain ⟨f,fin,hf⟩ := hk
  intro X hx
  obtain ⟨b,hb,hit⟩ := h _ (hx.image fin hf)
  refine ⟨f ⁻¹' b,hf b hb,fun n => ?_⟩
  obtain ⟨_,⟨x,hx,rfl⟩,mem⟩ := hit n
  exact ⟨x,hx,mem⟩

end SetIdeal

namespace MADTheory
open SetIdeal
variable {A : Set (Set ℕ)}

theorem tight_ideal_iff (ha : R0.AlmostDisjoint A) :
    Tight A ↔ TightIdeal (generatedIdeal A) := by
  refine ⟨fun h X hx => ?_,fun h => ⟨ha,fun _ hx => h.infinite_hits
    (generated_admissible ha) hx⟩⟩
  obtain ⟨b,hb,hit⟩ := h.2 X hx
  exact ⟨b,hb,fun n => (hit n).nonempty⟩

theorem tight_of_strong (ha : R0.AlmostDisjoint A) (h : StronglyTight (generatedIdeal A)) :
    Tight A := (tight_ideal_iff ha).mpr (h.tight (generated_admissible ha))

end MADTheory
end InfinitaryCombinatorics
