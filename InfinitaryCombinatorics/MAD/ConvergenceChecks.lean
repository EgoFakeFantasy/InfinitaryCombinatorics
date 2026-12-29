import InfinitaryCombinatorics.MAD.ConvergenceLocus
import InfinitaryCombinatorics.MAD.TraceRestriction
import InfinitaryCombinatorics.Invariants.SplittingCore

/-!
# Splitting tests for convergence classes

An infinite witness inside a homogeneous set fixes the side of every test
that contains the witness modulo finite error. The tests may be chosen
separately for each prospective limit. Pulling the tests back along a
finite-to-one map preserves the bound on their number.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Cardinal Topology TopologicalSpace

/-- On sets split by none of C, an infinite subset in R certifies membership in R. -/
def Checks (C R : Set (Set ℕ)) : Prop :=
  ∀ s : Set ℕ, s.Infinite → (∀ c ∈ C, ¬ R0.Splits c s) →
    (∃ t ⊆ s, t.Infinite ∧ t ∈ R) → s ∈ R

variable {C R : Set (Set ℕ)} {f : ℕ → ℕ}

private theorem almost_of_unsplit {s t c : Set ℕ} (sub : t ⊆ s) (inf : t.Infinite)
    (yes : AlmostSubset t c) (no : ¬ R0.Splits c s) : AlmostSubset s c := by
  change (s \ c).Finite
  exact not_infinite.mp fun neg =>
    no ⟨((almostSubset_of_subset sub).inter yes).infinite inf,neg⟩

/-- The checked class is pulled back by direct image of the index set.
No closure property of R is needed. -/
theorem Checks.pullback (h : Checks C R) (hf : FiniteToOne f) :
    Checks (Set.preimage f '' C) {s | f '' s ∈ R} := by
  have large {s : Set ℕ} (inf : s.Infinite) : (f '' s).Infinite :=
    fun fin => inf ((hf _ fin).subset (subset_preimage_image f s))
  rintro s hs homogeneous ⟨t,sub,inf,mem⟩
  refine h (f '' s) (large hs) ?_ ⟨f '' t,image_mono sub,large inf,mem⟩
  intro c hc split
  apply homogeneous _ (mem_image_of_mem (Set.preimage f) hc)
  constructor
  · intro fin
    apply split.1
    rw [← image_inter_preimage]
    exact fin.image f
  · intro fin
    apply split.2
    rw [← image_sdiff_preimage]
    exact fin.image f

theorem Checks.pullback_bound {κ : Cardinal.{0}} (h : Checks C R)
    (size : #C ≤ κ) (hf : FiniteToOne f) :
    ∃ B : Set (Set ℕ), #B ≤ κ ∧ Checks B {s | f '' s ∈ R} :=
  ⟨Set.preimage f '' C,mk_image_le.trans size,h.pullback hf⟩

theorem Checks.restrictAlong {J : SetIdeal ℕ}
    (h : Checks C {s : Set ℕ | J.Small (· ∈ s)}) (hf : FiniteToOne f) :
    Checks (Set.preimage f '' C) {s : Set ℕ | (J.restrictAlong f).Small (· ∈ s)} := by
  have eq : {s : Set ℕ | (J.restrictAlong f).Small (· ∈ s)} =
      {s : Set ℕ | J.Small (· ∈ f '' s)} := by
    ext s
    exact small_restrictAlong_iff J f s
  rw [eq]
  exact h.pullback hf

/-- No monotonicity of the tests is required. -/
theorem checks_chainPIdeal (A : ℕ → Set ℕ) :
    Checks (range A) {s : Set ℕ | (chainPIdeal A).Small (· ∈ s)} := by
  rintro s _ homogeneous ⟨t,sub,inf,mem⟩
  exact (chainPIdeal_small A s).mpr fun n => almost_of_unsplit sub inf
    ((chainPIdeal_small A t).mp mem n) (homogeneous _ (mem_range_self n))

variable {X : Type*} [TopologicalSpace X]

/-- The sets of indices along which u converges to x, including all finite sets. -/
def convergenceClass (u : ℕ → X) (x : X) : Set (Set ℕ) :=
  {s | ∀ V ∈ 𝓝 x, AlmostSubset s (u ⁻¹' V)}

theorem convergenceClass_down {u : ℕ → X} {x : X} {s t : Set ℕ}
    (ht : t ∈ convergenceClass u x) (sub : AlmostSubset s t) :
    s ∈ convergenceClass u x :=
  fun V hv => sub.trans (ht V hv)

/-- The useful checks need only lie, modulo finite sets, between inverse
images of two neighborhoods. Additional checks can be arbitrary. -/
theorem checks_convergenceClass (u : ℕ → X) (x : X)
    (base : ∀ V ∈ 𝓝 x, ∃ c ∈ C, AlmostSubset c (u ⁻¹' V) ∧
      ∃ W ∈ 𝓝 x, AlmostSubset (u ⁻¹' W) c) :
    Checks C (convergenceClass u x) := by
  rintro s _ homogeneous ⟨t,sub,inf,mem⟩ V hv
  obtain ⟨c,hc,high,W,hw,low⟩ := base V hv
  exact (almost_of_unsplit sub inf ((mem W hw).trans low) (homogeneous c hc)).trans high

theorem checks_convergenceClass_of_basis (u : ℕ → X) (x : X) {B : Set (Set X)}
    (nhds : ∀ W ∈ B, W ∈ 𝓝 x)
    (cover : ∀ V ∈ 𝓝 x, ∃ W ∈ B, AlmostSubset (u ⁻¹' W) (u ⁻¹' V)) :
    Checks (Set.preimage u '' B) (convergenceClass u x) := by
  apply checks_convergenceClass
  intro V hv
  obtain ⟨W,hw,sub⟩ := cover V hv
  exact ⟨u ⁻¹' W,mem_image_of_mem (Set.preimage u) hw,sub,W,nhds W hw,AlmostSubset.refl _⟩

theorem convergenceClass_orthogonal [T2Space X] (u : ℕ → X) {x y : X}
    (ne : x ≠ y) {s t : Set ℕ} (hs : s ∈ convergenceClass u x)
    (ht : t ∈ convergenceClass u y) : (s ∩ t).Finite := by
  apply not_infinite.mp
  intro inf
  obtain ⟨p,hp⟩ := FreeUltra.nonempty_iff.mpr inf
  have ps : p ∈ FreeUltra.shadow s :=
    FreeUltra.shadow_subset.mpr (almostSubset_of_subset inter_subset_left) hp
  have pt : p ∈ FreeUltra.shadow t :=
    FreeUltra.shadow_subset.mpr (almostSubset_of_subset inter_subset_right) hp
  have left : FreeUltra.shadow s ⊆ FreeUltra.limitLocus u x :=
    FreeUltra.shadow_subset_limitLocus.mpr hs
  have right : FreeUltra.shadow t ⊆ FreeUltra.limitLocus u y :=
    FreeUltra.shadow_subset_limitLocus.mpr ht
  exact disjoint_left.mp (FreeUltra.pairwise_disjoint_limitLocus u ne) (left ps) (right pt)

/-- A countable local basis gives a single decreasing sequence of checks. -/
theorem convergenceClass_chain [FirstCountableTopology X] (u : ℕ → X) (x : X) :
    ∃ D : ℕ → Set ℕ, Antitone D ∧
      convergenceClass u x = {s : Set ℕ | (chainPIdeal D).Small (· ∈ s)} := by
  obtain ⟨D,dec,eq⟩ := FreeUltra.closed_gdelta_chain
    (FreeUltra.isClosed_limitLocus u x) (FreeUltra.isGδ_limitLocus u x)
  refine ⟨D,dec,?_⟩
  ext s
  change (∀ V ∈ 𝓝 x, AlmostSubset s (u ⁻¹' V)) ↔ (chainPIdeal D).Small (· ∈ s)
  rw [← FreeUltra.shadow_subset_limitLocus,eq,FreeUltra.shadow_subset_chainLocus]

theorem checks_firstCountable [FirstCountableTopology X] (u : ℕ → X) (x : X) :
    ∃ B : Set (Set ℕ), #B ≤ ℵ₀ ∧ Checks B (convergenceClass u x) := by
  obtain ⟨D,_,eq⟩ := convergenceClass_chain u x
  rw [eq]
  exact ⟨range D,mk_range_le.trans_eq mk_nat,checks_chainPIdeal D⟩

end InfinitaryCombinatorics.MADTheory
