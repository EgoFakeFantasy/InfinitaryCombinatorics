import InfinitaryCombinatorics.MAD.ColumnLevelTests
import InfinitaryCombinatorics.MAD.ChainLayers
import InfinitaryCombinatorics.MAD.BlockPresentation
import InfinitaryCombinatorics.MAD.UniversalSelection

/-!
# Column selection over all admissible Fσ bases

A positive old generator need not be assigned to any component.
The construction depends only on a monotone unbounded family with
countable initial segments, chosen once for all domains.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Cardinal Invariants

/-- Preserve positivity modulo every almost disjoint extension of an
admissible Fσ ideal. Both the old family and the domain are arbitrary. -/
def SelectsModuloFSigma {ι : Type} (K : ι → SetIdeal ℕ) : Prop :=
  ∀ (J : SetIdeal ℕ) (A : Set (Set ℕ)), Admissible J → FSigma J → ADMod J A →
    ∀ p : ℕ → ℕ, FiniteToOne p → ∀ Y : Set ℕ, Positive (generatedMod J A) Y →
      ∃ Z ⊆ Y, Positive (generatedMod J A) Z ∧ p '' Z ∈ componentSets K

variable {ι : Type} {K : ι → SetIdeal ℕ}

theorem SelectsModuloFSigma.selection (h : SelectsModuloFSigma K)
    {J : SetIdeal ℕ} (hj : Admissible J) (fs : FSigma J)
    {p : ℕ → ℕ} (hp : FiniteToOne p) (Y : Set ℕ) (θ : Cardinal.{0}) :
    PositiveSelection (fun i => (K i).restrictAlong p) J Y θ := by
  intro A ha _ _ _ pos
  rw [← generatedMod_active J A] at pos ⊢
  obtain ⟨Z,sub,good,i,hit⟩ := h _ _ hj fs (adMod_active hj ha) p hp Y pos
  exact ⟨Z,sub,good,i,(small_restrictAlong_iff (K i) p Z).mpr hit⟩

theorem SelectsModuloFSigma.universal (h : SelectsModuloFSigma K) (θ : Cardinal.{0}) :
    UniversalSelection K θ := by
  intro p hp T
  have hj : Admissible (PcfProject.Ideal.finiteSet ℕ) :=
    ⟨PcfProject.Ideal.finiteSet_isProper,fun _ => finite_singleton _⟩
  refine ⟨h.selection hj finiteSet_presentation.fsigma hp T θ,fun C hc _ => ?_⟩
  by_cases proper : (blockWidth C).IsProper
  · exact h.selection (blockWidth_admissible proper) (blockWidth_fsigma hc) hp T θ
  intro A _ _ _ _ pos
  exact (pos (le_generatedMod _ _ _ ((blockWidth C).subset_small
    (not_not.mp proper) fun _ _ => trivial))).elim

theorem columnComponents_select {X : Type} [LinearOrder X] [WellFoundedLT X]
    {f : X → ℕ → ℕ} (count : ∀ i : X, (Iio i).Countable) (mono : ∀ i, Monotone (f i))
    (unb : ∀ g : ℕ → ℕ, ∃ i, {n | g n < f i n}.Infinite) :
    SelectsModuloFSigma (columnComponents f) := by
  intro J A hj fs ha p hp Y pos
  obtain ⟨Z,sub,hz,hit⟩ := ha.select_column_or_layer hj fs pos hp count mono unb
  refine ⟨Z,sub,hz,?_⟩
  rcases hit with ⟨j,inc⟩ | ⟨i,follow⟩
  · exact ⟨.inl j,(columnComponents_small f (.inl j) _).mpr (almostSubset_of_subset inc)⟩
  exact ⟨.inr i,(columnComponents_small f (.inr i) _).mpr follow⟩

/-- All levels are infinite and small for the same triangular ideal.
Consequently the triangular test already fails on the identity map. -/
theorem exists_selecting_chains (hb : boundingNumber = ℵ₁) :
    ∃ A : ℕ ⊕ boundingNumber.ord.ToType → ℕ → Set ℕ,
      (∀ i, Antitone (A i)) ∧ (∀ i n, (A i n).Infinite ∧ Triangular.W.Small (· ∈ A i n)) ∧
      OrthogonalIdeals (fun i => chainPIdeal (A i)) ∧
      SelectsModuloFSigma (fun i => chainPIdeal (A i)) := by
  obtain ⟨f,mono,strict,unb⟩ := increasing_unbounded_family
  have count := countable_before_bounding hb
  have tail (i j) (lt : i < j) : ∀ᶠ n in Filter.atTop, f i n < f j n := by
    rw [← Nat.cofinite_eq_atTop,Filter.eventually_cofinite]
    simpa only [not_lt] using strict i j lt
  obtain ⟨A,eq,dec,levels⟩ := exists_column_chains f count tail
  refine ⟨A,dec,levels,?_⟩
  rw [← (show columnComponents f = (fun i => chainPIdeal (A i)) from funext eq)]
  exact ⟨columnComponents_orthogonal f,columnComponents_select count mono unb⟩

end InfinitaryCombinatorics.MADTheory
