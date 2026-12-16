import InfinitaryCombinatorics.PCF.SpectralPairIdeal

/-!
# Diagonal pasting over countably many tests

Each label chooses one of a sequence of transfer families. The resulting
mixed family need not pass the comparison test. Trim each chosen generator
by just the first finitely many unsplit tests: every test then sees only
a fixed finite initial segment of uncontrolled rows. No threshold ideal
is assumed countably complete.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I : Type u} {X : Type v} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {B : ℕ → X → Set I} {T : ℕ → Set I} {m : X → ℕ}

/-- Keep only coordinates respecting the tests up to the assigned stage. -/
def spectralDiagonal (a : I → Cardinal.{u}) (b : X → Cardinal.{u})
    (B : ℕ → X → Set I) (T : ℕ → Set I) (m : X → ℕ) (x : X) : Set I :=
  {i | i ∈ B (m x) x ∧ ∀ n ≤ m x, OnSupport a (T n) (b x) → i ∈ T n}

theorem spectralDiagonal_generates (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hg : ∀ x, Generates a (b x) (B (m x) x)) (ht : ∀ n, UnsplitSpectrum a (T n))
    (x : X) : Generates a (b x) (spectralDiagonal a b B T m x) := by
  refine generator_of_ultra (S := spectralDiagonal a b B T m x) hr hp ?_ ?_
  · exact (belowIdeal a _).subset_small (hg x).small
      (fun i (h : i ∈ spectralDiagonal a b B T m x) => h.1)
  intro U hu hc
  have bad : U.Small (fun i => ∃ n ∈ Finset.range (m x + 1),
      OnSupport a (T n) (b x) ∧ i ∉ T n) := by
    apply (U.finset_small_iff _ _).mpr
    intro n _
    by_cases h : OnSupport a (T n) (b x)
    · have hs : U.Small (· ∈ (T n))ᶜ := by_contra fun hn => ht n _ h ⟨U,hu,hn,hc⟩
      exact U.subset_small hs fun _ h' => h'.2
    exact U.subset_small U.empty_small fun _ h' => (h h'.1).elim
  intro hs
  apply ultra_generator hr hp (hg x) hu hc
  apply U.subset_small (U.union_small hs bad)
  intro i hi
  refine or_iff_not_imp_right.mpr fun he => ⟨hi,?_⟩
  exact fun n hn hx => by_contra fun h => he ⟨n,Finset.mem_range.mpr (Nat.lt_succ_of_le hn),hx,h⟩

/-- Every threshold has an unsplit test on the list or its entire
support spectrum is covered by a bounded set of stages. -/
theorem spectralDiagonal_bound (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hB : ∀ n, SpectralTransfer a b (B n))
    (h : ∀ τ, Possible a τ → ∃ S n, Generates a τ S ∧
      (S = T n ∨ ∀ x, OnSupport a S (b x) → m x ≤ n)) :
    SpectralExpansionBound a b (spectralDiagonal a b B T m) := by
  intro τ hτ
  obtain ⟨S,n,hg,hd⟩ := h τ hτ
  let J := belowIdeal a (Order.succ τ)
  have hs := (J.finset_small_iff (Finset.range (n+1))
    (fun k => (· ∈ spectralExpansion a b (B k) S))).mpr
    (fun k _ => (hB k).expansion_small hr hp hg.small)
  refine ⟨S,hg,J.subset_small (J.union_small hg.small hs) ?_⟩
  rintro i ⟨x,hx,hi,hT⟩
  rcases le_or_gt (m x) n with hl|hl
  · exact Or.inr ⟨m x,Finset.mem_range.mpr (Nat.lt_succ_of_le hl),x,hx,hi⟩
  obtain rfl := hd.resolve_right fun hm => hl.not_ge (hm x hx)
  exact Or.inl (hT n hl.le hx)

/-- The rows need not improve monotonically. A bounded stage for
all labels up to each omitted threshold suffices. -/
theorem spectral_of_countable_tests (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hall : ∀ τ, Possible a τ → τ ∈ range b)
    (hB : ∀ n, SpectralTransfer a b (B n))
    (hit : ∀ x, ∃ n, Generates a (b x) (B n x))
    (ht : ∀ n, UnsplitSpectrum a (T n))
    (h : ∀ τ, Possible a τ → (∃ n, Generates a τ (T n)) ∨
      ∃ n, ∀ x, b x ≤ τ → ∃ j ≤ n, Generates a (b x) (B j x)) :
    ∃ C, SpectralSystem a b C := by
  classical
  let m (x) := Nat.find (hit x)
  have hg (x) : Generates a (b x) (B (m x) x) := Nat.find_spec (hit x)
  have bound : SpectralExpansionBound a b (spectralDiagonal a b B T m) := by
    apply spectralDiagonal_bound hr hp hB
    intro τ hτ
    rcases h τ hτ with ⟨n,hn⟩|⟨n,hn⟩
    · exact ⟨_,n,hn,Or.inl rfl⟩
    obtain ⟨S,hS⟩ := progressive_generator hr hp hτ
    refine ⟨S,n,hS,Or.inr ?_⟩
    intro x hx
    obtain ⟨j,hj,hg'⟩ := hn x (Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp hS.small _ hx))
    exact (Nat.find_min' (hit x) hg').trans hj
  exact ⟨_,bound.system hr hp hall (spectralDiagonal_generates hr hp hg ht)⟩

end InfinitaryCombinatorics.PCF
