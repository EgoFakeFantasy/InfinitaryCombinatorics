import InfinitaryCombinatorics.MAD.TightGrid

/-!
# A fin×fin-like MAD that is not tight, under CH

Brendle–Guzmán–Hrušák–Raghavan, *Combinatorial properties of MAD
families* (arXiv:2206.14936), Proposition 51 and the observation
following Lemma 24. Instead of maintaining two new reservoirs at each
stage, fix a free ultrafilter on rows before the recursion. The phase
lemma lets us keep every member's projection small for its dual.
-/

namespace InfinitaryCombinatorics.MADTheory.TightGrid

open Set Cardinal SetIdeal MeasureTheory

variable {U I : SetIdeal ℕ} {A : Set (Set ℕ)}

/-- Either an old member already escapes or add one new member which
does so, preserving the entire row invariant. -/
theorem square_step (hu : U.IsUltrafilterDual) (free : Admissible U)
    (hi : Admissible I) (an : AnalyticSet (codes I)) (weak : WeakPIdeal I)
    (ha : R0.AlmostDisjoint A) (small : A.Countable) (thin : ThinRows U A) :
    ∃ z : Set ℕ, ADFamily (insert z A) ∧ ThinRows U (insert z A) ∧ Positive I z := by
  by_cases h : ∀ a ∈ A, I.Small (· ∈ a)
  · obtain ⟨z,p,s,orth⟩ := weak.escape_with_support hi an hu free axis small ha.1.nonempty h
    exact ⟨z,ad_insert_orthogonal ha.2 (p.infinite hi) orth,thin.insert s,p⟩
  push Not at h
  obtain ⟨a,m,p⟩ := h
  exact ⟨a,by rw [insert_eq_of_mem m]; exact ⟨ha.2,thin,p⟩⟩

/-- All tests are enumerated as analytic subsets of the actual Cantor
space. CH applies to the past at each stage, not to the final family. -/
theorem square_extension_ch (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (hu : U.IsUltrafilterDual)
    (free : Admissible U) (ha : R0.AlmostDisjoint A) (hc : A.Countable) (thin : ThinRows U A) :
    ∃ D, A ⊆ D ∧ R0.AlmostDisjoint D ∧ ThinRows U D ∧ FiniteSquareLike (generatedIdeal D) := by
  let T := {I : SetIdeal ℕ | AnalyticSet (codes I)}
  haveI : Nonempty T := ⟨⟨wtNat,wtNat_analytic⟩⟩
  let P (t : T) (D : Set (Set ℕ)) :=
    Admissible t.val → WeakPIdeal t.val → ∃ z ∈ D, Positive t.val z
  let R := fun a (_ : Set ℕ) => U.Small (· ∈ axis '' a)
  have step (t : T) (B : Set (Set ℕ)) (hb : R0.AlmostDisjoint B)
      (hr : B.Pairwise R) (size : #B < 𝔠) :
      ∃ z, (ADFamily (insert z B) ∧ (insert z B).Pairwise R) ∧
        ∀ D, insert z B ⊆ D → P t D := by
    by_cases ok : Admissible t.val ∧ WeakPIdeal t.val
    · have cnt := le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp (size.trans_eq ch))
      obtain ⟨z,ad,th,p⟩ := square_step hu free ok.1 t.property ok.2 hb cnt
        ((thin_iff_pairwise hb.1).mpr hr)
      exact ⟨z,⟨ad,(thin_iff_pairwise (hb.1.mono (subset_insert _ _))).mp th⟩,
        fun _ sub _ _ => ⟨z,sub (mem_insert _ _),p⟩⟩
    obtain ⟨a,m⟩ := hb.1.nonempty
    exact ⟨a,by rw [insert_eq_of_mem m]; exact ⟨hb.2,hr⟩,
      fun _ _ l w => (ok ⟨l,w⟩).elim⟩
  obtain ⟨D,sub,hd,hR,done⟩ := run_ad_pair analytic_ideal_card P ha
    ((le_aleph0_iff_set_countable.mpr hc).trans_lt aleph0_lt_continuum)
    R ((thin_iff_pairwise ha.1).mp thin) step
  refine ⟨D,sub,hd,(thin_iff_pairwise hd.1).mpr hR,
    (finiteSquareLike_iff_extensions (generated_admissible hd)).mpr ?_⟩
  intro J hj an ext
  by_contra bad
  obtain ⟨z,m,p⟩ := done ⟨J,an⟩ hj ((weakP_iff_not_finiteSquare hj.1).mpr bad)
  exact p (ext z (inIdeal_of_mem m))

/-- Same witness, same grid and any prescribed free ultrafilter. In
fact, every generated small set misses a whole row. -/
theorem square_not_tight_grid (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (hu : U.IsUltrafilterDual)
    (free : Admissible U) :
    ∃ D, range cell ⊆ D ∧ MAD D ∧ FiniteSquareLike (generatedIdeal D) ∧
      WeaklyTight D ∧ ¬ Tight D ∧ (∀ n, ¬ InIdeal D (row n)) ∧
      (∀ b, InIdeal D b → U.Small (· ∈ axis '' b)) ∧ ∀ b, InIdeal D b → ∃ n, Disjoint (row n) b := by
  obtain ⟨D,sub,hd,thin,h⟩ := square_extension_ch ch hu free cells_ad
    (countable_range cell) (cells_thin free)
  have w := h.weaklyTight hd
  exact ⟨D,sub,w.mad,h,w,thin.not_tight free sub,positive hd.2 sub,
    fun _ hb => thin.ideal free hb,fun _ hb => thin.missed free hb⟩

theorem square_not_tight_ch (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ D : Set (Set ℕ), MAD D ∧ FiniteSquareLike (generatedIdeal D) ∧ ¬ Tight D := by
  obtain ⟨U,hu,ext⟩ := PcfProject.exists_ultrafilterDual_ideal_extending
    (PcfProject.Ideal.finiteSet ℕ) PcfProject.Ideal.finiteSet_isProper
  have free : Admissible U := ⟨hu.1,fun i => ext _ (finite_singleton i)⟩
  obtain ⟨D,_,h,s,_,n,_⟩ := square_not_tight_grid ch hu free
  exact ⟨D,h,s,n⟩

theorem square_not_ss_ch (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ D : Set (Set ℕ), MAD D ∧ FiniteSquareLike (generatedIdeal D) ∧
      WeaklyTight D ∧ NoPEnvelope (generatedIdeal D) ∧ ¬ SS D := by
  obtain ⟨D,h,s,n⟩ := square_not_tight_ch ch
  exact ⟨D,h,s,s.weaklyTight h.1,s.noPEnvelope,fun p => n (p.tight h.1)⟩

end InfinitaryCombinatorics.MADTheory.TightGrid
