import Formalizations.MeetingMADAdditive.Presentation

/-! The ordinary finite-row submeasure presentation and the gradual
fragmentation width bound. -/
namespace Formalizations.MeetingMADAdditive
open Set Cardinal Finset
open InfinitaryCombinatorics InfinitaryCombinatorics.SetIdeal PcfProject.Ideal
open scoped NNReal ENNReal

structure FragmentedNorm (C : RowSystem) where
  value : (n : ℕ) → Finset (Row C n) → ℝ≥0
  empty : ∀ n, value n ∅ = 0
  mono : ∀ n {A B : Finset (Row C n)}, A ⊆ B → value n A ≤ value n B
  union : ∀ n (A B : Finset (Row C n)), value n (A ∪ B) ≤ value n A + value n B

noncomputable def rawPart (C : RowSystem) (X : Set ℕ) (n : ℕ) : Finset (Row C n) :=
  rowPart C ((fun p : Point C => p.val.2) ⁻¹' X) n

@[simp] theorem mem_rawPart {C : RowSystem} {X : Set ℕ} {n : ℕ} {x : Row C n} :
    x ∈ rawPart C X n ↔ x.val ∈ X := mem_rowPart

theorem rawPart_empty (C : RowSystem) (n : ℕ) : rawPart C ∅ n = ∅ := by
  ext x
  simp

theorem rawPart_union (C : RowSystem) (X Y : Set ℕ) (n : ℕ) :
    rawPart C (X ∪ Y) n = rawPart C X n ∪ rawPart C Y n := by
  classical
  ext x
  simp

theorem rawPart_mono {C : RowSystem} {X Y : Set ℕ} (h : X ⊆ Y) (n : ℕ) :
    rawPart C X n ⊆ rawPart C Y n := fun _ hx => mem_rawPart.mpr (h (mem_rawPart.mp hx))

def fragmentedIdeal {C : RowSystem} (φ : FragmentedNorm C) : SetIdeal ℕ where
  Small S := ∃ M : ℝ≥0, ∀ n, φ.value n (rawPart C {x | S x} n) ≤ M
  empty_small := by
    refine ⟨0,fun n => ?_⟩
    rw [show {x : ℕ | False} = ∅ from rfl,rawPart_empty,φ.empty]
  subset_small := by
    rintro A B ⟨M,hM⟩ sub
    exact ⟨M,fun n => (φ.mono n (rawPart_mono sub n)).trans (hM n)⟩
  union_small := by
    rintro A B ⟨M,hM⟩ ⟨N,hN⟩
    refine ⟨M+N,fun n => ?_⟩
    change φ.value n (rawPart C ({x | A x} ∪ {x | B x}) n) ≤ _
    rw [rawPart_union]
    exact (φ.union n _ _).trans (add_le_add (hM n) (hN n))

/-- Standard gradual fragmentation: the bound M is independent of
the finite number l of small submeasure pieces, and the tail cutoff
may depend on l. All pieces are in the actual finite row. -/
def GraduallyFragmented {C : RowSystem} (φ : FragmentedNorm C) : Prop :=
  ∀ k : ℕ, ∃ M : ℕ, ∀ l : ℕ, ∃ N : ℕ, ∀ n ≥ N,
    ∀ B : Finset (Finset (Row C n)), B.card ≤ l →
      (∀ b ∈ B, φ.value n b ≤ (k : ℝ≥0)) →
      φ.value n (B.biUnion id) ≤ (M : ℝ≥0)

noncomputable def pointNorm {C : RowSystem} (P : NaturalPartition C)
    (φ : FragmentedNorm C) (i : ℕ) : ℝ≥0 :=
  φ.value ((partitionEquiv P i).val.1) {rowVertex (partitionEquiv P i)}

theorem pointNorm_at_row {C : RowSystem} (P : NaturalPartition C)
    (φ : FragmentedNorm C) (n : ℕ) (x : Row C n) :
    pointNorm P φ x.val = φ.value n {x} := by
  have e : partitionEquiv P x.val = tag x := (partitionEquiv P).apply_symm_apply (tag x)
  unfold pointNorm
  rw [e]
  rfl

theorem fragmented_small_point_bound {C : RowSystem} (P : NaturalPartition C)
    {φ : FragmentedNorm C} {X : Set ℕ} (h : (fragmentedIdeal φ).Small (· ∈ X)) :
    ∃ M : ℝ≥0, ∀ i ∈ X, pointNorm P φ i ≤ M := by
  obtain ⟨M,hM⟩ := h
  refine ⟨M,fun i hi => ?_⟩
  let p := partitionEquiv P i
  have hm : rowVertex p ∈ rawPart C X p.val.1 := by
    apply mem_rawPart.mpr
    simpa [p,rowVertex] using hi
  exact (φ.mono p.val.1 (Finset.singleton_subset_iff.mpr hm)).trans (hM p.val.1)

/-- Tallness bounds all literal singleton norms; no uniform bound on
the whole finite-row norm is inferred. -/
theorem fragmented_tall_singleton_bound {C : RowSystem} (P : NaturalPartition C)
    {φ : FragmentedNorm C} (ht : Tall (fragmentedIdeal φ)) :
    ∃ k : ℕ, ∀ n (x : Row C n), φ.value n {x} ≤ (k : ℝ≥0) := by
  classical
  have h : ∃ M : ℝ≥0, ∀ i, pointNorm P φ i ≤ M := by
    by_contra hn
    push Not at hn
    choose f hf using fun n : ℕ => hn (n : ℝ≥0)
    have hr : (range f).Infinite := by
      intro hfin
      obtain ⟨M,hM⟩ := (hfin.image (pointNorm P φ)).bddAbove
      obtain ⟨N,hN⟩ := exists_nat_gt M
      exact (hN.trans (hf N)).not_ge (hM (mem_image_of_mem _ (mem_range_self N)))
    obtain ⟨Y,hY,hi,hs⟩ := ht _ hr
    obtain ⟨M,hM⟩ := fragmented_small_point_bound P hs
    obtain ⟨N,hN⟩ := exists_nat_gt M
    apply hi ((finite_lt_nat N).image f |>.subset ?_)
    intro i hi
    obtain ⟨n,rfl⟩ := hY hi
    exact ⟨n,by exact_mod_cast ((hf n).trans_le (hM _ hi)).trans hN,rfl⟩
  obtain ⟨M,hM⟩ := h
  obtain ⟨k,hk⟩ := exists_nat_gt M
  refine ⟨k,fun n x => ?_⟩
  rw [← pointNorm_at_row P φ n x]
  exact (hM _).trans hk.le

/-- Applying the standard gradual property to the disjoint family of
actual singletons yields a fixed mass bound on every bounded-size subset
in a sufficiently late row. -/
theorem gradual_finite_width {C : RowSystem} (P : NaturalPartition C)
    {φ : FragmentedNorm C} (ht : Tall (fragmentedIdeal φ)) (hg : GraduallyFragmented φ) :
    ∃ M : ℕ, ∀ l : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ F : Finset (Row C n),
      F.card ≤ l → φ.value n F ≤ (M : ℝ≥0) := by
  classical
  obtain ⟨k,hk⟩ := fragmented_tall_singleton_bound P ht
  obtain ⟨M,hM⟩ := hg k
  refine ⟨M,fun l => ?_⟩
  obtain ⟨N,hN⟩ := hM l
  refine ⟨N,fun n hn F hF => ?_⟩
  let B := F.image (fun x => ({x} : Finset (Row C n)))
  have hB : B.card ≤ l := Finset.card_image_le.trans hF
  have hsmall : ∀ b ∈ B, φ.value n b ≤ (k : ℝ≥0) := by
    rintro b hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
    exact hk n x
  have he : B.biUnion id = F := by
    ext x
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨b,hb,hx⟩
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
      rw [id_eq,Finset.mem_singleton] at hx
      exact hx ▸ hy
    · intro hx
      exact ⟨{x},Finset.mem_image.mpr ⟨x,hx,rfl⟩,Finset.mem_singleton_self x⟩
  exact he ▸ hN n hn B hB hsmall

/-- Diagonalize the countably many width cutoffs. The resulting actual
positive integer width t_n tends to infinity and witnesses the fixed
mass bound eventually. -/
theorem gradual_width_schedule {C : RowSystem} {φ : FragmentedNorm C}
    (h : ∃ M : ℕ, ∀ l : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ F : Finset (Row C n),
      F.card ≤ l → φ.value n F ≤ (M : ℝ≥0)) :
    ∃ M : ℕ, ∃ t : ℕ → ℕ, (∀ n, 0 < t n) ∧
      (∀ k, ∃ N, ∀ n ≥ N, k ≤ t n) ∧
      ∃ N, ∀ n ≥ N, ∀ F : Finset (Row C n), F.card ≤ t n → φ.value n F ≤ (M : ℝ≥0) := by
  classical
  obtain ⟨M,hM⟩ := h
  choose N hN using hM
  let opts (n : ℕ) : Finset ℕ := (Finset.range (n+1)).filter (fun l => N l ≤ n)
  let t (n : ℕ) := if hn : (opts n).Nonempty then max 1 ((opts n).max' hn) else 1
  refine ⟨M,t,?_,?_,?_⟩
  · intro n
    unfold t
    split <;> omega
  · intro k
    refine ⟨max k (N k),fun n hn => ?_⟩
    have hm : k ∈ opts n := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), (le_max_right _ _).trans hn⟩
    have he : (opts n).Nonempty := ⟨k,hm⟩
    rw [show t n = max 1 ((opts n).max' he) from dite_eq_left he]
    exact (Finset.le_max' _ _ hm).trans (le_max_right _ _)
  · refine ⟨max 1 (N 1),fun n hn F hF => ?_⟩
    have hm : 1 ∈ opts n := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),(le_max_right _ _).trans hn⟩
    have he : (opts n).Nonempty := ⟨1,hm⟩
    have hmax : 1 ≤ (opts n).max' he := Finset.le_max' _ _ hm
    have ht : t n = (opts n).max' he := by
      simp only [t,dite_eq_left he,max_eq_right hmax]
    have hNt : N (t n) ≤ n := by
      rw [ht]
      exact (Finset.mem_filter.mp (Finset.max'_mem _ he)).2
    exact hN (t n) n hNt F hF

end Formalizations.MeetingMADAdditive