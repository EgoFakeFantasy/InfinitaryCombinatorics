import InfinitaryCombinatorics.Filters.FrechetRepresentation
import InfinitaryCombinatorics.MAD.AnalyticPositiveTrees

/-! Countable generation of the orthogonal characterizes row ideals
among Fréchet ideals. The bases below are cofinal for actual inclusion.
No properness or definability assumption on the input ideal is needed. -/

namespace InfinitaryCombinatorics.SetIdeal
open Set Filter
open scoped ENNReal

theorem orthogonal_finiteByRows_basis (r : ℕ → ℕ) :
    (finiteByRows r).orthogonal.Basis (range (fun n : ℕ => {i | r i < n})) := by
  constructor
  · rintro _ ⟨n,rfl⟩
    apply (orthogonal_finiteByRows_iff r _).mpr
    apply (finite_lt_nat n).subset
    rintro _ ⟨i,hi,rfl⟩
    exact hi
  · intro s hs
    obtain ⟨b,hb⟩ := ((orthogonal_finiteByRows_iff r s).mp hs).bddAbove
    exact ⟨_,mem_range_self (b+1),fun _ hi => Nat.lt_succ_of_le (hb (mem_image_of_mem _ hi))⟩

theorem orthogonal_finiteByRows_countablyGenerated (r : ℕ → ℕ) :
    (finiteByRows r).orthogonal.dual.IsCountablyGenerated :=
  basis_countable_iff.mpr ⟨_,countable_range _,orthogonal_finiteByRows_basis r⟩

variable (J : SetIdeal ℕ)

/-- The complements of an antitone filter basis cover the base, since
every singleton belongs to the orthogonal. A point enters the row of its
first cover. Every orthogonal set is covered by finitely many such rows. -/
theorem double_orthogonal_finiteByRows_of_countablyGenerated
    (hc : J.orthogonal.dual.IsCountablyGenerated) :
    ∃ r : ℕ → ℕ, J.orthogonal.orthogonal = finiteByRows r := by
  classical
  obtain ⟨F,hF⟩ := isCountablyGenerated_iff_exists_antitone_basis.mp hc
  have small (n : ℕ) : J.orthogonal.Small (· ∈ (F n)ᶜ) :=
    (mem_dual J.orthogonal _).mp (hF.toHasBasis.mem_of_mem (i := n) trivial)
  have cof (s : Set ℕ) (hs : J.orthogonal.Small (· ∈ s)) : ∃ n, s ⊆ (F n)ᶜ := by
    have m : sᶜ ∈ J.orthogonal.dual := by rwa [mem_dual,compl_compl]
    obtain ⟨n,_,sub⟩ := hF.toHasBasis.mem_iff.mp m
    exact ⟨n,fun _ hi h => sub h hi⟩
  have cover (i : ℕ) : ∃ n, i ∈ (F n)ᶜ := by
    obtain ⟨n,hn⟩ := cof {i} (fun _ _ => (finite_singleton i).subset inter_subset_left)
    exact ⟨n,hn (mem_singleton i)⟩
  let r (i : ℕ) := Nat.find (cover i)
  refine ⟨r,?_⟩
  apply PcfProject.Ideal.ext
  intro s
  constructor
  · intro hs n
    apply (hs _ (small n)).subset
    rintro i ⟨hi,he⟩
    have m : i ∈ (F (r i))ᶜ := Nat.find_spec (cover i)
    exact ⟨hi,he ▸ m⟩
  · intro hs a ha
    obtain ⟨n,hn⟩ := cof a ha
    apply ((finite_lt_nat (n+1)).biUnion (fun k _ => hs k)).subset
    rintro i ⟨hi,hia⟩
    have le : r i ≤ n := Nat.find_min' (cover i) (hn hia)
    exact mem_iUnion₂.mpr ⟨r i,Nat.lt_succ_of_le le,hi,rfl⟩

theorem countablyGenerated_orthogonal_iff_finiteByRows :
    J.orthogonal.dual.IsCountablyGenerated ↔
      ∃ r : ℕ → ℕ, J.orthogonal.orthogonal = finiteByRows r := by
  refine ⟨double_orthogonal_finiteByRows_of_countablyGenerated J,?_⟩
  rintro ⟨r,hr⟩
  rw [← orthogonal_triple J,hr]
  exact orthogonal_finiteByRows_countablyGenerated r

theorem countablyGenerated_orthogonal_iff_double_exh :
    J.orthogonal.dual.IsCountablyGenerated ↔
      ∃ φ : Set ℕ → ℝ≥0∞, ∃ h : IsSubmeasure φ, LowerSC φ ∧ J.orthogonal.orthogonal = h.exh := by
  have hf : Frechet J.orthogonal.orthogonal :=
    (frechet_iff_double _).mpr (congrArg orthogonal (orthogonal_triple J))
  rw [countablyGenerated_orthogonal_iff_finiteByRows,← frechet_and_exh_iff_finiteByRows]
  exact and_iff_right hf

theorem frechet_countablyGenerated_orthogonal_iff_exh (hf : Frechet J) :
    J.orthogonal.dual.IsCountablyGenerated ↔
      ∃ φ : Set ℕ → ℝ≥0∞, ∃ h : IsSubmeasure φ, LowerSC φ ∧ J = h.exh := by
  rw [countablyGenerated_orthogonal_iff_double_exh,(frechet_iff_double J).mp hf]

theorem IsSubmeasure.orthogonal_exh_countablyGenerated {φ : Set ℕ → ℝ≥0∞}
    (h : IsSubmeasure φ) (hl : LowerSC φ) :
    h.exh.orthogonal.dual.IsCountablyGenerated :=
  (countablyGenerated_orthogonal_iff_finiteByRows h.exh).mpr
    ⟨_,h.double_orthogonal_exh_eq_finiteByRows hl⟩

end InfinitaryCombinatorics.SetIdeal
