import InfinitaryCombinatorics.Filters.ExhaustionOrthogonal

/-! The double orthogonal of an exhaustion ideal is obtained by
partitioning the base into countably many rows and requiring finite
intersection with every row. Empty and finite rows are allowed. -/

namespace InfinitaryCombinatorics.SetIdeal
open Set
open scoped ENNReal

/-- The ideal of sets finite on each fiber of the row map. -/
def finiteByRows (r : ℕ → ℕ) : SetIdeal ℕ where
  Small s := ∀ n, {i | s i ∧ r i = n}.Finite
  empty_small := by simp
  subset_small hs h n := (hs n).subset fun i e => ⟨h i e.1,e.2⟩
  union_small hs ht n := ((hs n).union (ht n)).subset fun _ e =>
    e.1.imp (fun a => ⟨a,e.2⟩) (fun b => ⟨b,e.2⟩)

theorem finiteByRows_small (r : ℕ → ℕ) (s : Set ℕ) :
    (finiteByRows r).Small (· ∈ s) ↔ ∀ n, {i ∈ s | r i = n}.Finite := Iff.rfl

theorem finiteByRows_frechet (r : ℕ → ℕ) : Frechet (finiteByRows r) := by
  intro s hs
  obtain ⟨n,hn⟩ := not_forall.mp (show ¬ ∀ n, {i ∈ s | r i = n}.Finite from hs)
  exact ⟨{i ∈ s | r i = n},fun _ h => h.1,hn,
    fun a ha => (ha n).subset fun _ e => ⟨e.2,e.1.2⟩⟩

namespace IsSubmeasure

variable {φ : Set ℕ → ℝ≥0∞} (h : IsSubmeasure φ)

private theorem row_exists (φ : Set ℕ → ℝ≥0∞) (i : ℕ) :
    ∃ k : ℕ, k = i ∨ ((k+1 : ℕ) : ℝ≥0∞)⁻¹ < φ {i} :=
  ⟨i,Or.inl rfl⟩

/-- Use the first threshold exceeded by a singleton, stopping at its own
index. In particular zero-weight points lie in distinct rows. -/
noncomputable def singletonRow (φ : Set ℕ → ℝ≥0∞) (i : ℕ) : ℕ := by
  classical
  exact Nat.find (row_exists φ i)

theorem finiteByRows_singletonRow_iff (s : Set ℕ) :
    (finiteByRows (singletonRow φ)).Small (· ∈ s) ↔
      ∀ ε : ℝ≥0∞, 0 < ε → {i ∈ s | ε < φ {i}}.Finite := by
  classical
  constructor
  · intro hs ε he
    obtain ⟨n,hn⟩ := ENNReal.exists_inv_nat_lt he.ne'
    cases n with
    | zero => simp at hn
    | succ k =>
      apply ((finite_lt_nat (k+1)).biUnion (fun j _ => hs j)).subset
      rintro i ⟨his,hi⟩
      have le : singletonRow φ i ≤ k :=
        Nat.find_min' (row_exists φ i) (Or.inr (hn.trans hi))
      exact mem_iUnion₂.mpr ⟨_,Nat.lt_succ_of_le le,his,rfl⟩
  · intro hs k
    have hf := hs _ (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (k+1)))
    apply ((finite_singleton k).union hf).subset
    rintro i ⟨his,hi⟩
    have spec : singletonRow φ i = i ∨ ((singletonRow φ i + 1 : ℕ) : ℝ≥0∞)⁻¹ < φ {i} :=
      Nat.find_spec (row_exists φ i)
    change singletonRow φ i = k at hi
    rw [hi] at spec
    exact spec.imp (fun e => e.symm) (fun e => ⟨his,e⟩)

theorem double_orthogonal_exh_eq_finiteByRows (hl : LowerSC φ) :
    h.exh.orthogonal.orthogonal = finiteByRows (singletonRow φ) := by
  apply PcfProject.Ideal.ext
  intro s
  exact (h.double_orthogonal_exh_iff hl {i | s i}).trans
    (finiteByRows_singletonRow_iff _).symm

theorem frechet_exh_iff_eq_singletonRows (hl : LowerSC φ) :
    Frechet h.exh ↔ h.exh = finiteByRows (singletonRow φ) := by
  rw [frechet_iff_double,h.double_orthogonal_exh_eq_finiteByRows hl,eq_comm]

theorem frechet_exh_iff_finiteByRows (hl : LowerSC φ) :
    Frechet h.exh ↔ ∃ r : ℕ → ℕ, h.exh = finiteByRows r := by
  refine ⟨fun hf => ⟨_,(h.frechet_exh_iff_eq_singletonRows hl).mp hf⟩,?_⟩
  rintro ⟨r,hr⟩
  rw [hr]
  exact finiteByRows_frechet r

end IsSubmeasure
end InfinitaryCombinatorics.SetIdeal
