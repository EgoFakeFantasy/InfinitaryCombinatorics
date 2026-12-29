import InfinitaryCombinatorics.Filters.FrechetRows

/-! Classifying Fréchet exhaustion ideals by their infinite rows.
Finitely many infinite rows give a restriction of the finite-set ideal.
With infinitely many infinite rows, an actual bijection of the base
identifies the ideal with {∅} ⊗ Fin. -/

namespace InfinitaryCombinatorics.SetIdeal
open Set PcfProject.Ideal
open scoped ENNReal

def infiniteRowIndices (r : ℕ → ℕ) : Set ℕ := {n | {i | r i = n}.Infinite}

variable {r : ℕ → ℕ}

theorem finiteByRows_small_iff_inter (hf : (infiniteRowIndices r).Finite) (s : Set ℕ) :
    (finiteByRows r).Small (· ∈ s) ↔ (s ∩ r ⁻¹' infiniteRowIndices r).Finite := by
  constructor
  · intro hs
    apply (hf.biUnion (fun n _ => hs n)).subset
    exact fun i hi => mem_iUnion₂.mpr ⟨r i,hi.2,hi.1,rfl⟩
  · intro hs n
    by_cases hn : n ∈ infiniteRowIndices r
    · apply hs.subset
      rintro i ⟨hi,he⟩
      exact ⟨hi,show r i ∈ infiniteRowIndices r from he.symm ▸ hn⟩
    · have fin : {i | r i = n}.Finite := not_infinite.mp hn
      exact fin.subset fun _ hi => hi.2

theorem finiteByRows_eq_localize (hf : (infiniteRowIndices r).Finite) :
    finiteByRows r = (finiteSet ℕ).localize (· ∈ r ⁻¹' infiniteRowIndices r) := by
  apply PcfProject.Ideal.ext
  intro s
  exact finiteByRows_small_iff_inter hf {i | s i}

/-- Number the infinite rows bijectively. Attach the old finite row
with index n to the new infinite row numbered n. Each resulting row
therefore contains at most two old rows. -/
theorem finiteByRows_regroup (hi : (infiniteRowIndices r).Infinite) :
    ∃ q : ℕ → ℕ, (∀ n, {i | q i = n}.Infinite) ∧ finiteByRows r = finiteByRows q := by
  classical
  let _ : Infinite (infiniteRowIndices r) := infinite_coe_iff.mpr hi
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := infiniteRowIndices r) (β := ℕ)
  let f (n : ℕ) := if h : n ∈ infiniteRowIndices r then e ⟨n,h⟩ else n
  have left (n : ℕ) : f (e.symm n).val = n := by
    simp [f,(e.symm n).property]
  refine ⟨fun i => f (r i),fun n => ?_,?_⟩
  · apply (show {i | r i = (e.symm n).val}.Infinite from (e.symm n).property).mono
    intro i hi'
    exact (congrArg f hi').trans (left n)
  · apply PcfProject.Ideal.ext
    intro s
    constructor
    · intro hs n
      apply ((hs (e.symm n).val).union (hs n)).subset
      rintro i ⟨his,he⟩
      change f (r i) = n at he
      by_cases hm : r i ∈ infiniteRowIndices r
      · have h : e ⟨r i,hm⟩ = n := by simpa [f,hm] using he
        exact Or.inl ⟨his,congrArg Subtype.val (e.eq_symm_apply.mpr h)⟩
      · exact Or.inr ⟨his,by simpa [f,hm] using he⟩
    · intro hs n
      exact (hs (f n)).subset fun _ he => ⟨he.1,congrArg f he.2⟩

/-- Enumerate each infinite fiber without changing the row coordinate. -/
theorem exists_equiv_prod_of_infinite_rows (hi : ∀ n, {i | r i = n}.Infinite) :
    ∃ e : ℕ ≃ ℕ × ℕ, ∀ i, (e i).1 = r i := by
  have ex (n : ℕ) : Nonempty ({i // r i = n} ≃ ℕ) := by
    let _ : Infinite {i // r i = n} := infinite_coe_iff.mpr (hi n)
    exact nonempty_equiv_of_countable
  let u (n : ℕ) := Classical.choice (ex n)
  exact ⟨(Equiv.sigmaFiberEquiv r).symm.trans
    ((Equiv.sigmaCongrRight u).trans (Equiv.sigmaEquivProd ℕ ℕ)),fun _ => rfl⟩

theorem emptyOnly_product_finiteSet_small (s : Set (ℕ × ℕ)) :
    (product (emptyOnly ℕ) (finiteSet ℕ)).Small (· ∈ s) ↔
      ∀ n : ℕ, {m | (n,m) ∈ s}.Finite :=
  ⟨fun h n => of_not_not (h n),fun h n hn => hn (h n)⟩

theorem finiteByRows_pushforward (e : ℕ ≃ ℕ × ℕ) (he : ∀ i, (e i).1 = r i) :
    (finiteByRows r).pushforward e = product (emptyOnly ℕ) (finiteSet ℕ) := by
  apply PcfProject.Ideal.ext
  intro s
  refine Iff.trans ?_ (emptyOnly_product_finiteSet_small {p | s p}).symm
  constructor
  · intro hs n
    apply ((hs n).image (fun i => (e i).2)).subset
    intro m hm
    refine ⟨e.symm (n,m),⟨?_,?_⟩,?_⟩
    · change s (e (e.symm (n,m)))
      rwa [e.apply_symm_apply]
    · rw [← he,e.apply_symm_apply]
    · simp
  · intro hs n
    apply ((hs n).image (fun m => e.symm (n,m))).subset
    rintro i ⟨his,hi⟩
    have hn : (e i).1 = n := (he i).trans hi
    refine ⟨(e i).2,?_,?_⟩
    · change s (n,(e i).2)
      rw [← hn]
      exact his
    · rw [← hn]
      exact e.symm_apply_apply i

theorem finiteByRows_equiv_product (hi : (infiniteRowIndices r).Infinite) :
    ∃ e : ℕ ≃ ℕ × ℕ, (finiteByRows r).pushforward e = product (emptyOnly ℕ) (finiteSet ℕ) := by
  obtain ⟨q,hq,heq⟩ := finiteByRows_regroup hi
  obtain ⟨e,he⟩ := exists_equiv_prod_of_infinite_rows hq
  rw [heq]
  exact ⟨e,finiteByRows_pushforward e he⟩

theorem IsSubmeasure.frechet_exh_classification {φ : Set ℕ → ℝ≥0∞}
    (h : IsSubmeasure φ) (hl : LowerSC φ) (hf : Frechet h.exh) :
    (∃ a : Set ℕ, h.exh = (finiteSet ℕ).localize (· ∈ a)) ∨
    ∃ e : ℕ ≃ ℕ × ℕ, h.exh.pushforward e = product (emptyOnly ℕ) (finiteSet ℕ) := by
  obtain ⟨r,hr⟩ := (h.frechet_exh_iff_finiteByRows hl).mp hf
  rw [hr]
  exact (infiniteRowIndices r).finite_or_infinite.imp
    (fun hfin => ⟨_,finiteByRows_eq_localize hfin⟩) finiteByRows_equiv_product

end InfinitaryCombinatorics.SetIdeal
