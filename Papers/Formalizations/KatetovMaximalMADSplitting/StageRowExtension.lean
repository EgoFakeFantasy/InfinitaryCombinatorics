import Formalizations.KatetovMaximalMADSplitting.StageState

namespace InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
open Set Cardinal MADTheory SetIdeal

variable {E : SIndex → Set ℕ} (a : Stage E)

/-- The new seed is separated from every old seed under all old maps. -/
theorem Stage.rowSeed_cross {Y : Set ℕ} (hY : Y ∈ Orthogonal a.family)
    {A : Set ℕ} (hA : A ∈ a.seeds) (p q : a.P) :
    ((a.M.repr p ⁻¹' Y) ∩ (a.M.repr q ⁻¹' A)).Finite := by
  have hI : InIdeal a.family (ReducedImage a.M p q A) :=
    reducedImage_small a.M a.seeds p q hA
  have hsmall : (generatedIdeal a.family).Small (· ∈ ReducedImage a.M p q A) := by
    exact hI
  have hf := (orthogonal_generated_iff.mpr hY) _ hsmall
  apply (hf.preimage (a.M.injective p).injOn).subset
  intro n hn
  exact ⟨hn.1,⟨n,hn.2,rfl⟩⟩

theorem Stage.rowSeed_independent {Y : Set ℕ} (hY : Y ∈ Orthogonal a.family)
    (hself : ∀ p q : a.P, p ≠ q →
      ((a.M.repr p ⁻¹' Y) ∩ (a.M.repr q ⁻¹' Y)).Finite) :
    SeedIndependent a.M (insert Y a.seeds) := by
  intro A hA B hB p q hn
  rcases mem_insert_iff.mp hA with eA|hA
  · rcases mem_insert_iff.mp hB with eB|hB
    · rw [eA,eB] at hn ⊢
      exact hself p q (hn.resolve_left (not_not_intro rfl))
    · rw [eA]
      exact Stage.rowSeed_cross a hY hB p q
  · rcases mem_insert_iff.mp hB with eB|hB
    · rw [eB,inter_comm]
      exact Stage.rowSeed_cross a hY hA q p
    · exact a.seedInd A hA B hB p q hn

/-- All old reduced generators persist when the seed set is enlarged. -/
theorem Stage.rowFamily_mono (Y : Set ℕ) :
    a.family ⊆ ReducedFamily a.M (insert Y a.seeds) := by
  rintro _ ⟨hi,p,q,A,hA,hr,rfl⟩
  exact ⟨hi,p,q,A,mem_insert_of_mem _ hA,hr,rfl⟩

/-- The exact ledger requirement for the one new seed. It describes actual
preimages by labelled columns and records the whole union when the columns
are not eventually empty. -/
def Stage.RowBook (a : Stage E) (Y : Set ℕ) (R : Set (Set ℕ × Label)) : Prop :=
  ∀ p : a.P,
    ∃ C : ℕ → Set ℕ, SetEqFin (a.M.repr p ⁻¹' Y) (⋃ n,C n) ∧
      (∀ n, C n = ∅ ∨ ∃ l, (C n,l) ∈ R ∧ l.Carries E (C n)) ∧
      ((∃ N, ∀ n ≥ N, C n = ∅) ∨
        ∃ l, ((⋃ n,C n),l) ∈ R ∧ l.TailCarries E C)

/-- Row extension (Lemma 4): retain the entire monoid and primitive data,
adjoin one seed, and record its inverse images. -/
def Stage.rowExtension
    (Y : Set ℕ) (hInf : Y.Infinite) (hOrth : Y ∈ Orthogonal a.family)
    (hself : ∀ p q : a.P, p ≠ q →
      ((a.M.repr p ⁻¹' Y) ∩ (a.M.repr q ⁻¹' Y)).Finite)
    (R : Set (Set ℕ × Label)) (hR : #R < R0.splittingNumber)
    (hfresh : ∀ r ∈ R, r.2 ∉ a.labels)
    (hIdeal : ∀ C l, (C,l) ∈ R → InIdeal (ReducedFamily a.M (insert Y a.seeds)) C)
    (hBook : a.RowBook Y R) : Stage E where
  P := a.P
  M := a.M
  compatible := a.compatible
  seeds := insert Y a.seeds
  seedInfinite := by
    intro A hA
    rcases mem_insert_iff.mp hA with rfl|hA
    · exact hInf
    · exact a.seedInfinite A hA
  seedInd := a.rowSeed_independent hOrth hself
  primitive := a.primitive
  primitive_mem := a.primitive_mem
  primitive_carries := a.primitive_carries
  generates := a.generates
  small := a.small ∪ R
  small_ideal := by
    intro C l hC
    rcases hC with hC|hC
    · obtain ⟨G,hG,hGA,hcov⟩ := a.small_ideal C l hC
      exact ⟨G,hG,hGA.trans (a.rowFamily_mono Y),hcov⟩
    · exact hIdeal C l hC
  primitive_count := a.primitive_count
  small_count := by
    intro l
    by_cases hl : l ∈ a.labels
    · have hs : {C : Set ℕ | (C,l) ∈ a.small ∪ R} ⊆
          {C : Set ℕ | (C,l) ∈ a.small} := by
        intro C hC
        exact hC.resolve_right (fun h => hfresh (C,l) h hl)
      exact (mk_le_mk_of_subset hs).trans_lt (a.small_count l)
    · have hs : {C : Set ℕ | (C,l) ∈ a.small ∪ R} ⊆ Prod.fst '' R := by
        intro C hC
        rcases hC with h|h
        · exact False.elim (hl (Or.inr ⟨(C,l),h,rfl⟩))
        · exact ⟨(C,l),h,rfl⟩
      exact (mk_le_mk_of_subset hs).trans_lt (mk_image_le.trans_lt hR)
  inverseBook := by
    intro A hA p
    rcases mem_insert_iff.mp hA with rfl|hA
    · obtain ⟨C,hC,hcol,htail⟩ := hBook p
      refine ⟨C,hC,fun n => ?_,?_⟩
      · obtain h|⟨l,hl,hcarry⟩ := hcol n
        · exact Or.inl h
        · exact Or.inr ⟨l,Or.inr hl,hcarry⟩
      · obtain h|⟨l,hl,hcarry⟩ := htail
        · exact Or.inl h
        · exact Or.inr ⟨l,Or.inr hl,hcarry⟩
    · obtain ⟨C,hC,hcol,htail⟩ := a.inverseBook A hA p
      refine ⟨C,hC,fun n => ?_,?_⟩
      · obtain h|⟨l,hl,hcarry⟩ := hcol n
        · exact Or.inl h
        · exact Or.inr ⟨l,Or.inl hl,hcarry⟩
      · obtain h|⟨l,hl,hcarry⟩ := htail
        · exact Or.inl h
        · exact Or.inr ⟨l,Or.inl hl,hcarry⟩

theorem Stage.rowExtension_extends
    (Y : Set ℕ) (hInf : Y.Infinite) (hOrth : Y ∈ Orthogonal a.family)
    (hself : ∀ p q : a.P, p ≠ q →
      ((a.M.repr p ⁻¹' Y) ∩ (a.M.repr q ⁻¹' Y)).Finite)
    (R : Set (Set ℕ × Label)) (hR : #R < R0.splittingNumber)
    (hfresh : ∀ r ∈ R, r.2 ∉ a.labels)
    (hIdeal : ∀ C l, (C,l) ∈ R → InIdeal (ReducedFamily a.M (insert Y a.seeds)) C)
    (hBook : a.RowBook Y R) :
    (a.rowExtension Y hInf hOrth hself R hR hfresh hIdeal hBook).FreshExtends a := by
  refine ⟨⟨le_rfl,subset_insert _ _,Subset.rfl,subset_union_left,fun _ _ => rfl⟩,
    ?_,?_⟩
  · exact fun r hr hn => False.elim (hn hr)
  · exact fun r hr hn => hfresh r (hr.resolve_left hn)

/-- The row-step interface with precise differences of every recorded family. -/
theorem Stage.rowStep_of_extension
    (Y : Set ℕ) (hInf : Y.Infinite) (hOrth : Y ∈ Orthogonal a.family)
    (hself : ∀ p q : a.P, p ≠ q →
      ((a.M.repr p ⁻¹' Y) ∩ (a.M.repr q ⁻¹' Y)).Finite)
    (R : Set (Set ℕ × Label)) (hR : #R < R0.splittingNumber)
    (hfresh : ∀ r ∈ R, r.2 ∉ a.labels)
    (hIdeal : ∀ C l, (C,l) ∈ R → InIdeal (ReducedFamily a.M (insert Y a.seeds)) C)
    (hBook : a.RowBook Y R)
    (X : ℕ → Set ℕ) (hHit : {n | (X n ∩ Y).Infinite}.Infinite) :
    ∃ b : Stage E, a.RowStep b X ∧ b.P = a.P ∧ b.primitive = a.primitive ∧
      (Cardinal.mk ↥(b.seeds \ a.seeds)) ≤ 1 ∧
      (Cardinal.mk ↥(b.small \ a.small)) ≤ #R := by
  let b := a.rowExtension Y hInf hOrth hself R hR hfresh hIdeal hBook
  refine ⟨b,⟨a.rowExtension_extends Y hInf hOrth hself R hR hfresh hIdeal hBook,
    Y,mem_insert _ _,hHit⟩,rfl,rfl,?_,?_⟩
  · have hs : b.seeds \ a.seeds ⊆ {Y} := by
      intro A hA
      exact mem_singleton_iff.mpr ((mem_insert_iff.mp hA.1).resolve_right hA.2)
    exact (mk_le_mk_of_subset hs).trans (by simp)
  · exact mk_le_mk_of_subset (fun r hr => hr.1.resolve_left hr.2)

end InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
