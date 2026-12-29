import Formalizations.KatetovMaximalMADSplitting.FinalRecursionLimits
import Mathlib.Data.Nat.Pairing

namespace InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
open Set Cardinal MADTheory SetIdeal
noncomputable section

/-- Fixed countable disjoint infinite seed family. -/
def initialSeed (n : ℕ) : Set ℕ := range (Nat.pair n)

theorem initialSeed_infinite (n : ℕ) : (initialSeed n).Infinite :=
  infinite_range_of_injective (fun _ _ h => (Nat.pair_eq_pair.mp h).2)

theorem initialSeed_disjoint {n m : ℕ} (h : n ≠ m) :
    Disjoint (initialSeed n) (initialSeed m) := by
  apply disjoint_left.mpr
  rintro x ⟨a,rfl⟩ ⟨b,hb⟩
  exact h (Nat.pair_eq_pair.mp hb.symm).1

theorem initialSeed_injective : Function.Injective initialSeed := by
  intro n m h
  by_contra hn
  have hdis := initialSeed_disjoint hn
  have hx : Nat.pair n 0 ∈ initialSeed n := mem_range_self 0
  exact disjoint_left.mp hdis hx (h ▸ hx)

/-- Identity reduced images are unchanged modulo finite from the seed. -/
theorem MapSystem.identity_reduced {P : Type} [Monoid P] (M : MapSystem P) (p : P) :
    Reduced M p 1 := by
  obtain ⟨a,b,ha,hb⟩ := M.gcd_divides p 1
  exact M.right_factor_one hb

theorem identityReducedImage_equiv {P : Type} [Monoid P] (M : MapSystem P) (A : Set ℕ) :
    SetEqFin (ReducedImage M 1 1 A) A := by
  apply SetEqFin.trans (M.one_repr.image (M.repr 1 ⁻¹' A))
  rw [image_id]
  exact M.one_repr.preimage A

theorem seed_identity_in_family {P : Type} [Monoid P] (M : MapSystem P)
    {S : Set (Set ℕ)} {A : Set ℕ} (hA : A ∈ S) (hinf : A.Infinite) :
    ReducedImage M 1 1 A ∈ ReducedFamily M S :=
  ⟨(identityReducedImage_equiv M A).infinite_iff.mpr hinf,1,1,A,hA,M.identity_reduced 1,rfl⟩

private theorem bottom_eq_one (p : (⊥ : Submonoid MapClass)) : p = 1 :=
  Subtype.ext (Submonoid.mem_bot.mp p.property)

private def initialM : MapSystem (⊥ : Submonoid MapClass) :=
  mapSystemOfSubmonoid ⊥
    (fun p q _ => Or.inl ⟨1,by rw [bottom_eq_one p,bottom_eq_one q,mul_one]⟩)
    (fun _ _ => 1)
    (fun p q => ⟨p,q,by rw [mul_one],by rw [mul_one]⟩)
    (fun p q d _ _ => ⟨1,by rw [bottom_eq_one d,mul_one]⟩)

private def initialSeeds : Set (Set ℕ) := range initialSeed
private def initialColumns : Set (Set ℕ × Label) :=
  range (fun n : ℕ => (initialM.repr 1 ⁻¹' initialSeed n,Label.empty))

private theorem initial_seedIndependent : SeedIndependent initialM initialSeeds := by
  rintro A ⟨n,rfl⟩ B ⟨m,rfl⟩ p q hne
  rw [bottom_eq_one p,bottom_eq_one q] at hne ⊢
  have hnm : n ≠ m := by
    intro h
    subst m
    exact hne.elim (fun h => h rfl) (fun h => h rfl)
  have he := SetEqFin.inter (initialM.one_repr.preimage (initialSeed n))
    (initialM.one_repr.preimage (initialSeed m))
  have hf : ((id ⁻¹' initialSeed n) ∩ (id ⁻¹' initialSeed m)).Finite := by
    simp only [preimage_id]
    exact (disjoint_iff_inter_eq_empty.mp (initialSeed_disjoint hnm)) ▸ finite_empty
  exact not_infinite.mp (fun hinf => (he.infinite_iff.mp hinf) hf)

private theorem initial_col_small (n : ℕ) :
    InIdeal (ReducedFamily initialM initialSeeds) (initialM.repr 1 ⁻¹' initialSeed n) := by
  have h := inIdeal_of_mem (seed_identity_in_family initialM (mem_range_self n)
    (initialSeed_infinite n))
  have hpre : SetEqFin (initialM.repr 1 ⁻¹' initialSeed n) (initialSeed n) := by
    simpa only [preimage_id] using initialM.one_repr.preimage (initialSeed n)
  exact ideal_almost_mono h (hpre.1.trans (identityReducedImage_equiv initialM _).2)

private theorem initialColumn_card : #initialColumns ≤ ℵ₀ :=
  Cardinal.mk_range_le.trans_eq Cardinal.mk_nat

/-- Actual initial stage: trivial monoid, all disjoint seeds and one inverse
column per seed with the empty label. -/
def initialStage (E : SIndex → Set ℕ) : Stage E where
  P := ⊥
  M := initialM
  compatible _ := rfl
  seeds := initialSeeds
  seedInfinite := by rintro A ⟨n,rfl⟩; exact initialSeed_infinite n
  seedInd := initial_seedIndependent
  primitive := ∅
  primitive_mem := by simp
  primitive_carries := by simp
  generates := by
    intro p
    refine ⟨[],by simp,?_⟩
    exact (Submonoid.mem_bot.mp p.property).symm
  small := initialColumns
  small_ideal := by
    rintro A l ⟨n,hn⟩
    have he : A = initialM.repr 1 ⁻¹' initialSeed n := (congrArg Prod.fst hn).symm
    rw [he]
    exact initial_col_small n
  primitive_count := by
    intro l
    simp
    exact Cardinal.aleph0_pos.trans aleph0_lt_splittingNumber
  small_count := by
    intro l
    let q : {A : Set ℕ | (A,l) ∈ initialColumns} → initialColumns :=
      fun A => ⟨(A,l),A.property⟩
    have hi : Function.Injective q := by
      intro a b h
      exact Subtype.ext (congrArg (fun x : initialColumns => x.val.1) h)
    exact (mk_le_of_injective hi).trans_lt (initialColumn_card.trans_lt aleph0_lt_splittingNumber)
  inverseBook := by
    rintro A ⟨n,rfl⟩ p
    rw [bottom_eq_one p]
    let D : ℕ → Set ℕ := fun k => if k=0 then initialM.repr 1 ⁻¹' initialSeed n else ∅
    have hD : (⋃ k,D k) = initialM.repr 1 ⁻¹' initialSeed n := by
      ext x
      constructor
      · intro hx
        obtain ⟨k,hk⟩ := mem_iUnion.mp hx
        by_cases h : k=0
        · simpa [D,h] using hk
        · simp [D,h] at hk
      · intro hx
        exact mem_iUnion.mpr ⟨0,by simpa [D] using hx⟩
    refine ⟨D,?_ ,?_ ,Or.inl ⟨1,?_⟩⟩
    · rw [hD]
      exact ⟨AlmostSubset.refl _,AlmostSubset.refl _⟩
    · intro k
      by_cases hk : k=0
      · right; refine ⟨Label.empty,?_ ,?_⟩
        · exact ⟨n,by simp [D,hk]⟩
        · intro i; exact i.property.elim
      · exact Or.inl (by simp [D,hk])
    · intro k hk
      simp [D,show k ≠ 0 by omega]

theorem initialStage_card (E : SIndex → Set ℕ) : (initialStage E).CardLE ℵ₀ := by
  constructor
  · let q : (⊥ : Submonoid MapClass) → Unit := fun _ => ()
    have hq : Function.Injective q := fun a b _ =>
      (bottom_eq_one a).trans (bottom_eq_one b).symm
    exact (mk_le_of_injective hq).trans Cardinal.mk_le_aleph0
  · refine ⟨Cardinal.mk_range_le.trans_eq Cardinal.mk_nat,?_ ,initialColumn_card⟩
    change #(∅ : Set (MapClass × Label)) ≤ ℵ₀
    simp

theorem initialSeed_mem_stage (E : SIndex → Set ℕ) (n : ℕ) :
    initialSeed n ∈ (initialStage E).seeds := mem_range_self n

end
end InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
