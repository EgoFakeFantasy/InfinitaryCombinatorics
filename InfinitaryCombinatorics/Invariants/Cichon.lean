import InfinitaryCombinatorics.Invariants.CategoryFormula
import InfinitaryCombinatorics.Invariants.CichonCross
import InfinitaryCombinatorics.Invariants.Localization
import InfinitaryCombinatorics.Invariants.PatternPacking

/-! Cichoń's diagram. The two uses of localization are successive.
First bound endpoints. Only then encode finite pattern tables of a
common size and localize their codes. -/
namespace InfinitaryCombinatorics.Invariants.Cichon
open Set Cardinal SetIdeal

abbrev NullSet := {A : Set Real₂ // nullIdeal.Small (· ∈ A)}

theorem category_reduction :
    ∃ enc : NullSet → Pattern → ℕ → ℕ, ∃ B : NullSet → NullSet → Set Real₂,
      (∀ a b, category.Small (· ∈ B a b)) ∧ ∀ a b p f, strikes f ⊆ a.val →
        strikes (enc a p) ⊆ b.val → avoid p f ⊆ B a b := by
  obtain ⟨w,hw⟩ := null_localization
  choose S hs hcatch using fun a : NullSet => hw a.val a.property
  let g (a : NullSet) (n : ℕ) := (S a n).sup id
  choose enc he using fun a => pack_patterns (g a) w
  choose B hB hsub using fun a b => he a (S b) (hs b)
  refine ⟨enc,B,hB,fun a b p f hf hp => hsub a b p f ?_ (hcatch b _ hp)⟩
  obtain ⟨N,hN⟩ := hcatch a f hf
  exact ⟨N,fun n hn => Finset.le_sup (f := id) (hN n hn)⟩

theorem add_null_le_add_category : additivity nullIdeal ≤ additivity category := by
  apply (completeBelow_iff_add category_admissible _).mp
  intro ι hi A hA
  obtain ⟨enc,B,hB,hsub⟩ := category_reduction
  choose p f hf using fun i => category_basis (s := A i) (hA i)
  have small (g : ι → ℕ → ℕ) : ∃ a : NullSet, ∀ i, strikes (g i) ⊆ a.val := by
    have h := (completeBelow_iff_add null_admissible _).mpr le_rfl hi
      (fun i => strikes (g i)) (fun i => strikes_small _)
    exact ⟨⟨_,h⟩,fun i => subset_iUnion (fun j => strikes (g j)) i⟩
  obtain ⟨a,ha⟩ := small f
  obtain ⟨b,hb⟩ := small (fun i => enc a (p i))
  apply category.subset_small (hB a b)
  intro x hx
  obtain ⟨i,hi'⟩ := mem_iUnion.mp hx
  exact hsub a b _ _ (ha i) (hb i) (hf i hi')

theorem cof_category_le_cof_null : cofinality category ≤ cofinality nullIdeal := by
  obtain ⟨A,hA,he⟩ := minimum_basis nullIdeal
  obtain ⟨enc,B,hB,hsub⟩ := category_reduction
  let inc (i : A) : NullSet := ⟨i.val,hA.1 _ i.property⟩
  let C (p : A × A) := B (inc p.1) (inc p.2)
  have hc : Basis category (range C) := by
    constructor
    · rintro _ ⟨p,rfl⟩
      exact hB _ _
    · intro s hs
      obtain ⟨p,f,hf⟩ := category_basis hs
      obtain ⟨a,ha,ha'⟩ := hA.2 _ (strikes_small f)
      obtain ⟨b,hb,hb'⟩ := hA.2 _ (strikes_small (enc (inc ⟨a,ha⟩) p))
      exact ⟨_,mem_range_self (f := C) (⟨a,ha⟩,⟨b,hb⟩),
        hf.trans (hsub (inc ⟨a,ha⟩) (inc ⟨b,hb⟩) p f ha' hb')⟩
  have hi := aleph_one_le_add_null.trans
    ((add_le_cov null_admissible).trans (cov_le_cof null_admissible))
  refine (minimumSize_le hc).trans (mk_range_le.trans ?_)
  simp only [mk_prod,lift_id,he,mul_eq_self (aleph0_lt_aleph_one.le.trans hi),le_refl]

/-- All generating inequalities, including both outer bounds, and the
two dependent values. Transitive consequences follow by composition. -/
theorem diagram :
    ℵ₁ ≤ additivity nullIdeal ∧
    additivity nullIdeal ≤ covering nullIdeal ∧
    additivity nullIdeal ≤ additivity category ∧
    covering nullIdeal ≤ uniformity category ∧
    additivity category ≤ boundingNumber ∧
    additivity category ≤ covering category ∧
    boundingNumber ≤ uniformity category ∧
    boundingNumber ≤ dominatingNumber ∧
    covering category ≤ dominatingNumber ∧
    covering category ≤ uniformity nullIdeal ∧
    uniformity category ≤ cofinality category ∧
    dominatingNumber ≤ cofinality category ∧
    uniformity nullIdeal ≤ cofinality nullIdeal ∧
    cofinality category ≤ cofinality nullIdeal ∧
    cofinality nullIdeal ≤ 𝔠 ∧
    additivity category = min boundingNumber (covering category) ∧
    cofinality category = max dominatingNumber (uniformity category) :=
  ⟨aleph_one_le_add_null,add_le_cov null_admissible,add_null_le_add_category,
    cov_null_le_non_category,add_category_le_b,add_le_cov category_admissible,b_le_non_category,
    bounding_le_dominating,cov_category_le_d,cov_category_le_non_null,
    non_le_cof category_admissible.1,d_le_cof_category,non_le_cof null_proper,
    cof_category_le_cof_null,cof_null_le_continuum,add_category_eq,cof_category_eq⟩

end InfinitaryCombinatorics.Invariants.Cichon
