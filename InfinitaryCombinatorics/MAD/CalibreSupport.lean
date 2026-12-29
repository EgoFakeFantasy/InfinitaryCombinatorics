import InfinitaryCombinatorics.MAD.ModuloPMap

/-!
# Calibre modulo finite sets and the supports of Katětov maps

Outside the supports of finite errors, a witness to a positive trace
retains that trace under almost inclusion. A common small upper bound
can therefore bound witnesses for only finitely many distinct generators.
-/

namespace InfinitaryCombinatorics
open Set Cardinal SetIdeal

/-- Calibre (κ, ω) of the small sets ordered by almost inclusion.
The conclusion concerns infinitely many indices, allowing repetitions. -/
def SetIdeal.ModFinCalibre {Y : Type} (K : SetIdeal Y) (κ : Cardinal.{0}) : Prop :=
  ∀ {I : Type}, κ ≤ #I → ∀ s : I → Set Y, (∀ i, K.Small (· ∈ s i)) →
    ∃ b : Set Y, K.Small (· ∈ b) ∧ {i | AlmostSubset (s i) b}.Infinite

namespace MADTheory

variable {Y : Type} {J : SetIdeal ℕ} {A : Set (Set ℕ)} {K : SetIdeal Y}
  {g : ℕ → Y} {κ : Cardinal.{0}}

/-- This bound also works at countable calibre, where it says the
non-error part of the support is finite. -/
theorem ADMod.pullbackSupport_sdiff_lt_of_calibre (ha : ADMod J A)
    (cal : ModFinCalibre K κ) (hg : KatetovMap K (generatedMod J A) g) :
    #(pullbackSupport J A K g \ finitePullbackSupport J A K g : Set (Set ℕ)) < κ := by
  let S := pullbackSupport J A K g \ finitePullbackSupport J A K g
  apply lt_of_not_ge
  intro size
  choose s hs hit using fun i : S => mem_pullbackSupport_iff.mp i.property.1
  obtain ⟨b,hb,many⟩ := cal size s hs
  have inj : Function.Injective (fun i : S => i.val) := Subtype.val_injective
  apply many
  apply ((ha.supportMod_finite (hg b hb)).preimage inj.injOn).subset
  intro i hi
  refine ⟨(hit i).1,fun small => (hit i).2 ?_⟩
  have miss : J.Small (· ∈ ((g ⁻¹' (s i \ b)) ∩ i.val : Set ℕ)) := by
    by_contra pos
    exact i.property.2 ⟨s i \ b,hi,K.subset_small (hs i) (fun _ h => h.1),(hit i).1,pos⟩
  apply J.subset_small (J.union_small miss small)
  intro n hn
  by_cases h : g n ∈ b
  · exact Or.inr ⟨h,hn.2⟩
  · exact Or.inl ⟨⟨hn.1,h⟩,hn.2⟩

/-- The supports of finite errors are countable, even if the carrier of K
is uncountable and K does not contain every finite set. -/
theorem ADMod.pullbackSupport_lt_of_calibre (ha : ADMod J A) (unc : ℵ₀ < κ)
    (cal : ModFinCalibre K κ) (hg : KatetovMap K (generatedMod J A) g) :
    #(pullbackSupport J A K g) < κ := by
  let S := pullbackSupport J A K g
  let E := finitePullbackSupport J A K g
  have small : #E < κ :=
    (le_aleph0_iff_set_countable.mpr (ha.finitePullbackSupport_countable hg)).trans_lt unc
  have sub : S ⊆ E ∪ (S \ E) := fun _ h => or_iff_not_imp_left.mpr fun no => ⟨h,no⟩
  exact (mk_le_mk_of_subset sub).trans_lt ((mk_union_le _ _).trans_lt
    (add_lt_of_lt unc.le small (ha.pullbackSupport_sdiff_lt_of_calibre cal hg)))

/-- Thinning the family leaves the original map unchanged. -/
theorem ADMod.katetovMap_calibre_iff (ha : ADMod J A) (unc : ℵ₀ < κ)
    (cal : ModFinCalibre K κ) :
    KatetovMap K (generatedMod J A) g ↔
      ∃ F : Set (Set ℕ), #F < κ ∧ F ⊆ A ∧ KatetovMap K (generatedMod J F) g := by
  constructor
  · intro hg
    exact ⟨_,ha.pullbackSupport_lt_of_calibre unc cal hg,pullbackSupport_subset,
      (ha.katetovMap_subfamily_iff hg pullbackSupport_subset).mpr Subset.rfl⟩
  · rintro ⟨F,_,sub,hg⟩ s hs
    obtain ⟨G,fin,inc,small⟩ := (generatedMod_small J F _).mp (hg s hs)
    exact (generatedMod_small J A _).mpr ⟨G,fin,inc.trans sub,small⟩

end MADTheory
end InfinitaryCombinatorics
