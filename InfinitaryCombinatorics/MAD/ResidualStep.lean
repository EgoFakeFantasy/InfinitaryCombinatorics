import InfinitaryCombinatorics.MAD.ProfileGrowth
import InfinitaryCombinatorics.MAD.PositiveCoverRows
import InfinitaryCombinatorics.MAD.AlmostDisjointRows

/-!
# A positive subfamily of rows with a growing trace

Apply the almost disjointness number to minimal profiles. Escaping all
profiles gives residual growth immediately. Otherwise a finite cover
has a positive piece on which one old member has growing width.
-/

namespace InfinitaryCombinatorics.MADTheory.BlockRows
open Set SetIdeal Cardinal

variable {C : ℕ → Set ℕ} {A : Set (Set ℕ)} {Y D : Set ℕ}

private theorem few_profiles (C : ℕ → Set ℕ) (Y E : Set ℕ)
    (size : #A < almostDisjointnessNumber) :
    #(profile C Y E '' {F : Set (Set ℕ) | F.Finite ∧ F ⊆ A ∧ F.Nonempty}) <
      almostDisjointnessNumber := by
  classical
  rcases A.finite_or_infinite with fin|inf
  · apply lt_of_lt_of_le _ aleph0_le_almostDisjointnessNumber
    apply mk_set_lt_aleph0_iff.mpr
    have small : {F : Set (Set ℕ) | F.Finite ∧ F ⊆ A ∧ F.Nonempty}.Finite :=
      fin.powerset.subset fun _ m => m.2.1
    exact small.image _
  let _ := inf.to_subtype
  have bound : #(Finset A) < almostDisjointnessNumber := by rwa [mk_finset_of_infinite]
  let read (F : Finset A) := profile C Y E (Subtype.val '' (F : Set A))
  apply lt_of_le_of_lt _ (mk_range_le.trans_lt bound : #(range read) < _)
  apply mk_le_mk_of_subset
  rintro _ ⟨F,⟨fin,sub,_⟩,rfl⟩
  have pre : (Subtype.val ⁻¹' F : Set A).Finite := fin.preimage Subtype.val_injective.injOn
  refine ⟨pre.toFinset,?_⟩
  unfold read
  rw [pre.coe_toFinset]
  congr 1
  exact image_preimage_eq_of_subset (fun a ha => ⟨⟨a,sub ha⟩,rfl⟩)

theorem grows.mono {X E : Set ℕ} (growth : grows C X D)
    (hc : ∀ n, (C n).Finite) (inc : X ⊆ Y) (sub : E ⊆ D) : grows C Y E := by
  intro r
  exact (growth r).subset fun n hn => ⟨sub hn.1,(ncard_le_ncard
    (inter_subset_inter inc Subset.rfl) ((hc n).subset inter_subset_right)).trans hn.2⟩

theorem residual_or_growth (ha : ADFamily A) (size : #A < almostDisjointnessNumber)
    (hc : ∀ n, (C n).Finite) (hl : ∀ i, {n | i ∈ C n}.Finite)
    (dis : Pairwise (fun i j => Disjoint (C i) (C j)))
    (pos : Positive (generatedMod (blockWidth C) A) (domain C Y D)) :
    (∃ S ⊆ D, S.Infinite ∧ Residual C A Y S) ∨
      ∃ e ∈ A, ∃ S ⊆ D, Positive (generatedMod (blockWidth C) A) (domain C Y S) ∧
        grows C (Y ∩ e) S := by
  obtain ⟨E,ed,grow,large⟩ := positive_rows ha hc hl dis pos
  let B := profile C Y E '' {F : Set (Set ℕ) | F.Finite ∧ F ⊆ A ∧ F.Nonempty}
  have sub : ∀ b ∈ B, b ⊆ E := by
    rintro _ ⟨_,_,rfl⟩
    exact profile_subset
  have ad : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → (b ∩ c).Finite := by
    rintro _ ⟨F,⟨hf,fa,_⟩,rfl⟩ _ ⟨G,⟨hg,ga,_⟩,rfl⟩ ne
    exact profile_inter_finite ha hc hl hf fa hg ga (fun eq => ne (congrArg _ eq))
  rcases small_ad_rows sub ad (few_profiles C Y E size) with ⟨S,se,inf,out⟩ | ⟨G,gb,fin,cov⟩
  · exact Or.inl ⟨S,se.trans ed,inf,residual_of_avoid_profiles grow se hc
      (fun F hf fa ne => out _ ⟨F,⟨hf,fa,ne⟩,rfl⟩)⟩
  rw [sUnion_eq_biUnion] at cov
  obtain ⟨b,bg,wide⟩ := positive_rows_cover (R := id) hc large fin cov
  obtain ⟨F,⟨hf,fa,ne⟩,rfl⟩ := gb bg
  obtain ⟨R,good,all⟩ := profile_growth_cover hc grow hf ne
  obtain ⟨e,ef,hit⟩ := positive_rows_cover (R := R) hc wide hf
    (finite_empty.subset fun _ m => (m.2 (all m.1)).elim)
  exact Or.inr ⟨e,fa ef,R e,((good e ef).1.trans profile_subset).trans ed,hit,(good e ef).2⟩

end InfinitaryCombinatorics.MADTheory.BlockRows
