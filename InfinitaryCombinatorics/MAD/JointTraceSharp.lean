import InfinitaryCombinatorics.MAD.JointTraceProjection

/-!
# Sharpness on each fixed system of positive domains

Pull a minimal centered witness for 𝔭 back along the common projection.
The ideals, generators, domains and original maps can all be fixed in
advance. Only the family of constraints varies.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal SetIdeal Invariants

variable {I : Type} {J : I → SetIdeal ℕ} {A : I → Set (Set ℕ)}
    {Y : I → Set ℕ} {p : I → ℕ → ℕ} {X : Set ℕ}

theorem joint_trace_threshold [Nonempty I] (si : #I < pseudoIntersectionNumber)
    (ad : ∀ i, Admissible (J i)) (fs : ∀ i, FSigma (J i))
    (ha : ∀ i, ADMod (J i) (A i)) (fto : ∀ i, FiniteToOne (p i))
    (pos : ∀ i, Positive (generatedMod (J i) (A i)) (Y i ∩ p i ⁻¹' X)) :
    IsLeast {κ : Cardinal.{0} | ∃ (R : Type) (T : R → Set ℕ), #R = κ ∧
      (∀ i, ∀ s : Set R, s.Finite → Positive (generatedMod (J i) (A i))
        (Y i ∩ p i ⁻¹' {k ∈ X | ∀ r ∈ s, k ∈ T r})) ∧
      ¬ ∃ Z ⊆ X, (∀ r, AlmostSubset Z (T r)) ∧
        ∀ i, Positive (generatedMod (J i) (A i)) (Y i ∩ p i ⁻¹' Z)}
      pseudoIntersectionNumber := by
  constructor
  · have few : #Empty < pseudoIntersectionNumber :=
      (mk_lt_aleph0_iff.mpr inferInstance).trans (aleph0_lt_aleph_one.trans_le pseudo_bounds.1)
    obtain ⟨W,sub,_,q,fin,read⟩ := joint_trace_projection (X := X) (Y := Y)
      (T := fun _ : Empty => univ) si few ad fs ha fto (fun i _ _ => by simpa using pos i)
    obtain ⟨D,w,_⟩ := pseudo_of_splitting R0.splitting_univ
    obtain ⟨F,h,card⟩ := minimumSize_attained (P := PseudoWitness) ⟨D,w⟩
    refine ⟨F,fun r => q ⁻¹' r.val,card,?_,?_⟩
    · intro i s hs
      let B := ⋂ r ∈ s, r.val
      have inf : B.Infinite := by
        rcases s.eq_empty_or_nonempty with rfl|ne
        · simpa [B] using (infinite_univ : (univ : Set ℕ).Infinite)
        have inf := h.1 (Subtype.val '' s) (image_subset_iff.mpr fun r _ => r.property)
          (hs.image _) (ne.image _)
        exact inf.mono fun _ hz => mem_iInter₂.mpr fun r hr =>
          mem_iInter₂.mp hz r.val (mem_image_of_mem _ hr)
      intro sm
      apply (read i B).mpr inf
      apply (generatedMod (J i) (A i)).subset_small sm
      rintro k ⟨m,a,b⟩
      exact ⟨m,sub a,fun r hr => mem_iInter₂.mp b r hr⟩
    · rintro ⟨Z,_,below,live⟩
      apply h.2
      refine ⟨q '' Z,?_,fun t ht => ?_⟩
      · obtain ⟨i⟩ := ‹Nonempty I›
        intro small
        have finZ : Z.Finite := (fin _ small).subset (subset_preimage_image q Z)
        apply live i
        apply le_generatedMod
        exact (ad i).finite_small ((fto i _ finZ).subset inter_subset_right)
      · apply ((below ⟨t,ht⟩).image q).subset
        rintro _ ⟨⟨z,m,rfl⟩,out⟩
        exact ⟨z,⟨m,out⟩,rfl⟩
  · rintro κ ⟨R,T,rfl,center,fail⟩
    exact le_of_not_gt fun lt => fail (joint_positive_traces si lt ad fs ha center)

end InfinitaryCombinatorics.MADTheory
