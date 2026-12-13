import InfinitaryCombinatorics.MAD.Graphs

/-! Endpoints and closure of the MAD spectrum under suprema indexed
by an existing member of the spectrum. -/
namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants
variable {A B : Set (Set ℕ)} {s : Set ℕ}

theorem spectrum_bounds {κ : Cardinal} (h : κ ∈ madCardinals) :
    almostDisjointnessNumber ≤ κ ∧ κ ≤ 𝔠 := by
  obtain ⟨M,hm,rfl⟩ := h
  exact ⟨almostDisjointnessNumber_le hm,
    by simpa only [mk_set,mk_nat,two_power_aleph0] using mk_set_le M⟩

theorem spectrum_max : IsGreatest madCardinals 𝔠 := by
  refine ⟨?_,fun _ h => (spectrum_bounds h).2⟩
  obtain ⟨F,hf,he⟩ := exists_vanDouwen
  let e : (ℕ × ℕ) ≃ ℕ := Classical.choice inferInstance
  have hm := mad_image e (vanDouwen_iff_graph_mad.mp hf)
  refine ⟨_,hm,le_antisymm (spectrum_bounds ⟨_,hm,rfl⟩).2 ?_⟩
  rw [mk_image_eq e.injective.image_injective,← he,← mk_image_eq graph_injective]
  exact mk_le_mk_of_subset subset_union_left

theorem spectrum_min : IsLeast madCardinals almostDisjointnessNumber :=
  ⟨exists_minimum_mad_nat,fun _ h => (spectrum_bounds h).1⟩

theorem spectrum_on {κ : Cardinal} (h : κ ∈ madCardinals) (hs : s.Infinite) :
    ∃ B, MaximalOn B s ∧ #B = κ := by
  obtain ⟨M,hm,rfl⟩ := h
  letI : Infinite s := hs.to_subtype
  let e : ℕ ≃ s := Classical.choice inferInstance
  let f (n) := (e n).val
  have hi : Function.Injective f := fun _ _ he => e.injective (Subtype.ext he)
  refine ⟨Set.image f '' M,⟨⟨?_,?_⟩,?_,?_⟩,mk_image_eq hi.image_injective⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact (hm.1.2.1 _ ha).image hi.injOn
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ ne
    rw [← image_inter hi]
    exact (hm.1.2.2 _ ha _ hb (fun he => ne (congrArg (Set.image f) he))).image _
  · rintro _ ⟨a,_,rfl⟩ _ ⟨n,_,rfl⟩
    exact (e n).property
  · intro t ht hti
    have hpre : (f ⁻¹' t).Infinite := by
      intro hf
      apply hti
      apply (hf.image f).subset
      intro x hx
      obtain ⟨n,hn⟩ := e.surjective ⟨x,ht hx⟩
      have eq : f n = x := congrArg Subtype.val hn
      exact ⟨n,show f n ∈ t from eq.symm ▸ hx,eq⟩
    obtain ⟨b,hb,hi'⟩ := hm.2 _ hpre
    refine ⟨_,mem_image_of_mem (Set.image f) hb,(hi'.image hi.injOn).mono ?_⟩
    rintro _ ⟨n,hn,rfl⟩
    exact ⟨hn.1,mem_image_of_mem _ hn.2⟩

theorem spectrum_refine (ha : MAD A) (k : A → Cardinal.{0})
    (hk : ∀ a, k a ∈ madCardinals) :
    max #A (⨆ a, k a) ∈ madCardinals := by
  classical
  choose B hb hc using fun a : A => spectrum_on (hk a) (ha.1.2.1 _ a.property)
  let P : Set ℕ → Set (Set ℕ) := Function.extend (Subtype.val : A → Set ℕ) B (fun _ => ∅)
  have eq (a : A) : P a.val = B a := Subtype.val_injective.extend_apply _ _ _
  have hP (a) (h : a ∈ A) : MaximalOn (P a) a := by
    rw [eq ⟨a,h⟩]
    exact hb _
  have hu : BddAbove (range k) := ⟨𝔠,by rintro _ ⟨a,rfl⟩; exact (spectrum_bounds (hk a)).2⟩
  let L := max #A (⨆ a, k a)
  have hl : ℵ₀ ≤ L := (aleph0_le_mk_iff.mpr ha.1.1.to_subtype).trans (le_max_left _ _)
  refine ⟨_,refinement_mad ha hP,le_antisymm ?_ (max_le (refinement_card_ge ha.1.2 hP) ?_)⟩
  · refine (mk_biUnion_le P A).trans ((mul_le_mul' (le_max_left _ _) ?_).trans_eq (mul_eq_self hl))
    apply ciSup_le'
    intro a
    rw [eq,hc]
    exact (le_ciSup hu a).trans (le_max_right _ _)
  · apply ciSup_le'
    intro a
    rw [← hc,← eq]
    exact mk_le_mk_of_subset (fun _ h => mem_refinement.mpr ⟨a.val,a.property,h⟩)

theorem spectrum_countable_sup (k : ℕ → Cardinal.{0}) (hk : ∀ n, k n ∈ madCardinals) :
    (⨆ n, k n) ∈ madCardinals := by
  obtain ⟨M,hm,he⟩ := exists_minimum_mad_nat
  let e := hm.1.1.natEmbedding M
  let q : M → ℕ := Function.invFun e
  have hq : Function.Surjective q := Function.invFun_surjective e.injective
  have h := spectrum_refine hm (k ∘ q) (fun i => hk _)
  have eq : (⨆ i, (k ∘ q) i) = ⨆ n, k n := by
    change sSup (range (k ∘ q)) = sSup (range k)
    rw [range_comp,hq.range_eq,image_univ]
  have hu : BddAbove (range k) := ⟨𝔠,by rintro _ ⟨i,rfl⟩; exact (spectrum_bounds (hk i)).2⟩
  rwa [eq,he,max_eq_right ((spectrum_bounds (hk 0)).1.trans (le_ciSup hu 0))] at h

end InfinitaryCombinatorics.MADTheory
