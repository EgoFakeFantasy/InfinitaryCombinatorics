import InfinitaryCombinatorics.MAD.Modulo

/-!
# Finite supports modulo an ideal

Adjoin a family to an ideal on an arbitrary base. For a set in the
resulting ideal, its positive traces on an almost disjoint family form
the least finite subfamily covering the set modulo the original ideal.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal
universe u
variable {X : Type u}

/-- Adjoin the members of A to J using the predicate-family construction. -/
def generatedMod (J : SetIdeal X) (A : Set (Set X)) : SetIdeal X :=
  PcfProject.idealOfFamily _
    (PcfProject.idealFamilyAdjoinFamily_isIdeal J (fun (a : A) x => x ∈ a.val))

theorem generatedMod_small (J : SetIdeal X) (A : Set (Set X)) (s : Set X) :
    (generatedMod J A).Small (· ∈ s) ↔
      ∃ F : Set (Set X), F.Finite ∧ F ⊆ A ∧ J.Small (· ∈ (s \ ⋃₀ F : Set X)) := by
  constructor
  · rintro ⟨p,hp,t,ht⟩
    refine ⟨Subtype.val '' (t : Set A),t.finite_toSet.image _,?_,J.subset_small hp ?_⟩
    · rintro _ ⟨a,_,rfl⟩
      exact a.property
    · rintro x ⟨hx,hn⟩
      rcases ht x hx with h|⟨a,ha,hxa⟩
      · exact h
      · exact (hn ⟨a.val,⟨a,ha,rfl⟩,hxa⟩).elim
  · rintro ⟨F,hf,hFA,hs⟩
    have ht := hf.preimage (Subtype.val_injective (p := fun a => a ∈ A)).injOn
    refine ⟨(· ∈ (s \ ⋃₀ F : Set X)),hs,ht.toFinset,fun x hx => ?_⟩
    by_cases h : x ∈ ⋃₀ F
    · obtain ⟨a,ha,hxa⟩ := h
      exact Or.inr ⟨⟨a,hFA ha⟩,ht.mem_toFinset.mpr ha,hxa⟩
    · exact Or.inl ⟨hx,h⟩

theorem generatedMod_fin (A : Set (Set X)) :
    generatedMod (PcfProject.Ideal.finiteSet X) A = generatedIdeal A := by
  apply PcfProject.Ideal.ext
  intro p
  refine (generatedMod_small _ _ {x | p x}).trans ?_
  simp only [sUnion_eq_biUnion]
  rfl

theorem le_generatedMod (J : SetIdeal X) (A : Set (Set X)) :
    PcfProject.Ideal.Le J (generatedMod J A) :=
  fun _ h => PcfProject.idealFamily_subset_adjoinFamily J (fun (a : A) x => x ∈ a.val) h

theorem generatedMod_mem (J : SetIdeal X) {A : Set (Set X)} {a : Set X} (ha : a ∈ A) :
    (generatedMod J A).Small (· ∈ a) :=
  PcfProject.idealFamilyAdjoinFamily_mem J (fun (b : A) x => x ∈ b.val) ⟨a,ha⟩

def supportMod (J : SetIdeal X) (A : Set (Set X)) (s : Set X) : Set (Set X) :=
  {a ∈ A | Positive J (s ∩ a)}

variable {J : SetIdeal X} {A F : Set (Set X)} {s : Set X}

private theorem small_inter_sUnion (hf : F.Finite)
    (h : ∀ a ∈ F, J.Small (· ∈ (s ∩ a : Set X))) :
    J.Small (· ∈ (s ∩ ⋃₀ F : Set X)) := by
  induction F, hf using Set.Finite.induction_on with
  | empty =>
    rw [sUnion_empty,inter_empty]
    exact J.empty_small
  | @insert a F _ _ ih =>
    rw [sUnion_insert,inter_union_distrib_left]
    exact J.union_small (h _ (mem_insert _ _)) (ih fun b hb => h b (Or.inr hb))

theorem ADMod.supportMod_subset_of_small (ha : ADMod J A) (hf : F.Finite) (hFA : F ⊆ A)
    (hs : J.Small (· ∈ (s \ ⋃₀ F : Set X))) : supportMod J A s ⊆ F := by
  intro a hm
  by_contra hn
  have hi : J.Small (· ∈ (a ∩ ⋃₀ F : Set X)) :=
    small_inter_sUnion hf fun b hb => ha.2 a hm.1 b (hFA hb) (fun e => hn (e.symm ▸ hb))
  apply hm.2
  refine J.subset_small (J.union_small hs hi) ?_
  intro x hx
  by_cases h : x ∈ ⋃₀ F
  · exact Or.inr ⟨hx.2,h⟩
  · exact Or.inl ⟨hx.1,h⟩

theorem ADMod.supportMod_finite (ha : ADMod J A)
    (hs : (generatedMod J A).Small (· ∈ s)) : (supportMod J A s).Finite := by
  obtain ⟨F,hf,hFA,h⟩ := (generatedMod_small J A s).mp hs
  exact hf.subset (ha.supportMod_subset_of_small hf hFA h)

/-- Among finite subfamilies, those covering s modulo J are exactly
those containing all positive traces of s. -/
theorem ADMod.supportMod_subset_iff (ha : ADMod J A)
    (hs : (generatedMod J A).Small (· ∈ s)) (hf : F.Finite) (hFA : F ⊆ A) :
    supportMod J A s ⊆ F ↔ J.Small (· ∈ (s \ ⋃₀ F : Set X)) := by
  refine ⟨fun hsub => ?_,ha.supportMod_subset_of_small hf hFA⟩
  obtain ⟨G,hg,hGA,hr⟩ := (generatedMod_small J A s).mp hs
  have hi : J.Small (· ∈ (s ∩ ⋃₀ (G \ F) : Set X)) := by
    apply small_inter_sUnion (hg.subset sdiff_subset)
    intro a hm
    by_contra hn
    exact hm.2 (hsub ⟨hGA hm.1,hn⟩)
  refine J.subset_small (J.union_small hr hi) ?_
  rintro x ⟨hx,hn⟩
  by_cases hm : x ∈ ⋃₀ G
  · obtain ⟨a,ha',hxa⟩ := hm
    exact Or.inr ⟨hx,a,⟨ha',fun e => hn ⟨a,e,hxa⟩⟩,hxa⟩
  · exact Or.inl ⟨hx,hm⟩

theorem ADMod.supportMod_covers (ha : ADMod J A)
    (hs : (generatedMod J A).Small (· ∈ s)) :
    J.Small (· ∈ (s \ ⋃₀ supportMod J A s : Set X)) :=
  (ha.supportMod_subset_iff hs (ha.supportMod_finite hs) (fun _ h => h.1)).mp Subset.rfl

theorem ADMod.generatedMod_proper (ha : ADMod J A) (hi : A.Infinite) :
    (generatedMod J A).IsProper := by
  intro hs
  have h : (supportMod J A univ).Finite := ha.supportMod_finite (s := univ) hs
  apply hi (h.subset ?_)
  intro a hm
  exact ⟨hm,by rw [univ_inter]; exact ha.1 a hm⟩

end InfinitaryCombinatorics.MADTheory
