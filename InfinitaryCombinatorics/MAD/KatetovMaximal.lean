import InfinitaryCombinatorics.MAD.KatetovRestriction

/-! Greatest, maximal, and uniform MAD ideals are different notions.
Guzmán, *Katětov order on MAD families*, §5, Definition 29 and
Proposition 30 (García-Ferreira–Hrušák). The restrictions live on the
actual positive sets; we explicitly transport them to ℕ when applying
maximality among MAD families on ℕ. -/
namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Cardinal

section Transport
variable {X Y : Type} {A : Set (Set X)}

def relabel (e : X ≃ Y) (A : Set (Set X)) := (fun a => e '' a) '' A

theorem relabel_mad (e : X ≃ Y) (ha : MAD A) : MAD (relabel e A) := by
  refine ⟨⟨ha.1.1.image e.injective.image_injective.injOn,?_,?_⟩,?_⟩
  · rintro _ ⟨a,h,rfl⟩
    exact (ha.1.2.1 _ h).image e.injective.injOn
  · rintro _ ⟨a,h,rfl⟩ _ ⟨b,k,rfl⟩ ne
    rw [← image_inter e.injective]
    exact (ha.1.2.2 _ h _ k fun eq => ne (eq ▸ rfl)).image e
  · intro s hs
    obtain ⟨a,hm,hh⟩ := ha.2 _ (hs.image e.symm.injective.injOn)
    refine ⟨e '' a,mem_image_of_mem _ hm,?_⟩
    apply (hh.image e.injective.injOn).mono
    rintro _ ⟨x,⟨⟨y,hy,rfl⟩,hx⟩,rfl⟩
    exact ⟨by simpa using hy,mem_image_of_mem e hx⟩

theorem relabel_ideal (e : X ≃ Y) (A : Set (Set X)) {s : Set X} :
    InIdeal (relabel e A) (e '' s) ↔ InIdeal A s := by
  constructor
  · intro hs
    have h (t) (ht : t ∈ relabel e A) : InIdeal A (e.symm '' t) := by
      obtain ⟨a,ha,rfl⟩ := ht
      rw [e.symm_image_image]; exact inIdeal_of_mem ha
    simpa only [e.symm_image_image] using hs.image h
  exact fun h => h.image (fun _ ha => inIdeal_of_mem (mem_image_of_mem _ ha))

theorem relabel_katetov (e : X ≃ Y) (A : Set (Set X)) :
    Katetov (generatedIdeal A) (generatedIdeal (relabel e A)) ∧
    Katetov (generatedIdeal (relabel e A)) (generatedIdeal A) := by
  refine ⟨⟨e.symm,fun s h => ?_⟩,⟨e,fun t h => ?_⟩⟩
  · rw [← e.image_eq_preimage_symm]
    exact (relabel_ideal e A).mpr h
  apply (relabel_ideal e A).mp
  exact InIdeal.mono h (image_preimage_subset _ _)

end Transport

/-- Maximal in the preorder: any MAD ideal above this one reduces back. -/
def KatetovMaximal (A : Set (Set ℕ)) : Prop :=
  MAD A ∧ ∀ B : Set (Set ℕ), MAD B →
    Katetov (generatedIdeal A) (generatedIdeal B) →
    Katetov (generatedIdeal B) (generatedIdeal A)

/-- The other direction always holds by the inclusion of carriers. -/
def KatetovUniform (A : Set (Set ℕ)) : Prop :=
  MAD A ∧ ∀ s, ¬ InIdeal A s →
    Katetov (generatedIdeal (traceFamily A s)) (generatedIdeal A)

variable {A B : Set (Set ℕ)} {s : Set ℕ}

theorem KatetovTop.maximal (ha : KatetovTop A) : KatetovMaximal A :=
  ⟨ha.1,fun _ hb _ => ha.2 _ hb⟩

theorem KatetovUniform.equivalent (ha : KatetovUniform A) (hs : ¬ InIdeal A s) :
    Katetov (generatedIdeal A) (generatedIdeal (traceFamily A s)) ∧
    Katetov (generatedIdeal (traceFamily A s)) (generatedIdeal A) :=
  ⟨⟨Subtype.val,(traceFamily_map A s).1⟩,ha.2 s hs⟩

theorem KatetovMaximal.uniform (ha : KatetovMaximal A) : KatetovUniform A := by
  refine ⟨ha.1,fun s hs => ?_⟩
  have hi : s.Infinite := fun h => hs (inIdeal_of_finite A h)
  obtain ⟨g,hg⟩ := Function.Embedding.schroeder_bernstein
    (Subtype.val_injective (p := fun n => n ∈ s)) (hi.natEmbedding _).injective
  let e : s ≃ ℕ := Equiv.ofBijective g hg
  have tr := (relabel_katetov e (traceFamily A s)).1
  have inc : Katetov (generatedIdeal A) (generatedIdeal (traceFamily A s)) :=
    ⟨Subtype.val,(traceFamily_map A s).1⟩
  exact tr.trans (ha.2 _ (relabel_mad e (traceFamily_mad ha.1 hs)) (inc.trans tr))

/-- A usable form of uniformity on the original carrier. A witness maps
into the positive set and pulls old small sets back to small sets. -/
theorem katetovUniform_iff : KatetovUniform A ↔
    MAD A ∧ ∀ s, ¬ InIdeal A s → ∃ f : ℕ → ℕ, range f ⊆ s ∧
      KatetovMap (generatedIdeal A) (generatedIdeal A) f := by
  constructor
  · rintro ⟨ha,h⟩
    refine ⟨ha,fun s hs => ?_⟩
    obtain ⟨f,hf⟩ := h s hs
    exact ⟨Subtype.val ∘ f, range_subset_iff.mpr (fun n => (f n).property),
      fun t ht => hf _ ((traceFamily_map A s).1 t ht)⟩
  rintro ⟨ha,h⟩
  refine ⟨ha,fun s hs => ?_⟩
  obtain ⟨f,hi,hf⟩ := h s hs
  let g : ℕ → s := fun n => ⟨f n,hi (mem_range_self n)⟩
  exact ⟨g,fun t ht => InIdeal.mono (hf (Subtype.val '' t) (traceFamily_ideal.mp ht))
    (fun n hn => mem_image_of_mem (Subtype.val : s → ℕ) (show g n ∈ t from hn))⟩

/-- It suffices to check the point fibres and the original generators.
This version does not assume that the endomorphism is onto. -/
theorem uniform_of_generator_maps (ha : MAD A)
    (h : ∀ s, ¬ InIdeal A s → ∃ f : ℕ → ℕ, range f ⊆ s ∧ Function.Injective f ∧
      ∀ a ∈ A, InIdeal A (f ⁻¹' a)) : KatetovUniform A := by
  refine katetovUniform_iff.mpr ⟨ha,fun s hs => ?_⟩
  obtain ⟨f,hf,inj,hp⟩ := h _ hs
  exact ⟨f,hf,katetovMap_generated_iff.mpr ⟨fun i => inIdeal_of_finite _
    (show (f ⁻¹' {i}).Finite from (finite_singleton i).preimage inj.injOn),hp⟩⟩

/-- A reduction out of a weakly tight ideal yields a reverse reduction
on a positive restriction, using the original witness on a thinner set. -/
theorem WeaklyTight.reverse_trace (ha : WeaklyTight A) (hb : MAD B)
    {f : ℕ → ℕ} (hf : KatetovMap (generatedIdeal A) (generatedIdeal B) f)
    (hs : ¬ InIdeal B s) :
    ∃ t ⊆ s, ¬ InIdeal B t ∧ ¬ InIdeal A (f '' t) ∧
      Katetov (generatedIdeal B) (generatedIdeal (traceFamily A (f '' t))) := by
  obtain ⟨t,ht,hp,hq,e,_,he⟩ := ha.equiv_trace hb hf hs
  refine ⟨t,ht,hp,hq,?_⟩
  have inc : Katetov (generatedIdeal B) (generatedIdeal (traceFamily B t)) :=
    ⟨Subtype.val,(traceFamily_map B t).1⟩
  refine inc.trans ⟨e.symm,fun r h => ?_⟩
  rw [← e.image_eq_preimage_symm]
  exact (he r).mp h

/-- García-Ferreira–Hrušák, as quoted in Guzmán, Proposition 30. -/
theorem WeaklyTight.maximal_of_uniform (ha : WeaklyTight A) (hu : KatetovUniform A) :
    KatetovMaximal A := by
  refine ⟨hu.1,fun B hb hk => ?_⟩
  obtain ⟨f,hf⟩ := hk
  obtain ⟨t,_,_,hp,h⟩ := ha.reverse_trace hb hf (ideal_proper_of_infinite_ad hb.1)
  exact h.trans (hu.2 (f '' t) hp)

theorem WeaklyTight.maximal_iff_uniform (ha : WeaklyTight A) :
    KatetovMaximal A ↔ KatetovUniform A :=
  ⟨KatetovMaximal.uniform,ha.maximal_of_uniform⟩

theorem Tight.maximal_iff_uniform (ha : Tight A) :
    KatetovMaximal A ↔ KatetovUniform A :=
  ha.weaklyTight.maximal_iff_uniform

end InfinitaryCombinatorics.MADTheory
