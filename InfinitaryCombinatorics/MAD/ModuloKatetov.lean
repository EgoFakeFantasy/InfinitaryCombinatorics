import InfinitaryCombinatorics.MAD.ModuloSupportOrder
import InfinitaryCombinatorics.MAD.ModuloSupportBorel

/-!
# Katětov maps for ideals generated modulo a base ideal

For a generated source it suffices to check the base ideal and each
generator. For a generated target, maximality makes finite support an
exact test. Both directions use the actual map witnessing the reduction.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal
universe u

section Maps
variable {X Y : Type} {J : SetIdeal X} {K : SetIdeal Y}
  {A : Set (Set X)} {B : Set (Set Y)} {f : Y → X} {g : X → Y}

/-- The generator test holds for arbitrary families. -/
theorem katetovMap_from_generatedMod_iff :
    KatetovMap (generatedMod J A) K f ↔
      KatetovMap J K f ∧ ∀ a ∈ A, K.Small (· ∈ (f ⁻¹' a : Set Y)) := by
  refine ⟨fun h => ⟨fun s hs => h s (le_generatedMod J A _ hs),
    fun a ha => h a (generatedMod_mem J ha)⟩,?_⟩
  rintro ⟨h,ha⟩ s hs
  obtain ⟨F,hf,hFA,hr⟩ := (generatedMod_small J A s).mp hs
  have hu : K.Small (· ∈ (f ⁻¹' ⋃₀ F : Set Y)) := by
    clear hr
    induction F, hf using Set.Finite.induction_on with
    | empty =>
      rw [sUnion_empty,preimage_empty]
      exact K.empty_small
    | @insert a F _ _ ih =>
      rw [sUnion_insert,preimage_union]
      exact K.union_small (ha _ (hFA (mem_insert _ _))) (ih ((subset_insert _ _).trans hFA))
  exact K.subset_small (K.union_small hu (h _ hr)) fun _ hx =>
    or_iff_not_imp_left.mpr fun hn => ⟨hx,hn⟩

/-- Without maximality the remainder of each inverse image must be
checked as well as finiteness of its support. -/
theorem ADMod.katetovMap_into_generatedMod_iff (ha : ADMod J A) :
    KatetovMap K (generatedMod J A) g ↔
      ∀ s : Set Y, K.Small (· ∈ s) →
        (supportMod J A (g ⁻¹' s)).Finite ∧
        J.Small (· ∈ ((g ⁻¹' s) \ ⋃₀ supportMod J A (g ⁻¹' s) : Set X)) := by
  refine ⟨fun h s hs => ⟨ha.supportMod_finite (h s hs),ha.supportMod_covers (h s hs)⟩,?_⟩
  intro h s hs
  exact (generatedMod_small J A (g ⁻¹' s)).mpr
    ⟨_,(h s hs).1,fun _ e => e.1,(h s hs).2⟩

theorem MaximalMod.katetovMap_into_generatedMod_iff (ha : MaximalMod J A) :
    KatetovMap K (generatedMod J A) g ↔
      ∀ s : Set Y, K.Small (· ∈ s) → (supportMod J A (g ⁻¹' s)).Finite :=
  ⟨fun h s hs => (ha.generatedMod_small_iff _).mp (h s hs),
   fun h s hs => (ha.generatedMod_small_iff _).mpr (h s hs)⟩

/-- Only the target family needs to be maximal. -/
theorem MaximalMod.katetovMap_between_generatedMod_iff (ha : MaximalMod J A) :
    KatetovMap (generatedMod K B) (generatedMod J A) g ↔
      (∀ s : Set Y, K.Small (· ∈ s) → (supportMod J A (g ⁻¹' s)).Finite) ∧
      ∀ b ∈ B, (supportMod J A (g ⁻¹' b)).Finite := by
  rw [katetovMap_from_generatedMod_iff,ha.katetovMap_into_generatedMod_iff]
  exact and_congr Iff.rfl (forall_congr' fun b =>
    forall_congr' fun _ => ha.generatedMod_small_iff (g ⁻¹' b))

end Maps

section Parameters
variable {P : Type u} [TopologicalSpace P] {J : SetIdeal ℕ}
  {A F : Set (Set ℕ)}

/-- The bound on supports may be countable and need not be contained
in A. Every actual support is contained in some finite part of the bound. -/
theorem ADMod.supportMod_countable_bound_isFσ (ha : ADMod J A) (hj : FSigma J)
    {d : P → ℕ → Bool} (hd : Continuous d)
    (hs : ∀ p, (generatedMod J A).Small (fun n => d p n = true)) (hf : F.Countable) :
    ∃ C : ℕ → Set P, (∀ n, IsClosed (C n)) ∧
      {p | supportMod J A {n | d p n = true} ⊆ F} = ⋃ n, C n := by
  let V := F ∩ A
  have : Countable V := (hf.mono (show V ⊆ F from inter_subset_left)).to_subtype
  let T (t : Finset V) := Subtype.val '' (t : Set V)
  have sub (t : Finset V) : T t ⊆ V := by
    rintro _ ⟨a,_,rfl⟩
    exact a.property
  choose C closed eq using fun t : Finset V =>
    ha.supportMod_subset_isFσ hj hd hs (F := T t) (t.finite_toSet.image _)
      ((sub t).trans inter_subset_right)
  obtain ⟨q,hq⟩ := exists_surjective_nat (Finset V × ℕ)
  refine ⟨fun n => C (q n).1 (q n).2,fun n => closed _ _,?_⟩
  ext p
  let S := supportMod J A {n | d p n = true}
  constructor
  · intro h
    have fin : S.Finite := ha.supportMod_finite (s := {n | d p n = true}) (hs p)
    have ht := fin.preimage (Subtype.val_injective (p := fun a => a ∈ V)).injOn
    have mem : p ∈ ⋃ n, C ht.toFinset n := by
      rw [← eq]
      intro a hm
      exact ⟨⟨a,h hm,hm.1⟩,ht.mem_toFinset.mpr hm,rfl⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp mem
    obtain ⟨k,hk⟩ := hq (ht.toFinset,n)
    exact mem_iUnion.mpr ⟨k,by rw [hk]; exact hn⟩
  · intro h
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    have mem : p ∈ {x | supportMod J A {n | d x n = true} ⊆ T (q k).1} := by
      rw [eq]
      exact mem_iUnion.mpr ⟨(q k).2,hk⟩
    exact (show S ⊆ T (q k).1 from mem).trans ((sub _).trans inter_subset_left)

/-- The parameterization can use any source carrier. Neither maximality
of A nor a definability assumption on the source ideal K is needed. -/
theorem ADMod.katetovMap_support (ha : ADMod J A) (hj : FSigma J)
    {Y : Type} {K : SetIdeal Y} {g : ℕ → Y} (hg : KatetovMap K (generatedMod J A) g)
    {d : P → Y → Bool} (hd : Continuous d) (hs : ∀ p, K.Small (fun y => d p y = true)) :
    (∀ p, (supportMod J A (g ⁻¹' {y | d p y = true})).Finite) ∧
    (∀ a ∈ A, IsGδ {p | a ∈ supportMod J A (g ⁻¹' {y | d p y = true})}) ∧
    ∀ F : Set (Set ℕ), F.Countable → ∃ C : ℕ → Set P, (∀ n, IsClosed (C n)) ∧
      {p | supportMod J A (g ⁻¹' {y | d p y = true}) ⊆ F} = ⋃ n, C n := by
  have hc : Continuous (fun (p : P) (n : ℕ) => d p (g n)) :=
    continuous_pi fun n => (continuous_apply (g n)).comp hd
  have small (p : P) : (generatedMod J A).Small (fun n => d p (g n) = true) :=
    hg {y | d p y = true} (hs p)
  exact ⟨fun p => ha.supportMod_finite (s := {n | d p (g n) = true}) (small p),
    fun _ hm => supportMod_hit_isGδ hj hc hm,
    fun _ hf => ha.supportMod_countable_bound_isFσ hj hc small hf⟩

end Parameters
end InfinitaryCombinatorics.MADTheory
