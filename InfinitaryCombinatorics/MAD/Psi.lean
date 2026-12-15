import InfinitaryCombinatorics.Bridges.TopologyByExample.PsiTopology
import InfinitaryCombinatorics.MAD.Escape

/-! Compact subsets of the Isbell–Mrówka space and the generated ideal. -/
namespace InfinitaryCombinatorics.TBE.PsiSpace
open Set MADTheory
variable {A : Set (Set ℕ)} {s : Set ℕ}

theorem point_mem_closure_iff (a : A) :
    point a ∈ closure (nat '' s) ↔ (s ∩ a.val).Infinite := by
  classical
  constructor
  · intro h hf
    obtain ⟨_,hm,n,hn,rfl⟩ := mem_closure_iff.mp h _ (isOpen_basic a hf.toFinset)
      (mem_basic _ _)
    obtain ⟨ha,he⟩ := inl_mem_basic_iff.mp hm
    exact he (hf.mem_toFinset.mpr ⟨hn,ha⟩)
  · intro hi
    apply mem_closure_iff.mpr
    intro U ho hx
    obtain ⟨n,hn,he⟩ := hi.exists_notMem_finite (ho a hx)
    exact ⟨nat n,not_not.mp (fun h => he ⟨hn.2,h⟩),mem_image_of_mem _ hn.1⟩

theorem compact_trace {K : Set (PsiSpace A)} (h : IsCompact K) :
    InIdeal A (nat ⁻¹' K) := by
  classical
  let U : PsiSpace A → Set (PsiSpace A)
    | nat n => {nat n}
    | point a => basic a ∅
  have ho (x) : IsOpen (U x) := by
    cases x with
    | nat n => exact isOpen_singleton_nat _
    | point a => exact isOpen_basic _ _
  have hm (x) : x ∈ U x := by
    cases x with
    | nat n => exact rfl
    | point a => exact mem_basic _ _
  have small (x) : InIdeal A (nat ⁻¹' U x) := by
    cases x with
    | nat n => exact inIdeal_of_finite A ((finite_singleton n).subset fun _ h => nat.inj h)
    | point a => exact (inIdeal_of_mem a.property).mono fun _ h => (inl_mem_basic_iff.mp h).1
  obtain ⟨F,hF⟩ := h.elim_finite_subcover U ho (fun x _ => mem_iUnion.mpr ⟨x,hm x⟩)
  apply InIdeal.mono (x := nat ⁻¹' K) (y := nat ⁻¹' (⋃ x ∈ F, U x)) _ (preimage_mono hF)
  clear hF
  induction F using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty,iUnion_of_empty,iUnion_empty,preimage_empty]
             exact inIdeal_of_finite _ finite_empty
  | @insert x F _ ih =>
    rw [Finset.set_biUnion_insert,preimage_union]
    exact (small x).union ih

theorem compact_hull (h : InIdeal A s) :
    ∃ K : Set (PsiSpace A), IsCompact K ∧ nat '' s ⊆ K := by
  classical
  obtain ⟨F,hf,hF,hs⟩ := h
  let G : Set A := Subtype.val ⁻¹' F
  have hg : G.Finite := hf.preimage Subtype.val_injective.injOn
  let R := s \ ⋃ a ∈ F, a
  have hr : R.Finite := hs
  refine ⟨_,((hr.image (nat (A := A))).isCompact.union
    (hg.isCompact_biUnion (f := fun a => basic a ∅) (fun _ _ => isCompact_basic _ _))),?_⟩
  rintro _ ⟨n,hn,rfl⟩
  by_cases H : n ∈ ⋃ a ∈ F, a
  · obtain ⟨a,ha,hna⟩ := mem_iUnion₂.mp H
    exact Or.inr (mem_iUnion₂.mpr ⟨⟨a,hF ha⟩,ha,inl_mem_basic_iff.mpr ⟨hna,by simp⟩⟩)
  · exact Or.inl (mem_image_of_mem _ (show n ∈ R from ⟨hn,H⟩))

theorem compact_closure_iff (ha : ADFamily A) :
    IsCompact (closure (nat '' s : Set (PsiSpace A))) ↔ InIdeal A s := by
  letI := t2Space (𝒜 := A) (fun _ ha' _ hb h => ha.2 _ ha' _ hb h)
  constructor
  · exact fun h => (compact_trace h).mono fun _ hn => subset_closure (mem_image_of_mem _ hn)
  · intro h
    obtain ⟨K,hk,he⟩ := compact_hull h
    exact hk.of_isClosed_subset isClosed_closure (closure_minimal he hk.isClosed)

theorem not_compact (ha : R0.AlmostDisjoint A) : ¬ CompactSpace (PsiSpace A) := by
  intro h
  exact ideal_proper_of_infinite_ad ha (compact_trace (isCompact_univ (X := PsiSpace A)))

theorem tight_iff_compact (ha : R0.AlmostDisjoint A) : Tight A ↔
    ∀ u : ℕ → Set ℕ, (∀ n, ¬ IsCompact (closure (nat '' u n : Set (PsiSpace A)))) →
    ∃ K : Set (PsiSpace A), IsCompact K ∧ ∀ n, (u n ∩ nat ⁻¹' K).Infinite := by
  simp only [compact_closure_iff ha.2]
  constructor
  · intro ht u hu
    obtain ⟨b,hb,h⟩ := ht.2 u hu
    obtain ⟨K,hk,he⟩ := compact_hull hb
    refine ⟨K,hk,fun n => ?_⟩
    apply (h n).mono
    exact fun _ hx => ⟨hx.1,he (mem_image_of_mem _ hx.2)⟩
  · intro h
    refine ⟨ha,fun u hu => ?_⟩
    obtain ⟨K,hk,he⟩ := h u hu
    exact ⟨_,compact_trace hk,he⟩

end InfinitaryCombinatorics.TBE.PsiSpace
