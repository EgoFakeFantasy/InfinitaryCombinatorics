import InfinitaryCombinatorics.MAD.ShelahSteprans
import InfinitaryCombinatorics.MAD.Tight
import InfinitaryCombinatorics.Invariants.PseudoIntersection
import InfinitaryCombinatorics.MAD.Abundance

/-!
# Extending a prescribed family to a Shelah–Steprāns MAD

Brendle–Guzmán–Hrušák–Raghavan, *Combinatorial properties of MAD
families*, arXiv:2206.14936, Proposition 45. Use a pseudointersection
of sets of block indices directly; there is no need to pass through a
forcing-axiom equivalence. The chosen blocks must be distinct and their
whole union, not just a selector, must be orthogonal to the old family.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Cardinal Invariants
variable {A B F : Set (Set ℕ)}

theorem finPositive_infinite (h : FinPositive (generatedIdeal A) F) :
    F.Infinite := by
  intro hf
  obtain ⟨s,hs,hd⟩ := h.2 (⋃₀ F) (inIdeal_of_finite A (hf.sUnion fun _ hm => (h.1 _ hm).1))
  obtain ⟨x,hx⟩ := (h.1 s hs).2
  exact disjoint_left.mp hd hx (subset_sUnion_of_mem hs hx)

/-- Enumeration without repetitions: an infinite set of selected indices
must represent infinitely many different blocks. -/
theorem finPositive_enum (h : FinPositive (generatedIdeal A) F) :
    ∃ e : ℕ → Set ℕ, Function.Injective e ∧ range e = F := by
  classical
  have hc : F.Countable := by
    apply (countable_range (fun t : Finset ℕ => (t : Set ℕ))).mono
    intro s hs
    exact ⟨(h.1 _ hs).1.toFinset, (h.1 _ hs).1.coe_toFinset⟩
  letI : Encodable F := hc.toEncodable
  haveI : Infinite F := (finPositive_infinite h).to_subtype
  letI : Denumerable F := Denumerable.ofEncodableOfInfinite F
  let d := (Denumerable.eqv F).symm
  refine ⟨fun i => (d i).val, Subtype.val_injective.comp d.injective, ?_⟩
  refine Subset.antisymm (range_subset_iff.mpr (fun i => (d i).property)) ?_
  intro t ht
  exact ⟨d.symm ⟨t,ht⟩, congrArg Subtype.val (d.apply_symm_apply _)⟩

/-- Finite avoidance is centered on the indices of the blocks. -/
theorem ss_centered (e : ℕ → Set ℕ) (h : FinPositive (generatedIdeal A) (range e)) :
    R0.Centered ((fun a : Set ℕ => {i | Disjoint (e i) a}) '' A) := by
  intro U hU hu _
  obtain ⟨T,hT,ht,rfl⟩ := hu.exists_subset_finite_image_eq hU
  let b := ⋃ a ∈ T, a
  have hb : InIdeal A b := ⟨T,ht,hT,AlmostSubset.refl _⟩
  intro small
  apply finPositive_infinite (h.avoid (b := b) hb)
  apply (small.image e).subset
  rintro _ ⟨⟨n,rfl⟩,hd⟩
  refine ⟨n,mem_iInter₂.mpr ?_,rfl⟩
  rintro _ ⟨a,ha,rfl⟩
  exact hd.mono_right (subset_iUnion₂_of_subset a ha subset_rfl)

/-- Local form of Proposition 45, with no maximality or AD hypothesis.
The witness is the union of an infinite subfamily of the input. -/
theorem ss_escape (hc : #A < pseudoIntersectionNumber)
    (h : FinPositive (generatedIdeal A) F) :
    ∃ Y ⊆ F, Y.Infinite ∧ (⋃₀ Y).Infinite ∧ (⋃₀ Y) ∈ Orthogonal A := by
  obtain ⟨e,hi,rfl⟩ := finPositive_enum h
  let W (a : Set ℕ) := {i | Disjoint (e i) a}
  have hp : ∃ p, PseudoIntersection (W '' A) p := by
    by_contra bad
    have hw : PseudoWitness (W '' A) := ⟨ss_centered e h,bad⟩
    exact hc.not_ge ((minimumSize_le hw).trans mk_image_le)
  obtain ⟨p,inf,le⟩ := hp
  have hy := inf.image hi.injOn
  refine ⟨e '' p,image_subset_range _ _,hy,fun f => hy
    (f.finite_subsets.subset (fun _ hm => subset_sUnion_of_mem hm)),?_⟩
  intro a ha
  have fin : (p \ W a).Finite := le _ (mem_image_of_mem _ ha)
  apply (fin.biUnion (t := e) (fun i _ => (h.1 _ (mem_range_self i)).1)).subset
  rintro x ⟨⟨_,⟨i,hip,rfl⟩,hx⟩,hxa⟩
  exact mem_iUnion₂.mpr ⟨i,⟨hip,fun hd => disjoint_left.mp hd hx hxa⟩,hx⟩

/-- The witness can be an actual member inside the union of the input
blocks, rather than an arbitrary member of the generated ideal. -/
def SSMembers (A : Set (Set ℕ)) : Prop :=
  ∀ F, FinPositive (generatedIdeal A) F →
    ∃ b ∈ A, b ⊆ ⋃₀ F ∧ {s ∈ F | s ⊆ b}.Infinite

theorem SSMembers.ss (h : SSMembers A) : SS A := by
  intro F hf
  obtain ⟨b,hb,_,hit⟩ := h _ hf
  exact ⟨b,inIdeal_of_mem hb,hit⟩

theorem SSMembers.separable (h : SSMembers A) (ha : R0.AlmostDisjoint A) :
    CompletelySeparable A := by
  refine ⟨ha,fun s hs => ?_⟩
  let F := (fun x : ℕ => ({x} : Set ℕ)) '' s
  have hp : FinPositive (generatedIdeal A) F := by
    constructor
    · rintro _ ⟨x,_,rfl⟩
      exact ⟨finite_singleton _, singleton_nonempty _⟩
    intro b hb
    obtain ⟨x,hx,hm⟩ := not_subset.mp (show ¬ s ⊆ b from fun he =>
      hs ((generatedIdeal A).subset_small hb (fun _ hy => he hy)))
    exact ⟨{x},mem_image_of_mem _ hx,disjoint_singleton_left.mpr hm⟩
  obtain ⟨b,hb,sub,_⟩ := h F hp
  refine ⟨b,hb,sub.trans ?_⟩
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact hx

theorem ss_step (h : pseudoIntersectionNumber = 𝔠) (X : ℕ → Set ℕ)
    (B : Set (Set ℕ)) (hb : R0.AlmostDisjoint B) (hc : #B < 𝔠) :
    ∃ b, ADFamily (insert b B) ∧ ∀ D, insert b B ⊆ D →
      FinPositive (generatedIdeal D) (range X) →
      ∃ a ∈ D, a ⊆ ⋃₀ range X ∧ {s ∈ range X | s ⊆ a}.Infinite := by
  by_cases old : FinPositive (generatedIdeal B) (range X)
  · obtain ⟨Y,sub,inf,big,ho⟩ := ss_escape (hc.trans_eq h.symm) old
    exact ⟨_,ad_insert_orthogonal hb.2 big ho,
      fun _ ext _ => ⟨_,ext (mem_insert _ _),sUnion_mono sub,
        inf.mono fun _ hm => ⟨sub hm,subset_sUnion_of_mem hm⟩⟩⟩
  obtain ⟨b,mem⟩ := hb.1.nonempty
  refine ⟨b,by rw [insert_eq_of_mem mem];exact hb.2,fun _ ext test => ?_⟩
  exact (old ⟨test.1, fun b hs => test.2 b (ideal_grow ((subset_insert _ _).trans ext) hs)⟩).elim

/-- Proposition 45 for infinite AD families, with prescribed initial
family, size and complete separability of the same output. -/
theorem ss_extension (h : pseudoIntersectionNumber = 𝔠)
    (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠) :
    ∃ D, A ⊆ D ∧ MAD D ∧ #D = 𝔠 ∧ CompletelySeparable D ∧ SS D ∧ SSMembers D := by
  have ht : #(ℕ → Set ℕ) ≤ 𝔠 := by
    simp only [mk_arrow,lift_id,mk_set,mk_nat,two_power_aleph0,continuum_power_aleph0,le_refl]
  obtain ⟨D,sub,hd,hit⟩ := run_ad ht (fun X D => FinPositive (generatedIdeal D) (range X) →
    ∃ a ∈ D, a ⊆ ⋃₀ range X ∧ {s ∈ range X | s ⊆ a}.Infinite) ha hc (ss_step h)
  have ss : SSMembers D := by
    intro F hf
    obtain ⟨e,_,rfl⟩ := finPositive_enum hf
    exact hit e hf
  have sep := ss.separable hd
  exact ⟨D,sub,ss.ss.mad hd,sep.card,sep,ss.ss,ss⟩

end InfinitaryCombinatorics.MADTheory
