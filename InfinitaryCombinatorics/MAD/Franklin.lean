import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Sequences
import InfinitaryCombinatorics.MAD.Psi
import InfinitaryCombinatorics.MAD.Ideal

/-!
# The Franklin compactum and its a.d.-subspace

We use the actual one-point compactification of the Isbell–Mrówka
space. The full compactum and its subspace of natural points with
infinity have the same Fréchet–Urysohn criterion but *not* the same
sequentiality criterion. See Corral and Hrušák, *Fréchet-like
properties and almost disjoint families*, §2, immediately before
Theorem 2.1, and Hrušák, *Almost disjoint families and topology*,
Proposition 14 and §10.1. Order two means closure after two sequential closures for all
subsets, with an explicit failure of one step.
-/
namespace InfinitaryCombinatorics.TBE.PsiSpace
open Set MADTheory Filter Topology
open scoped OnePoint
variable {A : Set (Set ℕ)}

namespace Franklin

/-- The image of a natural number in the one-point compactification. -/
def N (n : ℕ) : OnePoint (PsiSpace A) := ↑(nat n : PsiSpace A)

/-- The image of an AD member in the one-point compactification. -/
def P (a : A) : OnePoint (PsiSpace A) := ↑(point a : PsiSpace A)

/-- The a.d.-space in the sense of Corral and Hrušák: not the whole compactum. -/
def adSpace (A : Set (Set ℕ)) : Set (OnePoint (PsiSpace A)) :=
  insert ∞ (range N)

private theorem seq_mono {X : Type*} [TopologicalSpace X] {u v : Set X} (h : u ⊆ v) :
    seqClosure u ⊆ seqClosure v := by
  rintro x ⟨f,hf,ht⟩
  exact ⟨f,fun i => h (hf i),ht⟩

/-- Test sequential closure by finite traces on compact subsets. -/
private theorem escape [T2Space (PsiSpace A)] {Y : Type*}
    (g : Y → PsiSpace A) {s : Set Y} :
    ∞ ∈ seqClosure ((fun y => (g y : OnePoint (PsiSpace A))) '' s) ↔
    ∃ t ⊆ s, t.Infinite ∧ ∀ K : Set (PsiSpace A), IsCompact K → (t ∩ g ⁻¹' K).Finite := by
  classical
  constructor
  · rintro ⟨f,hf,h⟩
    choose u hu he using hf
    have avoids (K : Set (PsiSpace A)) (hk : IsCompact K) :
        ∃ i : ℕ, ∀ j ≥ i, g (u j) ∉ K := by
      apply eventually_atTop.mp
      filter_upwards [OnePoint.hasBasis_nhds_infty.tendsto_right_iff.mp h K
        ⟨hk.isClosed,hk⟩] with j hj
      rw [← he j] at hj
      rcases hj with ⟨x,hx,hx'⟩ | h'
      · exact OnePoint.coe_injective hx' ▸ hx
      · exact False.elim (OnePoint.coe_ne_infty _ h')
    refine ⟨range u,range_subset_iff.mpr hu,?_,?_⟩
    · intro ht
      obtain ⟨i,hi⟩ := avoids _ (ht.image g).isCompact
      exact hi i le_rfl (mem_image_of_mem _ (mem_range_self i))
    · intro K hk
      obtain ⟨i,hi⟩ := avoids K hk
      apply ((finite_Iio i).image u).subset
      rintro _ ⟨⟨j,rfl⟩,hj⟩
      exact ⟨j,lt_of_not_ge (fun hij => hi _ hij hj),rfl⟩
  · rintro ⟨t,ht,hi,h⟩
    let f : ℕ → Y := fun n => hi.natEmbedding t n
    have hf (n) : f n ∈ t := (hi.natEmbedding t n).property
    have hinj : Function.Injective f :=
      Subtype.val_injective.comp (hi.natEmbedding t).injective
    refine ⟨fun n => ↑(g (f n)),fun n => mem_image_of_mem _ (ht (hf n)),?_⟩
    apply OnePoint.hasBasis_nhds_infty.tendsto_right_iff.mpr
    rintro K ⟨_,hk⟩
    obtain ⟨m,hm⟩ := ((h K hk).preimage hinj.injOn).bddAbove
    filter_upwards [eventually_gt_atTop m] with n hn
    exact Or.inl ⟨_,fun hx => hn.not_ge (hm (show n ∈ f ⁻¹' (t ∩ g ⁻¹' K)
      from ⟨hf n,hx⟩)),rfl⟩

variable {s : Set ℕ}

theorem infty_mem_closure_nat_iff (ha : ADFamily A) :
    (∞ : OnePoint (PsiSpace A)) ∈ closure (N '' s) ↔ ¬ InIdeal A s := by
  letI := t2Space (𝒜 := A) (fun _ ha' _ hb h => ha.2 _ ha' _ hb h)
  constructor
  · intro h hi
    obtain ⟨K,hk,he⟩ := compact_hull hi
    apply OnePoint.infty_notMem_image_coe (s := K)
    refine closure_minimal (s := N '' s) ?_
      (OnePoint.isClosed_image_coe.mpr ⟨hk.isClosed,hk⟩) h
    rintro _ ⟨n,hn,rfl⟩
    exact ⟨_,he (mem_image_of_mem nat hn),rfl⟩
  · intro h
    apply mem_closure_iff.mpr
    intro U ho hx
    by_contra hn
    apply h
    refine (compact_trace ((OnePoint.isOpen_iff_of_mem hx).mp ho).2).mono ?_
    exact fun n hns hnu => hn ⟨N n,hnu,mem_image_of_mem _ hns⟩

theorem infty_mem_seqClosure_nat_iff (ha : ADFamily A) :
    (∞ : OnePoint (PsiSpace A)) ∈ seqClosure (N '' s) ↔
    ∃ t ⊆ s, t.Infinite ∧ t ∈ Orthogonal A := by
  letI := t2Space (𝒜 := A) (fun _ ha' _ hb h => ha.2 _ ha' _ hb h)
  refine (escape nat).trans ⟨?_,?_⟩
  · rintro ⟨t,ht,hi,h⟩
    refine ⟨t,ht,hi,fun a ha' => (h _ (isCompact_basic ⟨a,ha'⟩ ∅)).subset ?_⟩
    exact fun _ hx => ⟨hx.1,inl_mem_basic_iff.mpr ⟨hx.2,by simp⟩⟩
  · rintro ⟨t,ht,hi,h⟩
    exact ⟨t,ht,hi,fun _ hk => orthogonal_generated_iff.mpr h _ (compact_trace hk)⟩

theorem finite_point_trace {K : Set (PsiSpace A)} (hk : IsCompact K) :
    (point ⁻¹' K).Finite := by
  classical
  have hi := hk.inter_right (isClosed_image_point univ)
  obtain ⟨F,hF⟩ := hi.elim_finite_subcover (fun a : A => basic a ∅)
    (fun _ => isOpen_basic _ _) (by
      rintro _ ⟨_,a,_,rfl⟩
      exact mem_iUnion.mpr ⟨a,mem_basic _ _⟩)
  apply F.finite_toSet.subset
  intro a ha
  obtain ⟨b,hb,he⟩ := mem_iUnion₂.mp (hF ⟨ha,mem_image_of_mem point (mem_univ a)⟩)
  exact (inr_mem_basic_iff.mp he).symm ▸ hb

theorem infty_mem_seqClosure_points (ha : ADFamily A) {Y : Set A} (hy : Y.Infinite) :
    (∞ : OnePoint (PsiSpace A)) ∈ seqClosure (P '' Y) := by
  letI := t2Space (𝒜 := A) (fun _ ha' _ hb h => ha.2 _ ha' _ hb h)
  exact (escape point).mpr ⟨Y,Subset.rfl,hy,fun _ hk =>
    (finite_point_trace hk).subset inter_subset_right⟩

/-- For points away from infinity the original first-countable topology suffices. -/
private theorem local_seq {U : Set (OnePoint (PsiSpace A))} {x : PsiSpace A}
    (h : (x : OnePoint (PsiSpace A)) ∈ closure U) :
    (x : OnePoint (PsiSpace A)) ∈ seqClosure U := by
  have hx : x ∈ closure (OnePoint.some ⁻¹' U) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_subset_closure_preimage h
  obtain ⟨f,hf,h⟩ := mem_closure_iff_seq_limit.mp hx
  exact ⟨fun n => ↑(f n),hf,OnePoint.continuous_coe.continuousAt.tendsto.comp h⟩

/-- All new work happens at infinity, and only for sets of natural points. -/
private theorem transfer (ha : ADFamily A)
    {U : Set (OnePoint (PsiSpace A))} {x : OnePoint (PsiSpace A)} (h : x ∈ closure U) :
    x ∈ seqClosure U ∨
    x = ∞ ∧ ∃ s : Set ℕ, N '' s ⊆ U ∧ ¬ InIdeal A s := by
  classical
  by_cases he : x = ∞
  · subst x
    by_cases hu : ∞ ∈ U
    · exact Or.inl (subset_seqClosure hu)
    have hd : U ⊆ N '' (N ⁻¹' U) ∪ P '' (P ⁻¹' U) := by
      intro y hy
      obtain ⟨y,rfl⟩ := OnePoint.ne_infty_iff_exists.mp (show y ≠ ∞ by
        rintro rfl
        exact hu hy)
      cases y with
      | nat n => exact Or.inl ⟨n,hy,rfl⟩
      | point a => exact Or.inr ⟨a,hy,rfl⟩
    have hm := closure_mono hd h
    rw [closure_union] at hm
    rcases hm with hn | hp
    · exact Or.inr ⟨rfl,_,image_preimage_subset _ _,(infty_mem_closure_nat_iff ha).mp hn⟩
    · have hi : (P ⁻¹' U).Infinite := by
        intro hf
        have hc : IsClosed (P '' (P ⁻¹' U)) := by
          change IsClosed ((OnePoint.some ∘ point) '' (P ⁻¹' U))
          rw [image_comp]
          exact OnePoint.isClosed_image_coe.mpr
            ⟨isClosed_image_point _,(hf.image point).isCompact⟩
        rw [hc.closure_eq] at hp
        obtain ⟨a,_,he⟩ := hp
        exact OnePoint.coe_ne_infty (point a) he
      exact Or.inl (seq_mono (image_preimage_subset _ _) (infty_mem_seqClosure_points ha hi))
  · obtain ⟨y,rfl⟩ := OnePoint.ne_infty_iff_exists.mp he
    exact Or.inl (local_seq h)

/-- Fréchet–Urysohn at the a.d.-space alone already entails all the local witnesses. -/
theorem nowhereMAD_of_adSpace_frechet (ha : ADFamily A)
    (hf : FrechetUrysohnSpace (adSpace A)) : NowhereMAD A := by
  refine ⟨ha,fun s hs => (infty_mem_seqClosure_nat_iff ha).mp ?_⟩
  let z : adSpace A := ⟨∞,Or.inl rfl⟩
  let U := (Subtype.val : adSpace A → OnePoint (PsiSpace A)) ⁻¹' (N '' s)
  have hx : z ∈ closure U := by
    rw [closure_subtype]
    apply closure_mono _ ((infty_mem_closure_nat_iff ha).mpr hs)
    rintro _ ⟨n,hn,rfl⟩
    exact ⟨⟨N n,Or.inr ⟨n,rfl⟩⟩,⟨n,hn,rfl⟩,rfl⟩
  obtain ⟨f,hf,h⟩ := mem_closure_iff_seq_limit.mp hx
  exact ⟨fun n => (f n).val,hf,continuous_subtype_val.continuousAt.tendsto.comp h⟩

theorem frechet_iff_nowhereMAD (ha : ADFamily A) :
    FrechetUrysohnSpace (OnePoint (PsiSpace A)) ↔ NowhereMAD A := by
  constructor
  · intro hf
    exact nowhereMAD_of_adSpace_frechet ha inferInstance
  · intro h
    constructor
    intro U x hx
    rcases transfer ha hx with hh | ⟨rfl,s,hs,hp⟩
    · exact hh
    · exact seq_mono hs ((infty_mem_seqClosure_nat_iff ha).mpr (h.2 s hp))

theorem adSpace_frechet_iff_nowhereMAD (ha : ADFamily A) :
    FrechetUrysohnSpace (adSpace A) ↔ NowhereMAD A := by
  refine ⟨nowhereMAD_of_adSpace_frechet ha,fun h => ?_⟩
  letI := (frechet_iff_nowhereMAD ha).mpr h
  infer_instance

theorem frechet_iff_ideal_frechet (ha : ADFamily A) :
    FrechetUrysohnSpace (OnePoint (PsiSpace A)) ↔ (generatedIdeal A).Frechet :=
  (frechet_iff_nowhereMAD ha).trans (nowhereMAD_iff_frechet ha)

private theorem second_nat (ha : ADFamily A) (h : ¬ InIdeal A s) :
    (∞ : OnePoint (PsiSpace A)) ∈ seqClosure (seqClosure (N '' s)) := by
  classical
  let Y : Set A := {a | (s ∩ a.val).Infinite}
  by_cases hy : Y.Infinite
  · refine seq_mono ?_ (infty_mem_seqClosure_points ha hy)
    rintro _ ⟨a,hay,rfl⟩
    obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp
      ((point_mem_closure_iff (s := s) a).mpr hay)
    refine ⟨fun n => ↑(f n),?_,OnePoint.continuous_coe.continuousAt.tendsto.comp ht⟩
    intro n
    obtain ⟨m,hm,he⟩ := hf n
    exact ⟨m,hm,congrArg OnePoint.some he⟩
  · let F := Subtype.val '' Y
    have hf : F.Finite := (not_not.mp hy : Y.Finite).image _
    have hfa : F ⊆ A := by rintro _ ⟨a,_,rfl⟩; exact a.property
    let t := s \ ⋃ a ∈ F, a
    have ht : t.Infinite := fun ht => h ⟨F,hf,hfa,ht⟩
    refine subset_seqClosure ((infty_mem_seqClosure_nat_iff ha).mpr
      ⟨t,diff_subset,ht,fun a ha' => ?_⟩)
    by_cases hi : (s ∩ a).Infinite
    · apply finite_empty.subset
      intro n hn
      exact False.elim (hn.1.2 (mem_iUnion₂.mpr ⟨a,⟨⟨a,ha'⟩,hi,rfl⟩,hn.2⟩))
    · exact (not_not.mp hi : (s ∩ a).Finite).subset (fun _ hn => ⟨hn.1.1,hn.2⟩)

/-- The order bound applies to arbitrary subsets of the whole compactification. -/
theorem seqClosure_twice_eq (ha : ADFamily A) (U : Set (OnePoint (PsiSpace A))) :
    seqClosure (seqClosure U) = closure U := by
  apply Subset.antisymm
  · exact seqClosure_subset_closure.trans (closure_minimal seqClosure_subset_closure
      isClosed_closure)
  · intro x hx
    rcases transfer ha hx with h | ⟨rfl,s,hs,hp⟩
    · exact subset_seqClosure h
    · exact seq_mono (seq_mono hs) (second_nat ha hp)

theorem sequential (ha : ADFamily A) : SequentialSpace (OnePoint (PsiSpace A)) := by
  constructor
  intro U hu
  apply closure_subset_iff_isClosed.mp
  rw [← seqClosure_twice_eq ha,hu.seqClosure_eq,hu.seqClosure_eq]

/-- A MAD compactum has sequential order exactly two. In fact the first step
fails for **each** ideal-positive natural trace. -/
theorem mad_order_two_on (hm : MAD A) (h : ¬ InIdeal A s) :
    (∞ : OnePoint (PsiSpace A)) ∈ seqClosure (seqClosure (N '' s)) ∧
    (∞ : OnePoint (PsiSpace A)) ∉ seqClosure (N '' s) := by
  refine ⟨second_nat hm.1.2 h,fun he => ?_⟩
  obtain ⟨t,_,hi,ho⟩ := (infty_mem_seqClosure_nat_iff hm.1.2).mp he
  obtain ⟨a,ha,hia⟩ := hm.2 t hi
  exact hia (ho a ha)

/-- Thus order two is witnessed by the single dense natural copy. -/
theorem mad_order_two (hm : MAD A) :
    (∀ U : Set (OnePoint (PsiSpace A)), seqClosure (seqClosure U) = closure U) ∧
    (∞ : OnePoint (PsiSpace A)) ∈ closure (range N) ∧
    (∞ : OnePoint (PsiSpace A)) ∉ seqClosure (range N) := by
  have h := mad_order_two_on hm (ideal_proper_of_infinite_ad hm.1)
  rw [seqClosure_twice_eq hm.1.2,image_univ] at h
  exact ⟨seqClosure_twice_eq hm.1.2,h⟩

/-- A point of the a.d.-subspace other than infinity remains isolated. -/
private theorem ad_isolated (n : ℕ) :
    IsOpen ({N n} : Set (OnePoint (PsiSpace A))) := by
  simpa only [image_singleton] using!
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_singleton_nat (𝒜 := A) n)

/-- In contrast to the whole compactum, sequentiality of the one-point
extension of the *naturals* already implies the Fréchet property. -/
theorem adSpace_sequential_iff_nowhereMAD (ha : ADFamily A) :
    SequentialSpace (adSpace A) ↔ NowhereMAD A := by
  constructor
  · intro h
    refine ⟨ha,fun s hs => (infty_mem_seqClosure_nat_iff ha).mp ?_⟩
    let z : adSpace A := ⟨∞,Or.inl rfl⟩
    let U := (Subtype.val : adSpace A → OnePoint (PsiSpace A)) ⁻¹' (N '' s)
    have hx : z ∈ closure U := by
      rw [closure_subtype]
      apply closure_mono _ ((infty_mem_closure_nat_iff ha).mpr hs)
      rintro _ ⟨n,hn,rfl⟩
      exact ⟨⟨N n,Or.inr ⟨n,rfl⟩⟩,⟨n,hn,rfl⟩,rfl⟩
    by_contra bad
    have hU : IsSeqClosed U := by
      intro f x hf ht
      have hl : Tendsto (fun n => (f n).val) atTop (𝓝 x.val) :=
        continuous_subtype_val.continuousAt.tendsto.comp ht
      rcases x.property with he | ⟨n,hn⟩
      · have e : x.val = ∞ := he
        rw [e] at hl
        exact False.elim (bad ⟨_,hf,hl⟩)
      · obtain ⟨j,hj⟩ := (hl.eventually
          ((ad_isolated (A := A) n).eventually_mem (mem_singleton_iff.mpr hn.symm))).exists
        have e : (f j).val = x.val := (mem_singleton_iff.mp hj).trans hn
        exact (Subtype.ext e : f j = x) ▸ hf j
    rw [hU.isClosed.closure_eq] at hx
    obtain ⟨n,_,he⟩ := hx
    exact OnePoint.coe_ne_infty (nat n : PsiSpace A) he
  · intro h
    letI := (adSpace_frechet_iff_nowhereMAD ha).mpr h
    infer_instance

/-- Failure of the first step is detected already on a natural trace. -/
theorem not_nowhereMAD_iff_second_step (ha : ADFamily A) :
    ¬ NowhereMAD A ↔ ∃ s : Set ℕ,
      (∞ : OnePoint (PsiSpace A)) ∈ seqClosure (seqClosure (N '' s)) ∧
      (∞ : OnePoint (PsiSpace A)) ∉ seqClosure (N '' s) := by
  constructor
  · intro h
    by_contra bad
    apply h
    refine ⟨ha,fun s hs => (infty_mem_seqClosure_nat_iff ha).mp ?_⟩
    exact Classical.byContradiction fun hns => bad ⟨s,second_nat ha hs,hns⟩
  · rintro ⟨s,hc,hn⟩ h
    rw [seqClosure_twice_eq ha] at hc
    exact hn ((infty_mem_seqClosure_nat_iff ha).mpr
      (h.2 s ((infty_mem_closure_nat_iff ha).mp hc)))

end Franklin
end InfinitaryCombinatorics.TBE.PsiSpace
