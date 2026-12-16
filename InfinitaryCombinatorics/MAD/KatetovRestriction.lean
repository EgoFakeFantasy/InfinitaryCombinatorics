import InfinitaryCombinatorics.MAD.StrongKatetov
import InfinitaryCombinatorics.MAD.Modulo

/-!
# Restriction of MAD ideals on their actual carriers

Guzmán, *Katětov order on MAD families*, Lemmas 10(6), 21(1,3), 26
and Mathias's Theorem 25.
The domain is the subtype itself, not a family on ω with all points
outside the restriction silently discarded.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal
variable {A B : Set (Set ℕ)} {s : Set ℕ} {f : ℕ → ℕ}

/-- The infinite traces on s as a family on the subtype s. -/
def traceFamily (A : Set (Set ℕ)) (s : Set ℕ) : Set (Set s) :=
  {b | b.Infinite ∧ ∃ a ∈ A, b = Subtype.val ⁻¹' a}

theorem traceFamily_iff {b : Set s} :
    b ∈ traceFamily A s ↔ Subtype.val '' b ∈ restrictFamily A s := by
  have he (a : Set ℕ) : Subtype.val '' ((Subtype.val : s → ℕ) ⁻¹' a) = s ∩ a := by
    rw [image_preimage_eq_inter_range,Subtype.range_val,inter_comm]
  constructor
  · rintro ⟨hi,a,ha,rfl⟩
    exact ⟨hi.image Subtype.val_injective.injOn,a,ha,he a⟩
  rintro ⟨hi,a,ha,h⟩
  exact ⟨hi.of_image _,a,ha,Subtype.val_injective.image_injective (h.trans (he a).symm)⟩

theorem traceFamily_map (A : Set (Set ℕ)) (s : Set ℕ) :
    StrongKatetovMap (generatedIdeal A) (generatedIdeal (traceFamily A s)) Subtype.val := by
  refine ⟨katetovMap_generated_iff.mpr ⟨fun n => inIdeal_of_finite _
    (show ((Subtype.val : s → ℕ) ⁻¹' {n}).Finite from
      (finite_singleton n).preimage Subtype.val_injective.injOn),?_⟩,?_⟩
  · intro a ha
    by_cases hf : ((Subtype.val : s → ℕ) ⁻¹' a).Finite
    · exact inIdeal_of_finite _ hf
    exact inIdeal_of_mem (show _ ∈ traceFamily A s from ⟨hf,a,ha,rfl⟩)
  intro t ht
  refine InIdeal.image ht ?_
  rintro b ⟨_,a,ha,rfl⟩
  exact (inIdeal_of_mem ha).mono (image_preimage_subset _ _)

theorem traceFamily_ideal {t : Set s} :
    InIdeal (traceFamily A s) t ↔ InIdeal A (Subtype.val '' t) :=
  ⟨fun h => (traceFamily_map A s).2 t h,fun h =>
    InIdeal.mono ((traceFamily_map A s).1 (Subtype.val '' t) h) (fun _ hx => mem_image_of_mem _ hx)⟩

theorem traceFamily_ad (ha : ADFamily A) (s : Set ℕ) : ADFamily (traceFamily A s) := by
  refine ⟨fun _ h => h.1,?_⟩
  rintro _ ⟨_,a,hm,rfl⟩ _ ⟨_,b,hn,rfl⟩ h
  exact (ha.2 _ hm _ hn (fun he => h (he ▸ rfl))).preimage
    (f := (Subtype.val : s → ℕ)) Subtype.val_injective.injOn

theorem traceFamily_mad (ha : MAD A) (hs : ¬ InIdeal A s) : MAD (traceFamily A s) := by
  have hh : ∀ t : Set s, t.Infinite →
      ∃ b ∈ traceFamily A s, (t ∩ b).Infinite := by
    intro t ht
    obtain ⟨a,hm,hi⟩ := ha.2 _ (ht.image Subtype.val_injective.injOn)
    have he : (t ∩ Subtype.val ⁻¹' a).Infinite :=
      Infinite.of_image Subtype.val (by rwa [image_inter_preimage])
    exact ⟨_,⟨he.mono inter_subset_right,a,hm,rfl⟩,he⟩
  refine ⟨⟨?_,traceFamily_ad ha.1.2 s⟩,hh⟩
  intro hf
  have hu : InIdeal (traceFamily A s) univ := by
    refine ⟨_,hf,Subset.rfl,not_infinite.mp ?_⟩
    intro hi
    obtain ⟨b,hb,he⟩ := hh _ hi
    exact he (finite_empty.subset fun x hx =>
      (hx.1.2 (mem_iUnion₂.mpr ⟨b,hb,hx.2⟩)).elim)
  apply hs
  simpa only [image_univ,Subtype.range_val] using traceFamily_ideal.mp hu

theorem dual_positive (ha : R0.AlmostDisjoint A) (hs : s ∈ dual (generatedIdeal A)) :
    ¬ InIdeal A s := by
  have hc : InIdeal A sᶜ := hs
  intro h
  exact ideal_proper_of_infinite_ad ha (by simpa using h.union hc)

/-- On a dual-large set the inclusion and a retraction are both strong
maps, in the two opposite directions. -/
theorem traceFamily_dual (ha : R0.AlmostDisjoint A) (hs : s ∈ dual (generatedIdeal A)) :
    StrongKatetov (generatedIdeal A) (generatedIdeal (traceFamily A s)) ∧
      StrongKatetov (generatedIdeal (traceFamily A s)) (generatedIdeal A) := by
  classical
  obtain ⟨z,hz⟩ := (show s.Infinite from fun h =>
    dual_positive ha hs (inIdeal_of_finite _ h)).nonempty
  let g (x : ℕ) : s := if h : x ∈ s then ⟨x,h⟩ else ⟨z,hz⟩
  have hc : InIdeal A sᶜ := hs
  refine ⟨⟨_,traceFamily_map A s⟩,g,?_,?_⟩
  · intro u hu
    apply (hc.union (traceFamily_ideal.mp hu)).mono
    intro x hx
    by_cases he : x ∈ s
    · exact Or.inr ⟨g x,hx,by simp [g,he]⟩
    exact Or.inl he
  intro t ht
  apply traceFamily_ideal.mpr
  apply ((show InIdeal A t from ht).union (inIdeal_of_finite _ (finite_singleton z))).mono
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  by_cases he : x ∈ s
  · left; simpa only [g,dif_pos he] using hx
  right; simp [g,he]

/-- Remove only a finite union of generators. The *given* map becomes
finite-to-one on every surviving generator, a fortiori it has infinite
image there. This need not make it globally finite-to-one. -/
theorem finite_fibers_on_traces (ha : MAD A) (hb : ADFamily B)
    (hf : KatetovMap (generatedIdeal A) (generatedIdeal B) f) :
    ∃ s ∈ dual (generatedIdeal B),
      KatetovMap (generatedIdeal A) (generatedIdeal (traceFamily B s)) (f ∘ Subtype.val) ∧
      ∀ b ∈ traceFamily B s, ((f ∘ Subtype.val) '' b).Infinite ∧
        ∀ n, (b ∩ (f ∘ Subtype.val) ⁻¹' {n}).Finite := by
  let D := {b ∈ B | ∃ n, (b ∩ f ⁻¹' {n}).Infinite}
  let s := (⋃₀ D)ᶜ
  have hd : InIdeal B (⋃₀ D) := ⟨D,finite_bad_fibers ha hb hf,fun _ h => h.1,
    by rw [← sUnion_eq_biUnion]; exact .refl _⟩
  have hs : s ∈ dual (generatedIdeal B) := by
    rw [mem_dual,show sᶜ = ⋃₀ D from compl_compl _]
    exact hd
  refine ⟨s,hs,fun t h => (traceFamily_map B s).1 _ (hf _ h),?_⟩
  rintro _ ⟨hi,b,hm,rfl⟩
  let T := (Subtype.val : s → ℕ) ⁻¹' b
  obtain ⟨y,hy⟩ := hi.nonempty
  have hj (n) : (T ∩ (f ∘ Subtype.val) ⁻¹' {n}).Finite := by
    have h : (b ∩ f ⁻¹' {n}).Finite :=
      not_infinite.mp fun ht => y.property ⟨b,⟨hm,n,ht⟩,hy⟩
    exact h.preimage (f := (Subtype.val : s → ℕ)) Subtype.val_injective.injOn
  refine ⟨fun he => hi ((he.biUnion (fun n _ => hj n)).subset ?_),hj⟩
  intro x hx
  exact mem_iUnion₂.mpr ⟨_,mem_image_of_mem _ hx,hx,rfl⟩

theorem WeaklyTight.strong_on_dual (ha : WeaklyTight A) (hb : ADFamily B)
    (hf : KatetovMap (generatedIdeal A) (generatedIdeal B) f) :
    ∃ u ∈ dual (generatedIdeal B), ∀ s ⊆ u,
      StrongKatetovMap (generatedIdeal A) (generatedIdeal (traceFamily B s))
        (f ∘ Subtype.val) := by
  obtain ⟨S,hs,g,he,hg⟩ := ha.strong_repair hb hf
  refine ⟨Sᶜ,by rw [mem_dual,compl_compl]; exact hs,fun s h => ?_⟩
  have eq : f ∘ (Subtype.val : s → ℕ) = g ∘ Subtype.val :=
    funext fun x => (he (h x.property)).symm
  rw [eq]
  exact hg.comp (traceFamily_map B s)

open Cardinal Invariants

/-- Every positive set has at least 𝔞 many infinite traces. -/
theorem positive_trace_bound (hb : MAD B) (hs : ¬ InIdeal B s) :
    almostDisjointnessNumber ≤ #(traces B s) := by
  by_contra! hc
  obtain ⟨x,_,hi,ho⟩ := escape_of_small_traces hb.1.2 hs hc
  obtain ⟨b,hm,hy⟩ := hb.2 _ hi
  exact hy (ho b hm)

/-- The injective alternative in Mathias's theorem, locally. Discard the
countably many traces on the individual fibers, then choose points in
countably many remaining traces with strictly increasing images. -/
theorem injective_positive_subset (hb : MAD B) (hs : ¬ InIdeal B s)
    (hf : ∀ i, InIdeal B (s ∩ f ⁻¹' {i})) :
    ∃ u ⊆ s, ¬ InIdeal B u ∧ InjOn f u := by
  let D := ⋃ i, traces B (s ∩ f ⁻¹' {i})
  have hd : D.Countable :=
    countable_iUnion fun i => (ideal_traces_finite hb.1.2 (hf i)).countable
  have hi : (traces B s \ D).Infinite := by
    intro he
    have hc : (traces B s).Countable :=
      (he.countable.union hd).mono fun _ h => or_iff_not_imp_right.mpr fun hn => ⟨h,hn⟩
    exact (aleph0_lt_boundingNumber.trans_le boundingNumber_le_almostDisjointnessNumber).not_ge
      ((positive_trace_bound hb hs).trans (le_aleph0_iff_set_countable.mpr hc))
  let e := hi.natEmbedding _
  let b (i : ℕ) := (e i).val
  have inj : Function.Injective b := Subtype.val_injective.comp e.injective
  have choose_pt (i k : ℕ) : ∃ x ∈ s ∩ b i, k < f x := by
    have he (j : ℕ) : ((s ∩ f ⁻¹' {j}) ∩ b i).Finite :=
      not_infinite.mp fun h => (e i).property.2 (mem_iUnion.mpr
        ⟨j,(e i).property.1.1,h⟩)
    by_contra! hn
    exact (e i).property.1.2 (((finite_Iic k).biUnion fun j _ => he j).subset
      fun x hx => mem_iUnion₂.mpr ⟨f x,hn _ hx,⟨hx.1,rfl⟩,hx.2⟩)
  choose next hm hlt using choose_pt
  let r (n : ℕ) := (Nat.unpair n).1
  let x : ℕ → ℕ := Nat.rec (next (r 0) 0) fun n y => next (r (n+1)) (f y)
  have hmono : StrictMono (f ∘ x) :=
    strictMono_nat_of_lt_succ fun n => hlt (r (n+1)) (f (x n))
  have mx (n) : x n ∈ s ∩ b (r n) := by
    cases n with
    | zero => exact hm _ _
    | succ n => exact hm _ _
  refine ⟨range x,range_subset_iff.mpr fun n => (mx n).1,?_,?_⟩
  · intro h
    apply infinite_range_of_injective inj
    apply (ideal_traces_finite hb.1.2 h).subset
    rintro _ ⟨i,rfl⟩
    refine ⟨(e i).property.1.1,?_⟩
    have hx : Function.Injective (fun j => x (Nat.pair i j)) := fun _ _ he =>
      (Nat.pair_eq_pair.mp (hmono.injective (congrArg f he))).2
    apply (infinite_range_of_injective hx).mono
    rintro _ ⟨j,rfl⟩
    exact ⟨mem_range_self _,by simpa only [r,Nat.unpair_pair] using (mx (Nat.pair i j)).2⟩
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ he
  exact congrArg x (hmono.injective he)

theorem mathias_constant_or_injective (hb : MAD B) (hs : ¬ InIdeal B s) (f : ℕ → ℕ) :
    ∃ u ⊆ s, ¬ InIdeal B u ∧ ((∃ i, ∀ x ∈ u, f x = i) ∨ InjOn f u) := by
  by_cases h : ∀ i, InIdeal B (s ∩ f ⁻¹' {i})
  · obtain ⟨u,hu,hp,hi⟩ := injective_positive_subset hb hs h
    exact ⟨u,hu,hp,Or.inr hi⟩
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact ⟨_,inter_subset_left,hi,Or.inl ⟨i,fun _ h => h.2⟩⟩

/-- No tightness is needed for the ordinary reduction. Here it suffices
that the ideal on the left contains singletons. -/
theorem injective_katetov_trace {I : SetIdeal ℕ} (hi : ∀ i, I.Small (· ∈ ({i} : Set ℕ)))
    (hb : MAD B) (hf : KatetovMap I (generatedIdeal B) f) (hs : ¬ InIdeal B s) :
    ∃ t ⊆ s, ¬ InIdeal B t ∧ Function.Injective (f ∘ (Subtype.val : t → ℕ)) ∧
      KatetovMap I (generatedIdeal (traceFamily B t)) (f ∘ Subtype.val) := by
  obtain ⟨t,ht,hp,hinj⟩ := injective_positive_subset hb hs (f := f) fun i =>
    InIdeal.mono (hf _ (hi i)) inter_subset_right
  exact ⟨t,ht,hp,fun x y h => Subtype.ext (hinj x.property y.property h),
    fun _ h => (traceFamily_map B t).1 _ (hf _ h)⟩

theorem kb_trace {I : SetIdeal ℕ} (hi : ∀ i, I.Small (· ∈ ({i} : Set ℕ))) (hb : MAD B)
    (hk : Katetov I (generatedIdeal B)) (hs : ¬ InIdeal B s) :
    ∃ t ⊆ s, ¬ InIdeal B t ∧ KatetovBlass I (generatedIdeal (traceFamily B t)) := by
  obtain ⟨f,hf⟩ := hk
  obtain ⟨t,ht,hp,hinj,hg⟩ := injective_katetov_trace hi hb hf hs
  exact ⟨t,ht,hp,_,fun _ h => h.preimage hinj.injOn,hg⟩

/-- Lemma 26 with the given witness, inside any prescribed positive set. -/
theorem WeaklyTight.injective_strong_trace (ha : WeaklyTight A) (hb : MAD B)
    (hf : KatetovMap (generatedIdeal A) (generatedIdeal B) f) (hs : ¬ InIdeal B s) :
    ∃ t ⊆ s, ¬ InIdeal B t ∧ MAD (traceFamily B t) ∧
      Function.Injective (f ∘ (Subtype.val : t → ℕ)) ∧
      StrongKatetovMap (generatedIdeal A) (generatedIdeal (traceFamily B t))
        (f ∘ Subtype.val) := by
  obtain ⟨u,hu,hg⟩ := ha.strong_on_dual hb.1.2 hf
  have hp : ¬ InIdeal B (s ∩ u) := by
    simpa only [sdiff_eq,compl_compl] using positive_diff hs (show InIdeal B uᶜ from hu)
  obtain ⟨t,ht,hp',hi,_⟩ :=
    injective_katetov_trace (generated_admissible ha.1).2 hb hf hp
  exact ⟨t,ht.trans inter_subset_left,hp',traceFamily_mad hb hp',hi,
    hg t (ht.trans inter_subset_right)⟩

/-- A local obstruction to a Katětov reduction: inside every positive
set the given witness must identify two positive restricted ideals. This
is an isomorphism of ideals, not a bijection between the two families. -/
theorem WeaklyTight.equiv_trace (ha : WeaklyTight A) (hb : MAD B)
    (hf : KatetovMap (generatedIdeal A) (generatedIdeal B) f) (hs : ¬ InIdeal B s) :
    ∃ t ⊆ s, ¬ InIdeal B t ∧ ¬ InIdeal A (f '' t) ∧
      ∃ e : t ≃ ↥(f '' t), (∀ x, (e x).val = f x.val) ∧
        ∀ r : Set t, InIdeal (traceFamily B t) r ↔ InIdeal (traceFamily A (f '' t)) (e '' r) := by
  obtain ⟨t,ht,hp,_,hi,hg⟩ := ha.injective_strong_trace hb hf hs
  have inj : InjOn f t := fun x hx y hy h =>
    congrArg Subtype.val (@hi ⟨x,hx⟩ ⟨y,hy⟩ h)
  let e := inj.bijOn_image.equiv f
  refine ⟨t,ht,hp,katetovMap_iff_image.mp hf _ hp,e,fun _ => rfl,fun r => ?_⟩
  rw [traceFamily_ideal (A := A),image_image]
  change _ ↔ InIdeal A ((f ∘ Subtype.val) '' r)
  exact ⟨hg.2 r,fun h =>
    InIdeal.mono (hg.1 ((f ∘ Subtype.val) '' r) h) (fun _ hx => mem_image_of_mem _ hx)⟩

end InfinitaryCombinatorics.MADTheory
