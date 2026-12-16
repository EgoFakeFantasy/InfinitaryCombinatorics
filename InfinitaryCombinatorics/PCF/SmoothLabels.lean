import InfinitaryCombinatorics.PCF.CompleteSpectrum
import InfinitaryCombinatorics.PCF.TransitiveGenerators

/-!
# Restriction and smooth generators on small spectra

Abraham–Magidor, *Cardinal Arithmetic*, §6, and Eisworth, *The
Pseudopower Dichotomy*, Definitions 2.1.1–2.1.2. The same generators
work under arbitrary progressive reindexings, even with repetitions.
We use an enlarged progressive product, not progressivity of pcf(A)
or closure of an elementary submodel.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X Y R : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {σ τ : Cardinal.{u}} {S : Set I}

/-- Image transport for σ-complete PCF. Only progressivity on S is
needed, and the map may identify coordinates. -/
theorem completeOn_image_iff (g : I → X) (hr : ∀ x, (b x).IsRegular)
    (S : Set I) (hp : ∀ i ∈ S, #S < b (g i)) :
    CompleteOn b (g '' S) σ τ ↔ CompleteOn (b ∘ g) S σ τ := by
  rw [← completePossible_restrict_iff hr,
    ← completePossible_restrict_iff (a := b ∘ g) (fun i => hr (g i))]
  constructor
  · intro h
    refine CompletePossible.compose (fun i : S => hr (g i.val))
      (fun i => mk_image_le.trans_lt (hp i.val i.property)) ?_ h
    rintro ⟨_,i,hi,rfl⟩
    exact (CompleteOn.coordinate (S := univ) (fun j : S => hr (g j.val))
      (mem_univ (⟨i,hi⟩ : S))).completePossible
  intro h
  refine CompletePossible.compose (fun x : g '' S => hr x.val) ?_ ?_ h
  · rintro ⟨_,i,hi,rfl⟩
    exact hp i hi
  intro i
  exact (CompleteOn.coordinate (S := univ) (fun x : g '' S => hr x.val)
    (mem_univ (⟨g i.val,mem_image_of_mem g i.property⟩ : g '' S))).completePossible

theorem onSupport_image_local (g : I → X) (hr : ∀ x, (b x).IsRegular)
    (S : Set I) (hp : ∀ i ∈ S, #S < b (g i)) :
    OnSupport b (g '' S) τ ↔ OnSupport (b ∘ g) S τ := by
  rw [← completeOn_aleph0_iff hr,
    ← completeOn_aleph0_iff (a := b ∘ g) (fun i => hr (g i))]
  exact completeOn_image_iff g hr S hp

theorem below_iff_onSupport (hr : ∀ i, (a i).IsRegular) :
    (belowIdeal a τ).Small (· ∈ S) ↔ ∀ ν, OnSupport a S ν → ν < τ := by
  constructor
  · rintro h ν ⟨U,hu,hn,ht⟩
    exact (cofBelow_iff a ht τ).mp (h U hu hn)
  intro h U hu hn
  obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed hr hu
  exact (cofBelow_iff a ht τ).mpr (h ν ⟨U,hu,hn,ht⟩)

theorem below_image_iff (g : I → X) (hr : ∀ x, (b x).IsRegular)
    (hp : ∀ i, #I < b (g i)) (S : Set I) :
    (belowIdeal b τ).Small (· ∈ (g '' S)) ↔ (belowIdeal (b ∘ g) τ).Small (· ∈ S) := by
  rw [below_iff_onSupport hr,below_iff_onSupport (a := b ∘ g) (fun i => hr (g i))]
  simp only [onSupport_image_local g hr S (fun i _ => (mk_set_le S).trans_lt (hp i))]

/-- Generators pull back, not just modulo an unspecified small set:
the actual preimage generates the new successor step. -/
theorem Generates.comap {B : Set X} (h : Generates b τ B) (g : I → X)
    (hr : ∀ x, (b x).IsRegular) (hp : ∀ i, #I < b (g i)) :
    Generates (b ∘ g) τ (g ⁻¹' B) := by
  intro T
  rw [← below_image_iff g hr hp,← below_image_iff g hr hp, image_diff_preimage]
  exact h (g '' T)

theorem closure_preimage_subset (g : I → X) (hr : ∀ x, (b x).IsRegular)
    (hp : ∀ i, #I < b (g i)) (B : Set X) :
    pcfClosure (b ∘ g) (g ⁻¹' B) ⊆ g ⁻¹' pcfClosure b B := by
  intro i hi
  exact ((onSupport_image_local (τ := b (g i)) g hr (g ⁻¹' B)
    (fun j _ => (mk_set_le _).trans_lt (hp j))).mpr hi).mono (image_preimage_subset _ _)

theorem closed_preimage (g : I → X) (hr : ∀ x, (b x).IsRegular)
    (hp : ∀ i, #I < b (g i)) {B : Set X} (hb : pcfClosure b B = B) :
    pcfClosure (b ∘ g) (g ⁻¹' B) = g ⁻¹' B := by
  refine Subset.antisymm ?_ (subset_pcfClosure (fun i => hr (g i)) _)
  exact (closure_preimage_subset g hr hp B).trans (preimage_mono hb.subset)

theorem Generates.fiber (h : Generates a τ S) (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) {i : I} (hi : a i = τ) : i ∈ S := by
  subst τ
  exact not_not.mp (ultra_generator hr hp h (Ideal.excludePoint_isUltrafilterDual i)
    (principal_tcf a hr i))

theorem Generates.le (h : Generates a τ S) (hr : ∀ i, (a i).IsRegular)
    {i : I} (hi : i ∈ S) : a i ≤ τ :=
  Order.lt_succ_iff.mp ((cofBelow_iff a (principal_tcf a hr i) _).mp
    (h.small _ (Ideal.excludePoint_isUltrafilterDual i) (fun hn => hn hi)))

/-- A transitive (smooth) system for the labels b on the product a.
The quantifier is over equal cardinal labels, not equal index codes. -/
structure SmoothOn (a : I → Cardinal.{u}) (b : X → Cardinal.{u})
    (B : X → Set I) : Prop where
  generates : ∀ x, Generates a (b x) (B x)
  transitive : ∀ x y i, i ∈ B x → a i = b y → B y ⊆ B x

variable {B : X → Set I}

theorem SmoothOn.reindex (h : SmoothOn a b B) (p : R → I) (q : Y → X)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ r, #R < a (p r)) :
    SmoothOn (a ∘ p) (b ∘ q) (fun y => p ⁻¹' B (q y)) :=
  ⟨fun y => (h.generates (q y)).comap p hr hp,
    fun x y r hi he => preimage_mono (h.transitive (q x) (q y) (p r) hi he)⟩

theorem SmoothOn.of_transitive {C : I → Set I} (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (h : ∀ i, Generates a (a i) (C i))
    (hc : ∀ i j, i ∈ C j → C i ⊆ C j) : SmoothOn a a C := by
  refine ⟨h,fun x y i hi he => ?_⟩
  exact (hc y i ((h i).fiber hr hp he.symm)).trans (hc i x hi)

theorem SmoothOn.label_eq {C : I → Set I} (h : SmoothOn a a C)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    {i j : I} (he : a i = a j) : C i = C j :=
  Subset.antisymm (h.transitive j i j ((h.generates j).fiber hr hp rfl) he.symm)
    (h.transitive i j i ((h.generates i).fiber hr hp rfl) he)

theorem SmoothOn.mem_iff {C : I → Set I} (h : SmoothOn a a C)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) {i j : I} :
    i ∈ C j ↔ C i ⊆ C j :=
  ⟨fun hi => h.transitive j i i hi rfl,fun hs => hs ((h.generates i).fiber hr hp rfl)⟩

theorem smooth_self (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    ∃ C, SmoothOn a a C := by
  obtain ⟨C,hg,ht⟩ := transitive_generators hr hp
  exact ⟨C,SmoothOn.of_transitive hr hp hg ht⟩

/-- Add any small list of possible cofinalities to the index set.
For the chosen system C on the enlarged product both coordinate
restriction and label restriction are free, by `SmoothOn.reindex`.
In particular repeated spectral labels have identical generators. -/
theorem smooth_enlargement (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hx : ∀ i, #X < a i) (hb : ∀ x, Possible a (b x)) :
    let c := Sum.elim a b
    (∀ z, (c z).IsRegular) ∧ (∀ z, #(I ⊕ X) < c z) ∧
      (∀ ν, Possible c ν ↔ Possible a ν) ∧ ∃ C, SmoothOn c c C := by
  let c := Sum.elim a b
  have hu : ∀ z, Possible a (c z) := Sum.rec (possible_coordinate _ hr) hb
  have hreg (z) := (hu z).1
  have hsize (i) : #(I ⊕ X) < a i := by
    rw [mk_sum,lift_id,lift_id]
    exact add_lt_of_lt (hr i).aleph0_le (hp i) (hx i)
  have hprog (z) : #(I ⊕ X) < c z := by
    obtain ⟨i,hi⟩ := (hu z).lower hr
    exact (hsize i).trans_le hi
  refine ⟨hreg,hprog,fun ν => ⟨possible_of_possible hr hsize hu,?_⟩,smooth_self hreg hprog⟩
  have he (i : I) : Possible c (a i) := possible_coordinate c hreg (.inl i)
  exact possible_of_possible hreg
    (fun z => (mk_le_of_injective (Sum.inl_injective (β := X))).trans_lt (hprog z)) he

/-- Simultaneous generators on A for all coordinates and all prescribed
labels. Smoothness, saturated membership, and equality of generators
with equal labels hold on the very same choices. -/
theorem smooth_labels (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hx : ∀ i, #X < a i) (hb : ∀ x, Possible a (b x)) :
    let c := Sum.elim a b
    ∃ C, SmoothOn a c C ∧ (∀ x y, c x = c y → C x = C y) ∧
      ∀ x i, i ∈ C x ↔ C (.inl i) ⊆ C x := by
  let c := Sum.elim a b
  obtain ⟨hreg,hprog,_,B,h⟩ := smooth_enlargement hr hp hx hb
  let p : I → I ⊕ X := Sum.inl
  let C (x : I ⊕ X) := p ⁻¹' B x
  have hs : SmoothOn a c C := h.reindex p id hreg hp
  refine ⟨C,hs,fun x y he => congrArg (preimage p) (h.label_eq hreg hprog he),
    fun x i => ⟨fun hi => hs.transitive x (.inl i) i hi rfl,?_⟩⟩
  exact fun hi => hi ((hs.generates (.inl i)).fiber hr hp rfl)

theorem smooth_generators_for (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hx : ∀ i, #X < a i) (hb : ∀ x, Possible a (b x)) :
    ∃ B, SmoothOn a b B ∧ (∀ x y, b x = b y → B x = B y) ∧
      ∀ x i j, a i = a j → (i ∈ B x ↔ j ∈ B x) := by
  obtain ⟨C,h,hc,hm⟩ := smooth_labels hr hp hx hb
  refine ⟨fun x => C (.inr x),
    ⟨fun x => h.generates (.inr x),fun x y i => h.transitive (.inr x) (.inr y) i⟩,
    fun x y => hc (.inr x) (.inr y),fun x i j he => ?_⟩
  rw [hm,hm,hc (.inl i) (.inl j) he]

end InfinitaryCombinatorics.PCF
