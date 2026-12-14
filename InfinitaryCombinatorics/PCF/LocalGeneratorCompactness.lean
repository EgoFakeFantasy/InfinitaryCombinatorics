import InfinitaryCombinatorics.PCF.InnerLabels
import InfinitaryCombinatorics.PCF.GeneratorCompactness

/-!
# Compressed intersections from a local complete spectrum

We prescribe only the labels in the complete spectrum of a support S.
We can then compress constraints coming from arbitrary outer generators,
even those not on the prescribed list. The compactness step itself is
the existing small-union theorem applied to the restricted product.
Compare Abraham–Magidor, *Cardinal Arithmetic*, §6, for transitivity and
Eisworth, *The Pseudopower Dichotomy*, §2, for complete PCF covers.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I X Y : Type u} {a : I → Cardinal.{u}} {k : X → Cardinal.{u}}
  {B : Cardinal.{u} → Set I} {S T : Set I} {σ : Cardinal.{u}}

/-- Each of the small unions may use an unrelated list of outer labels. -/
def OuterUnion (B : Cardinal.{u} → Set I) (σ : Cardinal.{u}) (T : Set I) : Prop :=
  ∃ (R : Type u) (c : R → Cardinal.{u}), #R < σ ∧ T = ⋃ x, B (c x)

theorem OuterUnion.single (hs : σ.IsRegular) (B : Cardinal.{u} → Set I) (τ) :
    OuterUnion B σ (B τ) := by
  refine ⟨PUnit,fun _ => τ,by simpa using one_lt_aleph0.trans_le hs.aleph0_le,?_⟩
  exact Subset.antisymm (subset_iUnion (fun _ : PUnit.{u+1} => B τ) PUnit.unit)
    (iUnion_subset fun _ => Subset.rfl)

theorem TestsLabels.contains (h : TestsLabels a B k) (hr : ∀ i, (a i).IsRegular)
    (ht : OuterUnion B σ T) (x : X) (hx : CompleteOn a T σ (k x)) :
    B (k x) ⊆ T := by
  obtain ⟨R,c,hR,rfl⟩ := ht
  obtain ⟨y,hy⟩ := (completeOn_iUnion_iff hr hR _).mp hx
  exact (h _ x (hy.onSupport hr)).trans (subset_iUnion (fun y => B (c y)) y)

/-- A single trace on S needs only inner labels. -/
theorem TestsLabels.trace (h : TestsLabels a B k) (hB : JechSystem a B)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (hs : σ.IsRegular)
    (hk : ∀ ν, CompleteOn a S σ ν → ν ∈ range k) (ht : OuterUnion B σ T) :
    GeneratorUnion (fun x => (Subtype.val : S → I) ⁻¹' B (k x)) σ
      (Subtype.val ⁻¹' T) := by
  obtain ⟨D,hD,hn,hc⟩ := complete_cover hr hp hs
    (b := k) (B := B ∘ k) (fun x => hB.generates _) (S ∩ T)
    (fun _ hν => hk _ (hν.mono inter_subset_left))
  refine ⟨D,hD,Subset.antisymm ?_ (iUnion_subset fun x =>
    preimage_mono (h.contains hr ht _ ((hn _ x.property).mono inter_subset_right)))⟩
  intro i hi
  obtain ⟨x,hx,hi'⟩ := mem_iUnion₂.mp (hc ⟨i.property,hi⟩)
  exact mem_iUnion.mpr ⟨⟨x,hx⟩,hi'⟩

/-- A local complete spectrum suffices for both compressed intersection
and a small normal form on S. The ambient spectrum need not be small. -/
theorem TestsLabels.compact_on (h : TestsLabels a B k) (hB : JechSystem a B)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (hs : σ.IsRegular)
    (hk : ∀ ν, CompleteOn a S σ ν → ν ∈ range k)
    {T : Y → Set I} (ht : ∀ y, OuterUnion B σ (T y)) :
    GeneratorUnion (fun x => (Subtype.val : S → I) ⁻¹' B (k x)) σ
      (Subtype.val ⁻¹' (⋂ y, T y)) ∧
    ∃ F : Set Y, #F < σ ∧ S ∩ (⋂ y ∈ F, T y) = S ∩ (⋂ y, T y) := by
  have ha : SpectralSystem a k (B ∘ k) :=
    ⟨fun x => hB.generates _,fun x => hB.closed _,fun _ x => h _ x⟩
  let p : S → I := Subtype.val
  have hrs (i : S) := hr i.val
  have hps (i : S) := (mk_set_le S).trans_lt (hp i.val)
  have hg := ha.reindex p id hr hps
  have hks (ν) (hν : CompletePossible (a ∘ p) σ ν) :=
    hk ν ((completePossible_restrict_iff hr S).mp hν)
  have hts (y : Y) := h.trace hB hr hp hs hk (ht y)
  rw [preimage_iInter]
  refine ⟨generatorUnion_iInter hg hrs hps hs hks hts,?_⟩
  obtain ⟨F,hF,he⟩ := generatorUnion_compact hg hrs hps hs hks hts
  refine ⟨F,hF,Subset.antisymm ?_ ?_⟩
  · rintro i ⟨hi,hh⟩
    have hc : (⟨i,hi⟩ : S) ∈ ⋂ y ∈ F, p ⁻¹' T y :=
      mem_iInter₂.mpr fun y hy => mem_iInter₂.mp hh y hy
    exact ⟨hi,mem_iInter.mpr fun y => mem_iInter.mp (he.subset hc) y⟩
  exact fun i hi => ⟨hi.1,mem_iInter₂.mpr (fun y _ => mem_iInter.mp hi.2 y)⟩

/-- Construct the ambient system before knowing any of the constraints.
The size bound sees only the complete spectrum on S. -/
theorem local_generator_compactness (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hs : σ.IsRegular) (S : Set I)
    (hl : (range a ∩ Iic #X).Finite) (hb : ∀ x, Possible a (k x))
    (hk : ∀ ν, CompleteOn a S σ ν → ν ∈ range k) :
    ∃ B, JechSystem a B ∧ ∀ (Y : Type u) (T : Y → Set I),
      (∀ y, OuterUnion B σ (T y)) →
        ∃ F : Set Y, #F < σ ∧ S ∩ (⋂ y ∈ F, T y) = S ∩ (⋂ y, T y) := by
  obtain ⟨B,hB,h⟩ := jech_tests_finite_initial hr hp hl hb
  exact ⟨_,hB,fun _ _ ht => (h.compact_on hB hr hp hs hk ht).2⟩

end InfinitaryCombinatorics.PCF
