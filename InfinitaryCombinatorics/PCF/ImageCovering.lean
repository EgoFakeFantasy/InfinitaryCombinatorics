import InfinitaryCombinatorics.PCF.ImageCofinality
import InfinitaryCombinatorics.PCF.CovPP
import InfinitaryCombinatorics.PCF.GammaContinuity

/-!
# Covering modulo an ideal: lower bounds

Eisworth, *Covering numbers and pcf theory*, Theorem 3 (4) ≤ (1).
Every covered list is pulled back along the image map witnessing
admissibility. The whole regular interval need not be progressive.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X Y B : Type u} {a : I → Cardinal.{u}} {b : B → Cardinal.{u}}
  {A : Ideal Y} {J : Ideal I} {σ τ κ M : Cardinal.{u}}

/-- A list indexed by the actual domain of A must be covered on
an A-large set. It is not enough to cover an arbitrary positive part. -/
def ImageCoverBound (A : Ideal Y) (X : Type u) (κ σ M : Cardinal.{u}) : Prop :=
  ∃ P : Set (Set X), #P ≤ M ∧ (∀ C ∈ P, #C ≤ κ) ∧
    ∀ g : Y → X, ∃ F : Set (Set X), F ⊆ P ∧ #F < σ ∧ A.Eventually fun y => g y ∈ ⋃₀ F

noncomputable def imageCov (A : Ideal Y) (X : Type u) (κ σ : Cardinal.{u}) : Cardinal.{u} :=
  sInf {M | ImageCoverBound A X κ σ M}

theorem imageCov_spec (A : Ideal Y) (X : Type u) (ht : #Y ≤ κ) (hs : 1 < σ) :
    IsLeast {M | ImageCoverBound A X κ σ M} (imageCov A X κ σ) := by
  let P := {C : Set X | #C ≤ κ}
  have h : ImageCoverBound A X κ σ #P := by
    refine ⟨P,le_rfl,fun _ h => h,fun g => ⟨{range g},singleton_subset_iff.mpr
      (mk_range_le.trans ht),(mk_singleton _).trans_lt hs,?_⟩⟩
    exact A.eventually_of_forall fun y => mem_sUnion.mpr ⟨_,mem_singleton _,mem_range_self y⟩
  obtain ⟨M,hM,hm⟩ := Cardinal.lt_wf.has_min {M | ImageCoverBound A X κ σ M} ⟨_,h⟩
  have he : IsLeast {M | ImageCoverBound A X κ σ M} M :=
    ⟨hM,fun _ h' => le_of_not_gt (hm _ h')⟩
  exact (show imageCov A X κ σ = M from he.csInf_eq).symm ▸ he

theorem ImageCoverBound.base (h : ImageCoverBound A X κ σ M)
    (hk : ℵ₀ ≤ κ) (hl : κ < #X) (hj : A.IsProper) : #X ≤ M := by
  obtain ⟨P,hp,hc,h⟩ := h
  have he : ⋃₀ P = Set.univ := eq_univ_of_forall fun x => by
    obtain ⟨F,hf,_,hs⟩ := h (fun _ => x)
    exact sUnion_mono hf (by_contra fun hn => hj.not_eventually_of_forall_not (fun _ => hn) hs)
  have bound := sUnion_size (hk.trans (le_max_left κ M)) (hp.trans (le_max_right _ _))
    (fun s hs => (hc s hs).trans (le_max_left _ _))
  rw [he,mk_univ] at bound
  exact (le_max_iff.mp bound).resolve_left hl.not_ge

/-- A single function per block works for all extensions of all images. -/
theorem ImageCoverBound.cofinal (h : ImageCoverBound A X κ σ M)
    (hr : ∀ i, (a i).IsRegular) (ha : ∀ i, κ < a i) (hb : ∀ i, a i ≤ #X) :
    ∃ D : Set (Section a), #D ≤ M ∧ ImageCofinal A a σ D := by
  classical
  obtain ⟨P,hp,hc,hcov⟩ := h
  have emb (i) : Nonempty (Point (a i) ↪ X) := (mk_ord_toType _).trans_le (hb i)
  let e (i) := Classical.choice (emb i)
  have bound (C : P) (i) : ∃ x : Point (a i), ∀ y, e i y ∈ C.val → y < x := by
    obtain ⟨x,hx⟩ := strict_bound (hr i)
      ((mk_preimage_of_injective (e i) _ (e i).injective).trans_lt
        ((hc C.val C.property).trans_lt (ha i))) Subtype.val
    exact ⟨x,fun y hy => hx ⟨y,hy⟩⟩
  choose d hd using bound
  refine ⟨range d,mk_range_le.trans hp,?_⟩
  rintro J _ _ ⟨p,he⟩ g
  obtain ⟨F,hF,hf,hg⟩ := hcov (fun y => e (p y) (g (p y)))
  let f (C : F) : range d := ⟨_,mem_range_self (⟨C.val,hF C.property⟩ : P)⟩
  refine ⟨range f,mk_range_le.trans_lt hf,he _ (A.eventually_mono hg ?_)⟩
  intro y hy
  obtain ⟨C,hC,hv⟩ := mem_sUnion.mp hy
  exact ⟨f ⟨C,hC⟩,mem_range_self _,hd ⟨C,hF hC⟩ _ _ hv⟩

theorem ImageCoverBound.product_le (h : ImageCoverBound A X κ σ M)
    (hr : ∀ i, (a i).IsRegular) (ha : ∀ i, κ < a i) (hb : ∀ i, a i ≤ #X)
    (hs : 1 < σ) : imageCofinality A a σ ≤ M :=
  (imageCofinality_spec A hr hs).2 (h.cofinal hr ha hb)

/-- Restriction to a positive set generally needs a new map.
Outside the positive set send the old map to one chosen point. -/
theorem ExtendsImage.restrict (h : ExtendsImage A J) {S : Set I} (hS : ¬ J.Small (· ∈ S)) :
    ExtendsImage A (J.restrictAlong (Subtype.val : S → I)) := by
  classical
  obtain ⟨p,hp⟩ := h
  have hn : S.Nonempty := by
    by_contra h
    exact hS (J.subset_small J.empty_small fun i hi => h ⟨i,hi⟩)
  obtain ⟨i,hi⟩ := hn
  let q (y : Y) : S := if he : p y ∈ S then ⟨p y,he⟩ else ⟨i,hi⟩
  refine ⟨q,fun Z hz => hp _ (A.subset_small hz ?_)⟩
  rintro y ⟨j,hj,h⟩
  have h' : p y ∈ S := hj ▸ j.property
  have eq : q y = j := by
    rw [show q y = ⟨p y,h'⟩ from dif_pos h']
    exact Subtype.ext hj.symm
  change Z (q y)
  rwa [eq]

theorem ExtendsImage.push (h : ExtendsImage A J) (p : I → B) :
    ExtendsImage A (J.pushforward p) := by
  obtain ⟨q,hq⟩ := h
  exact ⟨p ∘ q,fun T hT => hq (T ∘ p) hT⟩

/-- Extend a witnessing ideal to a larger product along a
label-preserving map with small fibres. -/
theorem ImagePossible.map (h : ImagePossible A a σ τ) (p : I → B)
    (eq : ∀ i, a i = b (p i)) (hr : ∀ j, (b j).IsRegular)
    (hf : ∀ j, #{i // p i = j} < b j) : ImagePossible A b σ τ := by
  obtain ⟨ht,J,hj,hc,he,h⟩ := h
  exact ⟨ht,_,hj.pushforward p,complete_pushforward hc p,he.push p,
    tcf_pushforward_of_small_fibres p eq hr hf hj ht h⟩

theorem ImagePossible.product_le (h : ImagePossible A a σ τ)
    (hr : ∀ i, (a i).IsRegular) (hs : 1 < σ) : τ ≤ imageCofinality A a σ := by
  obtain ⟨_,hle,hd⟩ := (imageCofinality_spec A hr hs).1
  exact (hd.lower h).trans hle

end InfinitaryCombinatorics.PCF
