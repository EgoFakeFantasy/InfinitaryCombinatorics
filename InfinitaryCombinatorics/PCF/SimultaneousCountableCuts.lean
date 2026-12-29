import InfinitaryCombinatorics.PCF.CountableCutReading
import InfinitaryCombinatorics.PCF.RowCofinality
import InfinitaryCombinatorics.PCF.SigmaComplete
import InfinitaryCombinatorics.PCF.SmoothLabels

/-!
# Simultaneous reading on countable subproducts

Each domain of size at most ℵ₁ has a fixed set of at most κ sections.
Given any choice of at most ℵ₁ of these domains **afterwards**, we can
raise an arbitrary seed to one common section whose restriction to a
countable support of spectrum bounded by κ agrees pointwise with finitely
many of the preselected sections for that domain.

No progressiveness condition is imposed on the union of all possible
domains. We combine closure operations only for the domains requested.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set
universe u

variable {I : Type u} {a : I → Cardinal.{u}} {κ : Cardinal.{u}}

private def ReadsOn (a : I → Cardinal.{u}) (κ : Cardinal.{u}) (Q : Set I)
    (V : Set (Section a)) (F : Section a → Section a) : Prop :=
  ∀ (r : Point (ℵ₁ : Cardinal.{u}) → Section a) (c : Section a),
    (∀ i, ContinuousCut (fun t => r t i) (c i)) →
    (∀ t i, F (r t) i < c i) →
    ∀ S ⊆ Q, S.Countable → (∀ τ, OnSupport a S τ → τ ≤ κ) →
    ∃ W ⊆ V, W.Finite ∧ ∀ i ∈ S, ∃ w ∈ W, w i = c i

/-- Extend the local sections by zero outside the countable domain.
The same extension also transports its closure operation. -/
private theorem read_countable_domain (h : QuietThrough κ) (hk : ℵ₁ ≤ κ)
    (hr : ∀ i, (a i).IsRegular) (big : ∀ i, ℵ₁ < a i)
    {Q : Set I} (size : Q.Countable) :
    ∃ (V : Set (Section a)) (F : Section a → Section a), #V ≤ κ ∧ ReadsOn a κ Q V F := by
  classical
  let b (j : Q) := a j.val
  have reg (j : Q) : (b j).IsRegular := hr j.val
  have large (j : Q) : ℵ₁ < b j := big j.val
  obtain ⟨V,F,num,read⟩ := countable_cut_reading hk size.le_aleph0 reg large
    (h.spectrum size.le_aleph0 reg large)
  let res (s : Section a) : Section b := fun j => s j.val
  let ext (s : Section b) : Section a := fun i =>
    if hi : i ∈ Q then s ⟨i,hi⟩ else Ordinal.ToType.mk ⟨0,(hr i).ord_pos⟩
  have ext_in (s : Section b) (i : I) (hi : i ∈ Q) : ext s i = s ⟨i,hi⟩ :=
    dite_eq_left hi
  refine ⟨ext '' V,ext ∘ F ∘ res,mk_image_le.trans num,?_⟩
  intro r c cut closed S sub _ bound
  let T : Set Q := Subtype.val ⁻¹' S
  have hb (τ) (ht : OnSupport b T τ) : τ ≤ κ := by
    have small : #T ≤ #Q := mk_subtype_le _
    apply bound τ
    have hw := (onSupport_image_local (Subtype.val : Q → I) hr T (fun j _ =>
      small.trans_lt (size.le_aleph0.trans_lt (aleph0_lt_aleph_one.trans (large j))))).mpr ht
    exact hw.mono (image_preimage_subset _ _)
  have cl (t) (j : Q) : F (res (r t)) j < res c j := by
    change F (res (r t)) ⟨j.val,j.property⟩ < c j.val
    exact (ext_in (F (res (r t))) j.val j.property).symm.trans_lt (closed t j.val)
  obtain ⟨W,inV,fin,hit⟩ := read (res ∘ r) (res c) (fun j => cut j.val) cl T hb
  refine ⟨ext '' W,image_mono inV,fin.image ext,fun i hi => ?_⟩
  obtain ⟨w,hw,he⟩ := hit ⟨i,sub hi⟩ hi
  exact ⟨ext w,mem_image_of_mem ext hw,(ext_in w i (sub hi)).trans he⟩

/-- Take one pointwise strict bound for at most ℵ₁ operations. -/
private theorem merge_requests {X : Type u} (size : #X ≤ ℵ₁)
    (hr : ∀ i, (a i).IsRegular) (big : ∀ i, ℵ₁ < a i)
    (F : X → Section a → Section a) :
    ∃ G : Section a → Section a, ∀ v x i, F x v i < G v i := by
  choose G bound using fun v => section_bound hr (fun i => size.trans_lt (big i))
    (fun x => F x v)
  exact ⟨G,bound⟩

private theorem read_small_domain (h : QuietThrough κ) (hk : ℵ₁ ≤ κ)
    (hr : ∀ i, (a i).IsRegular) (big : ∀ i, ℵ₁ < a i)
    {Q : Set I} (size : #Q ≤ ℵ₁) :
    ∃ (V : Set (Section a)) (G : Section a → Section a), #V ≤ κ ∧ ReadsOn a κ Q V G := by
  obtain ⟨B,inc,num,cof⟩ := small_countable_rows size
  choose V F card read using fun j : B =>
    read_countable_domain h hk hr big (inc j.property).1
  obtain ⟨G,dominates⟩ := merge_requests num hr big F
  refine ⟨⋃ j, V j,G,union_size (aleph0_lt_aleph_one.le.trans hk) (num.trans hk) card,?_⟩
  intro r c cut closed S sub count bound
  obtain ⟨T,hT,inT⟩ := cof S ⟨count,sub⟩
  let j : B := ⟨T,hT⟩
  obtain ⟨W,inV,fin,hit⟩ := read j r c cut
    (fun t i => (dominates _ j i).trans (closed t i)) S inT count bound
  exact ⟨W,inV.trans (subset_iUnion V j),fin,hit⟩

/-- Each domain receives its own fixed list of candidate sections before
the requested domains and the lower bound are given. The same c works
for all requests. -/
theorem QuietThrough.simultaneous_reading (h : QuietThrough κ) (hk : ℵ₁ ≤ κ)
    (hr : ∀ i, (a i).IsRegular) (big : ∀ i, ℵ₁ < a i) :
    ∃ V : Set I → Set (Section a), (∀ Q, #(V Q) ≤ κ) ∧
      ∀ B : Set (Set I), #B ≤ ℵ₁ → (∀ Q ∈ B, #Q ≤ ℵ₁) →
      ∀ seed : Section a, ∃ c : Section a, (∀ i, seed i < c i) ∧
      ∀ Q ∈ B, ∀ S ⊆ Q, S.Countable → (∀ τ, OnSupport a S τ → τ ≤ κ) →
      ∃ W ⊆ V Q, W.Finite ∧ ∀ i ∈ S, ∃ w ∈ W, w i = c i := by
  have req (Q : Set I) : ∃ (V : Set (Section a)) (F : Section a → Section a),
      #V ≤ κ ∧ (#Q ≤ ℵ₁ → ReadsOn a κ Q V F) := by
    by_cases size : #Q ≤ ℵ₁
    · obtain ⟨V,F,num,read⟩ := read_small_domain h hk hr big size
      exact ⟨V,F,num,fun _ => read⟩
    exact ⟨∅,id,by simp,fun h' => (size h').elim⟩
  choose V F card read using req
  refine ⟨V,card,?_⟩
  intro B num size seed
  obtain ⟨G,dominates⟩ := merge_requests num hr big (fun j : B => F j.val)
  let := Cardinal.noMaxOrder (isRegular_aleph_one.{u}).aleph0_le
  obtain ⟨r,c,cut,step⟩ := continuous_history hr isRegular_aleph_one big
    (fun _ _ v i => max (seed i) (G v i))
  have low (t) (i) : max (seed i) (G (r t) i) < c i := by
    obtain ⟨z,hz⟩ := exists_gt t
    exact (step _ _ hz i).trans ((cut i).lt z)
  obtain ⟨t₀⟩ := point_nonempty (isRegular_aleph_one.{u})
  refine ⟨c,fun i => (le_max_left _ _).trans_lt (low t₀ i),?_⟩
  intro Q hQ
  apply read Q (size Q hQ) r c cut
  exact fun t i => (dominates (r t) ⟨Q,hQ⟩ i).trans
    ((le_max_right _ _).trans_lt (low t i))

end InfinitaryCombinatorics.PCF
