import InfinitaryCombinatorics.PCF.TimedLabels
import InfinitaryCombinatorics.PCF.EarlyCutReading

/-!
# Refinement preserving the original domains

Each domain starts with one collection of cells. The collection can
change at every step, but its descendants stay under the same index.
For each countable label set, only a cofinal family of rows needs to
participate in the simultaneous cut.
-/

namespace InfinitaryCombinatorics.PCF.Timed
open Set Cardinal
universe u
variable {X Y : Type u} {σ ν : Cardinal.{u}}

def ShortLayer (ν : Cardinal.{u}) (L : Set (Set (Set X))) : Prop :=
  #L < ν ∧ ∀ Q ∈ L, #Q ≤ ℵ₁

/-- A row can be recovered at every index recording all its labels. -/
def Captures (T : Set (Set (Point σ))) (M : T → Set (Set (Set X)))
    (e : Y → Set X) (l : Y → Finset (Point σ)) (R : Set (Set Y)) : Prop :=
  ∀ t : T, ∀ v ∈ R, (∀ i ∈ v, (l i : Set (Point σ)) ⊆ t.val) →
    ∃ Q ∈ M t, e '' v ⊆ Q

/-- The operation on layers is chosen before the row points, initial
domains and local cut κ. The fixed lower bound σ exceeds or equals
the cardinality of the entire family of requests at a step. -/
theorem refine_labels (h : QuietThrough ν) (reg : ν.IsRegular)
    (hs : ℵ₁ ≤ σ) (lt : σ < ν)
    {T : Set (Set (Point σ))} (num : #T ≤ σ) (count : ∀ t ∈ T, #t ≤ ℵ₀)
    {a : Set X → Cardinal.{u}} (hr : ∀ Z, (a Z).IsRegular) (big : ∀ Z, σ < a Z)
    {f : ∀ Z : Set X, Point (a Z) → Point σ → Set X}
    (shrink : ∀ Z j k, f Z j k ⊆ Z ∧ (ℵ₁ < #Z → #(f Z j k) < #Z))
    (cover : ∀ Z, ∀ x ∈ Z, ∃ i, ∀ j ≥ i, ∃ k, x ∈ f Z j k) :
    ∃ refineLayer : Set (Set (Set X)) → Set (Set (Set X)),
      (∀ L, ShortLayer ν L → ShortLayer ν (refineLayer L)) ∧
      ∀ (Y : Type u) (M : T → Set (Set (Set X))), (∀ t, ShortLayer ν (M t)) →
      ∀ κ : Cardinal.{u}, κ < ν → ∀ x : Y → X, #Y ≤ ℵ₁ →
      ∀ e : Y → Set X, (∀ i, x i ∈ e i) →
      ∀ (l : Y → Finset (Point σ)) (R : Set (Set Y)), RowCofinal R →
      (∀ v ∈ R, ∀ w ⊆ v, w ∈ R) → Captures T M e l R →
      ∃ (e' : Y → Set X) (l' : Y → Finset (Point σ)),
        (∀ i, x i ∈ e' i ∧ e' i ⊆ e i ∧ (ℵ₁ < #(e i) → #(e' i) < #(e i))) ∧
        Captures T (refineLayer ∘ M) e' l' (R ∩ GoodRows (a ∘ e) κ) := by
  classical
  have high := hs.trans_lt lt
  have large Z := hs.trans_lt (big Z)
  obtain ⟨V,short,read⟩ := h.strict_simultaneous_reading (high.trans_eq reg.cof_ord.symm) hr large
  let make (Q : Set (Set X)) (t : T) (s : Finset (V Q)) :=
    ⋃ Z : Q, ⋃ w : ↥s, f Z.val (w.val.val Z.val) '' t.val
  let refineLayer (L : Set (Set (Set X))) := ⋃ q : L, ⋃ t : T, range (make q.val t)
  have sm (Q) : #(Finset (V Q)) < ν := by
    cases finite_or_infinite (V Q) with
    | inl hf =>
      let := Fintype.ofFinite (V Q)
      exact (mk_lt_aleph0 _).trans (aleph0_lt_aleph_one.trans high)
    | inr => exact (mk_finset_of_infinite _).trans_lt (short Q)
  have preserve (L : Set (Set (Set X))) (layer : ShortLayer ν L) :
      ShortLayer ν (refineLayer L) := by
    refine ⟨?_,?_⟩
    · apply (card_iUnion_lt_iff_forall_of_isRegular reg layer.1).mpr
      intro q
      exact (card_iUnion_lt_iff_forall_of_isRegular reg (num.trans_lt lt)).mpr
        fun t => mk_range_le.trans_lt (sm q.val)
    intro D hD
    obtain ⟨q,hq⟩ := mem_iUnion.mp hD
    obtain ⟨t,s,rfl⟩ := mem_iUnion.mp hq
    have small := (aleph0_lt_aleph_one.{u}).le
    exact union_size small (layer.2 _ q.property) fun _ =>
      union_size small ((mk_finset_lt_aleph0 s).le.trans small) fun _ =>
        mk_image_le.trans ((count _ t.property).trans small)
  refine ⟨refineLayer,preserve,?_⟩
  intro Y M width κ cut x size e hit l R cof down old
  obtain ⟨B,good,len,cofinal⟩ := cof
  let part (p : T × B) := {i ∈ p.2.val | (l i : Set (Point σ)) ⊆ p.1.val}
  choose Q mem holds using fun p : T × B =>
    old p.1 (part p) (down _ (good p.2.property) _ (sep_subset _ _)) (fun _ m => m.2)
  have numQ : #(range Q) ≤ σ := by
    apply mk_range_le.trans
    simp only [mk_prod,lift_id]
    exact (mul_le_mul' num (len.trans hs)).trans_eq (mul_eq_self (aleph0_lt_aleph_one.le.trans hs))
  have widths : ∀ q ∈ range Q, #q ≤ ℵ₁ := by
    rintro _ ⟨p,rfl⟩
    exact (width p.1).2 _ (mem p)
  let children (Z : Set X) (j : Point (a Z)) := range (f Z j)
  have cov : ∀ Z, ∀ y ∈ Z, ∃ i, ∀ j ≥ i, ∃ U ∈ children Z j, y ∈ U := by
    intro Z y hy
    obtain ⟨i,hi⟩ := cover Z y hy
    refine ⟨i,fun j le => ?_⟩
    obtain ⟨k,hk⟩ := hi j le
    exact ⟨_,mem_range_self k,hk⟩
  obtain ⟨seed,keep⟩ := cell_descent_bound hr large cov size e x hit
  obtain ⟨c,above,finite⟩ := read (range Q) (fun Z => numQ.trans_lt (big Z)) widths seed
  obtain ⟨e',held⟩ := keep c above
  choose k eq using fun i => (show ∃ k, f (e i) (c (e i)) k = e' i from (held i).2)
  refine ⟨e',fun i => insert (k i) (l i),fun i => ⟨(held i).1,?_⟩,?_⟩
  · rw [← eq i]
    exact shrink _ _ _
  rintro t v ⟨prev,cnt,bd⟩ labels
  obtain ⟨w,hw,sub⟩ := cofinal v prev
  let p : T × B := (t,⟨w,hw⟩)
  have inc : v ⊆ part p := by
    intro i hi
    refine ⟨sub hi,fun z hz => labels i hi ?_⟩
    exact Finset.mem_insert.mpr (Or.inr hz)
  have inside : e '' v ⊆ Q p := (image_mono inc).trans (holds p)
  have low (τ) (supp : OnSupport a (e '' v) τ) : τ < ν :=
    (bd τ ((onSupport_image_local e hr v (fun i _ => (mk_set_le _).trans_lt
      (size.trans_lt (large (e i))))).mp supp)).trans_lt cut
  obtain ⟨W,subV,fin,readout⟩ := finite _ (mem_range_self p) _ inside (cnt.image e) low
  have fin' : ((Subtype.val : V (Q p) → Section a) ⁻¹' W).Finite :=
    fin.preimage Subtype.val_injective.injOn
  let s := fin'.toFinset
  refine ⟨make (Q p) t s,mem_iUnion.mpr ⟨⟨Q p,mem p⟩,mem_iUnion.mpr ⟨t,mem_range_self s⟩⟩,?_⟩
  rintro _ ⟨i,hi,rfl⟩
  obtain ⟨w,hw,ag⟩ := readout (e i) (mem_image_of_mem e hi)
  let u : V (Q p) := ⟨w,subV hw⟩
  have hu : u ∈ s := fin'.mem_toFinset.mpr hw
  refine mem_iUnion.mpr ⟨⟨e i,inside (mem_image_of_mem e hi)⟩,mem_iUnion.mpr ⟨⟨u,hu⟩,?_⟩⟩
  change e' i ∈ f (e i) (w (e i)) '' t.val
  rw [ag]
  exact ⟨k i,labels i hi (Finset.mem_insert_self _ _),eq i⟩

end InfinitaryCombinatorics.PCF.Timed
