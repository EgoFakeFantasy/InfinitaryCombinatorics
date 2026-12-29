import InfinitaryCombinatorics.PCF.CellDescent
import InfinitaryCombinatorics.PCF.SimultaneousCountableCuts

/-!
# Simultaneous refinement of a small collection of cells

A layer lists at most κ collections of at most ℵ₁ cells each. The next
layer is fixed before the target points and their current cells are
specified. We request agreement only for a cofinal family of old row
sets. At the next step every old requirement whose new column satisfies
the spectrum bound can be recovered in full.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set
universe u

variable {X Y : Type u} {κ : Cardinal.{u}}

def CellLayer (κ : Cardinal.{u}) (L : Set (Set (Set X))) : Prop :=
  #L ≤ κ ∧ ∀ Q ∈ L, #Q ≤ ℵ₁

/-- All cells indexed by v occur in a single collection in the layer. -/
def HoldsRows (L : Set (Set (Set X))) (e : Y → Set X) (R : Set (Set Y)) : Prop :=
  ∀ v ∈ R, ∃ Q ∈ L, e '' v ⊆ Q

private theorem finite_subsets_size {A : Type u} {V : Set A}
    (hk : ℵ₀ ≤ κ) (size : #V ≤ κ) :
    #{W : Set A | W ⊆ V ∧ W.Finite} ≤ κ := by
  classical
  let f (s : Finset V) := Subtype.val '' (s : Set V)
  have num : #(Finset V) ≤ κ := by
    cases finite_or_infinite V with
    | inl hf =>
      let := Fintype.ofFinite V
      exact (mk_lt_aleph0 _).le.trans hk
    | inr => exact (mk_finset_of_infinite _).trans_le size
  refine (mk_le_mk_of_subset ?_).trans (mk_range_le (f := f) |>.trans num)
  rintro W ⟨sub,fin⟩
  have h : ((Subtype.val : V → A) ⁻¹' W).Finite := fin.preimage Subtype.val_injective.injOn
  refine ⟨h.toFinset,?_⟩
  unfold f
  rw [h.coe_toFinset]
  exact image_preimage_eq_of_subset fun x hx => ⟨⟨x,sub hx⟩,rfl⟩

/-- One product coordinate per cell. It may be used by many different
rows. Even the family of requests B may depend on the current target. -/
theorem QuietThrough.refine_cells (h : QuietThrough κ) (hk : ℵ₁ ≤ κ)
    {a : Set X → Cardinal.{u}} (hr : ∀ Z, (a Z).IsRegular) (big : ∀ Z, ℵ₁ < a Z)
    {children : ∀ Z : Set X, Point (a Z) → Set (Set X)}
    (width : ∀ Z j, #(children Z j) ≤ ℵ₁)
    (cover : ∀ Z, ∀ x ∈ Z, ∃ i, ∀ j ≥ i, ∃ U ∈ children Z j, x ∈ U)
    {L : Set (Set (Set X))} (layer : CellLayer κ L) :
    ∃ M : Set (Set (Set X)), CellLayer κ M ∧
    ∀ (x : Y → X), #Y ≤ ℵ₁ → ∀ (e : Y → Set X), (∀ i, x i ∈ e i) →
    ∀ R : Set (Set Y), RowCofinal R → HoldsRows L e R →
    ∃ e' : Y → Set X,
      (∀ i, x i ∈ e' i ∧ ∃ j, e' i ∈ children (e i) j) ∧
      HoldsRows M e' (R ∩ GoodRows (a ∘ e) κ) := by
  classical
  obtain ⟨V,num,read⟩ := h.simultaneous_reading hk hr big
  let blocks (Q : Set (Set X)) (W : Set (Section a)) :=
    ⋃ Z : Q, ⋃ w : W, children Z.val (w.val Z.val)
  let choices (Q : Set (Set X)) := {W : Set (Section a) | W ⊆ V Q ∧ W.Finite}
  let M := ⋃ j : L, blocks j.val '' choices j.val
  have small : ℵ₀ ≤ ℵ₁ := aleph0_lt_aleph_one.le
  have inf := small.trans hk
  have nextLayer : CellLayer κ M := by
    refine ⟨union_size inf layer.1 (fun j =>
      mk_image_le.trans (finite_subsets_size inf (num j.val))),?_⟩
    intro D hd
    obtain ⟨j,W,hw,rfl⟩ := mem_iUnion.mp hd
    exact union_size small (layer.2 j.val j.property) (fun Z =>
      union_size small (hw.2.countable.le_aleph0.trans small) (fun w => width Z.val (w.val _)))
  refine ⟨M,nextLayer,?_⟩
  intro x size e mem R cof holds
  obtain ⟨B,good,len,cofinal⟩ := cof
  choose Q inL contains using fun j : B => holds j.val (good j.property)
  obtain ⟨seed,keep⟩ := cell_descent_bound hr big cover size e x mem
  have widths : ∀ q ∈ range Q, #q ≤ ℵ₁ := by
    rintro _ ⟨j,rfl⟩
    exact layer.2 _ (inL j)
  obtain ⟨c,high,finite⟩ := read (range Q) (mk_range_le.trans len) widths seed
  obtain ⟨e',he⟩ := keep c high
  refine ⟨e',fun i => ⟨(he i).1,_,(he i).2⟩,?_⟩
  rintro v ⟨old,count,bound⟩
  obtain ⟨w,hw,sub⟩ := cofinal v old
  let j : B := ⟨w,hw⟩
  have inside : e '' v ⊆ Q j := (image_mono sub).trans (contains j)
  have cut (τ) (supp : OnSupport a (e '' v) τ) := bound τ
    ((onSupport_image_local e hr v (fun i _ => (mk_set_le _).trans_lt
      (size.trans_lt (big (e i))))).mp supp)
  obtain ⟨W,subV,fin,hit⟩ :=
    finite _ (mem_range_self j) _ inside (count.image e) cut
  refine ⟨blocks (Q j) W,mem_iUnion.mpr ⟨⟨Q j,inL j⟩,W,⟨subV,fin⟩,rfl⟩,?_⟩
  rintro _ ⟨i,hi,rfl⟩
  obtain ⟨f,hf,eq⟩ := hit (e i) (mem_image_of_mem e hi)
  apply mem_iUnion.mpr
  refine ⟨⟨e i,inside (mem_image_of_mem e hi)⟩,mem_iUnion.mpr ⟨⟨f,hf⟩,?_⟩⟩
  change e' i ∈ children (e i) (f (e i))
  rw [eq]
  exact (he i).2

end InfinitaryCombinatorics.PCF
