import InfinitaryCombinatorics.MAD.RealizeRows
import InfinitaryCombinatorics.PCF.Profile

/-!
# Parallel schedules on scattered sets of indices

The order of a set of size below ℵ_ω need not be an initial ordinal.
Copy a schedule from a sufficiently long initial segment, using that
the witnessing row lies strictly before a point of the test. Then
combine countably many such schedules at the first limit aleph.
-/

namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal Invariants
open scoped Ordinal
variable {Y : Set SIndex}

theorem Parallel.initial {i j : SIndex} (p : Parallel (Iio j)) (lt : i ≤ j) :
    Parallel (Iio i) := by
  obtain ⟨L,num,shape,hit⟩ := p
  have sub := Iio_subset_Iio lt
  refine ⟨L,fun x hx => num x (sub hx),fun x hx => shape x (sub hx),?_⟩
  intro X inc large
  obtain ⟨x,_,⟨t,ht,low⟩,row⟩ := hit X (inc.trans sub) large
  exact ⟨x,low.trans (inc ht),⟨t,ht,low⟩,row⟩

/-- Only the initial segment carrying the schedule has to be convex. -/
theorem Parallel.image_initial {a : SIndex} (p : Parallel (Iio a)) {g : SIndex → SIndex}
    (strict : StrictMonoOn g (Iio a)) : Parallel (g '' Iio a) := by
  classical
  obtain ⟨L,num,shape,hit⟩ := p
  let q (x : Iio a) := g x.val
  have inj : Function.Injective q := fun x y e =>
    Subtype.ext (strict.injOn x.property y.property e)
  let copy (x : Iio a) := (fun Z => g '' Z) '' L x.val
  let R := Function.extend q copy (fun _ => ∅)
  have at_image (x : SIndex) (hx : x < a) : R (g x) = (fun Z => g '' Z) '' L x :=
    inj.extend_apply _ _ ⟨x,hx⟩
  refine ⟨R,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [at_image x hx]
    exact mk_image_le.trans (num x hx)
  · rintro _ ⟨x,hx,rfl⟩ Z hZ
    rw [at_image x hx] at hZ
    obtain ⟨W,hW,rfl⟩ := hZ
    obtain ⟨sub,ot⟩ := shape x hx W hW
    have inc : W ⊆ Iio a := sub.trans (Iio_subset_Iio (mem_Iio.mp hx).le)
    have order := StrictMonoOn.orderIso g W (strict.mono inc)
    refine ⟨image_subset_iff.mpr fun y hy => strict (inc hy) hx (sub hy),?_⟩
    exact order.toRelIsoLT.ordinalType_congr.symm.trans ot
  intro X sub large
  let V := Iio a ∩ g ⁻¹' X
  have cov : X ⊆ g '' V := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := sub hz
    exact ⟨x,⟨hx,hz⟩,rfl⟩
  obtain ⟨x,hx,⟨t,ht,lt⟩,Z,hZ,inf⟩ := hit V inter_subset_left
    (large.trans ((mk_le_mk_of_subset cov).trans mk_image_le))
  refine ⟨g x,mem_image_of_mem g hx,⟨g t,ht.2,strict hx ht.1 lt⟩,g '' Z,?_,?_⟩
  · rw [at_image x hx]
    exact mem_image_of_mem (fun U => g '' U) hZ
  apply (inf.image (strict.injOn.mono (show Z ∩ V ⊆ Iio a from fun _ h => h.2.1))).mono
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨mem_image_of_mem _ hy.1,hy.2.2⟩

theorem parallel_of_order_bound {j : SIndex}
    (p : Parallel (Iio j)) (lt : OT Y < Ordinal.typein LT.lt j) : Parallel Y := by
  have h := lt.trans (Ordinal.typein_lt_type LT.lt j)
  obtain ⟨a,eq⟩ := Ordinal.typein_surj ((· < ·) : SIndex → SIndex → Prop) h
  have low : a < j := (Ordinal.typein_lt_typein LT.lt).mp (eq.trans_lt lt)
  have iso : Ordinal.type ((· < ·) : Iio a → Iio a → Prop) = OT Y := eq
  obtain ⟨e⟩ := Ordinal.type_eq.mp iso
  let toY (x : Iio a) := (e x).val
  let g := Function.extend (fun x : Iio a => x.val) toY id
  have inj : Function.Injective (fun x : Iio a => x.val) := Subtype.val_injective
  have at_x (x) (hx : x ∈ Iio a) : g x = (e ⟨x,hx⟩).val :=
    inj.extend_apply toY id ⟨x,hx⟩
  have strict : StrictMonoOn g (Iio a) := by
    intro x hx y hy l
    rw [at_x x hx,at_x y hy]
    exact (show e ⟨x,hx⟩ < e ⟨y,hy⟩ from e.map_rel_iff.mpr l)
  have cover : g '' Iio a = Y := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := hz
      rw [at_x x hx]
      exact (e _).property
    intro z hz
    obtain ⟨x,ex⟩ := e.surjective ⟨z,hz⟩
    exact ⟨x.val,x.property,(at_x _ x.property).trans (congrArg Subtype.val ex)⟩
  rw [← cover]
  exact (p.initial low.le).image_initial strict

theorem parallel_below_first_limit (b : boundingNumber = ℵ₁)
    (high : ℵ_ ω ≤ R0.splittingNumber) (small : #Y < ℵ_ ω) : Parallel Y := by
  have first : ℵ₀ < ℵ_ (ω : Ordinal.{0}) :=
    aleph_zero.symm.trans_lt (aleph_lt_aleph.mpr Ordinal.omega0_pos)
  obtain ⟨α,hα⟩ := mem_range_aleph_iff.mpr (le_max_left ℵ₀ (#Y))
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp (aleph_lt_aleph.mp
    (hα.trans_lt (max_lt first small)))
  let μ := ℵ_ ((n+1 : ℕ) : Ordinal.{0})
  have step : μ = Order.succ (ℵ_ (n : Ordinal.{0})) := by
    unfold μ
    rw [Nat.cast_succ,← succ_aleph]
  have low : boundingNumber ≤ μ := by
    rw [step,b,← succ_aleph0]
    exact Order.succ_le_succ (aleph0_le_aleph _)
  have lt : μ < R0.splittingNumber :=
    (aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 (n+1))).trans_le high
  obtain ⟨j,hj⟩ := Ordinal.typein_surj ((· < ·) : SIndex → SIndex → Prop)
    ((ord_lt_ord.mpr lt).trans_eq (Ordinal.type_toType _).symm)
  have init : InitialOrder (Iio j) μ := by
    refine ⟨(congrArg Ordinal.card hj).trans (card_ord _),?_⟩
    intro i hi
    refine (mk_le_mk_of_subset inter_subset_right).trans_lt ?_
    exact lt_ord.mp (((Ordinal.typein_lt_typein LT.lt).mpr (mem_Iio.mp hi)).trans_eq hj)
  apply parallel_of_order_bound (finite_parallel (n+1) low init)
  rw [hj,step]
  exact lt_ord.mpr (Order.lt_succ_iff.mpr ((le_max_right _ _).trans_eq hα.symm))

theorem parallel_of_countable_cover {I : Type} (b : boundingNumber = ℵ₁) (few : #I ≤ ℵ₀)
    (W : I → Set SIndex) (sub : ∀ i, W i ⊆ Y) (cover : Y ⊆ ⋃ i, W i)
    (p : ∀ i, Parallel (W i)) : Parallel Y := by
  classical
  choose L num shape hit using p
  let R (x : SIndex) (i : I) := if x ∈ W i then L i x else ∅
  refine ⟨fun x => ⋃ i, R x i,?_,?_,?_⟩
  · intro x _
    apply union_bound aleph0_lt_boundingNumber.le (few.trans aleph0_lt_boundingNumber.le)
    intro i
    unfold R
    split
    · exact num i x ‹x ∈ W i›
    simp
  · intro x _ Z hZ
    obtain ⟨i,hi⟩ := mem_iUnion.mp hZ
    unfold R at hi
    split at hi
    · exact shape i x ‹x ∈ W i› Z hi
    simp at hi
  intro X inc many
  have live : ∃ i, boundingNumber ≤ #(X ∩ W i : Set SIndex) := by
    by_contra! small
    have all : X ⊆ ⋃ i, X ∩ W i := by
      intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp (cover (inc hx))
      exact mem_iUnion.mpr ⟨i,hx,hi⟩
    have reg : boundingNumber.IsRegular := by rw [b]; exact isRegular_aleph_one
    exact many.not_gt ((mk_le_mk_of_subset all).trans_lt
      ((card_iUnion_lt_iff_forall_of_isRegular reg (few.trans_lt aleph0_lt_boundingNumber)).mpr small))
  obtain ⟨i,big⟩ := live
  obtain ⟨x,hx,⟨t,ht,lt⟩,Z,hZ,inf⟩ := hit i _ inter_subset_right big
  refine ⟨x,sub i hx,⟨t,ht.1,lt⟩,Z,mem_iUnion.mpr ⟨i,?_⟩,
    inf.mono (inter_subset_inter_right _ inter_subset_left)⟩
  simpa only [R,ite_eq_left hx] using hZ

/-- A gap of size ℵ_ω can be arbitrarily ordered. Each uncountable
test has an uncountable part inside one smaller piece. -/
theorem parallel_at_first_limit (b : boundingNumber = ℵ₁)
    (high : ℵ_ ω ≤ R0.splittingNumber) (small : #Y ≤ ℵ_ ω) : Parallel Y := by
  let μ : Cardinal.{0} := ℵ_ ω
  have cf : μ.ord.cof = ℵ₀ := by simp [μ]
  have lo : ℵ₀ ≤ μ := aleph0_le_aleph _
  obtain ⟨q,_,cof⟩ := PCF.fundamental (T := PCF.Point μ)
    (cf.symm.trans (Ordinal.cof_toType _).symm)
  obtain ⟨e⟩ : Nonempty (Y ↪ PCF.Point μ) := small.trans_eq (mk_ord_toType _).symm
  let W (n) := Subtype.val '' (e ⁻¹' Iic (q n))
  refine parallel_of_countable_cover b (mk_ord_toType _).le W
    (fun _ => image_subset_iff.mpr fun x _ => x.property) ?_ ?_
  · intro x hx
    obtain ⟨_,⟨n,rfl⟩,le⟩ := cof (e ⟨x,hx⟩)
    exact mem_iUnion.mpr ⟨n,⟨x,hx⟩,le,rfl⟩
  intro n
  apply parallel_below_first_limit b high
  have short : #(Iic (q n)) < μ :=
    (mk_Iic_lt (q n) (by simp [PCF.Point]) (lo.trans_eq (mk_ord_toType _).symm)).trans_eq
      (mk_ord_toType _)
  exact mk_image_le.trans_lt ((mk_preimage_of_injective _ _ e.injective).trans_lt short)

end InfinitaryCombinatorics.MADTheory.ShelahPlate
