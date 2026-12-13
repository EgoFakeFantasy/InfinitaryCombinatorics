import InfinitaryCombinatorics.PCF.VeryGood
import InfinitaryCombinatorics.PCF.Reflection

/-! Diagonal domination and scale existence on small products of regulars.
The block index need not be a natural number, or enumerate increasing factors. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set Ordinal
universe u
variable {I : Type u} [LinearOrder I] {a : I → Cardinal.{u}} {κ θ : Cardinal.{u}}

theorem Factors.section (ha : Factors a κ) : Nonempty (Section a) := by
  have h (i : I) : Nonempty (Point (a i)) := mk_ne_zero_iff.mp (by
    rw [Point,mk_ord_toType]
    exact (aleph0_pos.trans_le (ha.regular i).aleph0_le).ne')
  exact ⟨fun i => Classical.choice (h i)⟩

/-- Split a family of size at most κ into I-many blocks. At coordinate j,
first bound each block smaller than a j, then bound the block bounds.
Every fixed block is included from some coordinate onwards. -/
theorem Factors.directed (ha : Factors a κ) (hi : #I < κ)
    {Y : Type u} (hy : #Y ≤ κ) (f : Y → Section a) :
    ∃ g : Section a, ∀ y, TailLT (f y) g := by
  classical
  let B := Σ i, Point (a i)
  have size : κ ≤ #B := by
    by_contra! h
    obtain ⟨i,hit⟩ := ha.tend _ h
    have hle : #(Point (a i)) ≤ #B :=
      mk_le_of_injective (f := fun x => (⟨i,x⟩ : B)) (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2)
    exact (hit i le_rfl).not_ge ((mk_ord_toType _).ge.trans hle)
  obtain ⟨e⟩ := (show Nonempty (Y ↪ B) from hy.trans size)
  obtain ⟨z⟩ := ha.section
  let d : B → Section a := Function.extend e f (fun _ => z)
  have block (j i : I) : ∃ b : Point (a j), a i < a j → ∀ x : Point (a i), d ⟨i,x⟩ j < b := by
    by_cases h : a i < a j
    · obtain ⟨b,hb⟩ := strict_bound (ha.regular j) ((mk_ord_toType _).trans_lt h)
        (fun x => d ⟨i,x⟩ j)
      exact ⟨b,fun _ => hb⟩
    · exact ⟨z j,fun h' => (h h').elim⟩
  choose b hb using block
  have allBlocks (j : I) : ∃ t : Point (a j), #I < a j → ∀ i, b j i < t := by
    by_cases h : #I < a j
    · obtain ⟨t,ht⟩ := strict_bound (ha.regular j) h (b j)
      exact ⟨t,fun _ => ht⟩
    · exact ⟨z j,fun h' => (h h').elim⟩
  choose g hg using allBlocks
  obtain ⟨u,hu⟩ := ha.tend _ hi
  have le (p : B) : TailLT (d p) g := by
    obtain ⟨i,x⟩ := p
    obtain ⟨v,hv⟩ := ha.tend _ (ha.below i)
    refine ⟨max u v,fun j hj => ?_⟩
    obtain ⟨hu',hv'⟩ := max_le_iff.mp hj
    exact (hb j i (hv j hv') x).trans (hg j (hu j hu') i)
  exact ⟨g,fun y => by simpa only [d,e.injective.extend_apply] using le (e y)⟩

/-- A target enumeration suffices. Recursion absorbs both the new target
and all earlier stages in a single application of directedness. -/
theorem Factors.scale_of_small_product (ha : Factors a κ) (hi : #I < κ)
    (hp : #(Section a) ≤ Order.succ κ) : Nonempty (TailScale a (Point (Order.succ κ))) := by
  classical
  let X := Point (Order.succ κ)
  have he : #(Section a) ≤ #X := hp.trans_eq (mk_ord_toType _).symm
  obtain ⟨e⟩ := (show Nonempty (Section a ↪ X) from he)
  obtain ⟨z⟩ := ha.section
  let target : X → Section a := Function.extend e id (fun _ => z)
  obtain ⟨i,_⟩ := ha.tend _ hi
  have hk := (ha.regular i).aleph0_le.trans (ha.below i).le
  have step (y : X) (v : ∀ x, x < y → Section a) :
      ∃ g : Section a, TailLT (target y) g ∧ ∀ x h, TailLT (v x h) g := by
    have small : #(Iic y) < Order.cof X := Cardinal.lift_lt.mp
      (PcfProject.smallInitialSegments_ord_toType_of_isRegular (isRegular_succ hk) y)
    rw [show Order.cof X = Order.succ κ from
      (cof_toType _).trans (isRegular_succ hk).cof_ord] at small
    let d (x : Iic y) := if h : x.val < y then v x.val h else target y
    obtain ⟨g,hg⟩ := ha.directed hi (Order.lt_succ_iff.mp small) d
    exact ⟨g,by simpa only [d,dif_neg (lt_irrefl y)] using hg ⟨y,mem_Iic.mpr le_rfl⟩,
      fun x h => by simpa only [d,dif_pos h] using hg ⟨x,h.le⟩⟩
  let f : X → Section a := WellFounded.fix wellFounded_lt (fun y v => (step y v).choose)
  have eq (y) : f y = (step y (fun x _ => f x)).choose := WellFounded.fix_eq _ _ _
  have rule (y) : TailLT (target y) (f y) ∧ ∀ x < y, TailLT (f x) (f y) := by
    rw [eq y]
    exact (step y (fun x _ => f x)).choose_spec
  refine ⟨f,fun {_ y} h => (rule y).2 _ h,fun g => ⟨e g,?_⟩⟩
  simpa only [target,e.injective.extend_apply,id] using (rule (e g)).1

theorem Factors.product_bound (ha : Factors a κ) (hi : #I < κ) (hk : ℵ₀ ≤ κ) :
    #(Section a) ≤ 2 ^ κ := by
  have hn := (aleph0_pos.trans_le (ha.large_index hk)).ne'
  calc
    #(Section a) = Cardinal.prod (fun i => #(Point (a i))) := mk_pi _
    _ ≤ Cardinal.prod (fun _ : I => κ) := Cardinal.prod_le_prod _ _ fun i =>
      (mk_ord_toType _).trans_le (ha.below i).le
    _ = κ ^ #I := prod_const' _ _
    _ ≤ (2 ^ κ) ^ #I := power_le_power_right (cantor _).le
    _ = 2 ^ κ := by rw [← power_mul,mul_eq_left hk hi.le hn]

/-- Under local GCH the input scale is constructed on this very product. -/
theorem Factors.veryGood_of_gch_square (ha : Factors a κ) (hi : #I < κ) (hk : ℵ₀ ≤ κ)
    (hg : 2 ^ κ = Order.succ κ) (hs : JensenSquare κ) :
    ∃ G : TailScale a (Point (Order.succ κ)), VeryGoodScale G.seq := by
  obtain ⟨F⟩ := ha.scale_of_small_product hi ((ha.product_bound hi hk).trans_eq hg)
  obtain ⟨G,_,hG⟩ := F.veryGood_of_square ha hk hs
  exact ⟨G,hG⟩

/-- With the same arithmetic assumption the transfer principle produces
a scale with stationarily many bad points of the specified cofinality. -/
theorem Factors.bad_of_gch_transfer (ha : Factors a κ) (hi : #I < κ) (hk : ℵ₀ ≤ κ)
    (hg : 2 ^ κ = Order.succ κ) (hr : θ.IsRegular) (hI : #I < θ) (ht : θ ≤ κ)
    (h : OrderedTransfer (Point (Order.succ κ)) I κ θ) :
    ∃ F : TailScale a (Point (Order.succ κ)), BadScale F.seq ∧
      Stationary {δ | Order.cof (Iio δ) = θ ∧ BadAt F.seq δ} := by
  obtain ⟨F⟩ := ha.scale_of_small_product hi ((ha.product_bound hi hk).trans_eq hg)
  letI := Cardinal.noMaxOrder (hk.trans (Order.lt_succ κ).le)
  letI : Nonempty (Order.succ κ).ord.ToType := mk_ne_zero_iff.mp
    ((mk_ord_toType _).trans_ne (aleph0_pos.trans_le (hk.trans (Order.lt_succ _).le)).ne')
  have hx : κ ≤ #(Point (Order.succ κ)) := (Order.lt_succ _).le.trans_eq (mk_ord_toType _).symm
  have hc : θ < Order.cof (Point (Order.succ κ)) := by
    rw [show Order.cof (Point (Order.succ κ)) = Order.succ κ from
      (cof_toType _).trans (isRegular_succ hk).cof_ord]
    exact ht.trans_lt (Order.lt_succ _)
  exact ⟨F,F.bad_of_transfer (fun i => (ha.below i).le) hx hr hI hc h,
    F.stationary_bad_of_transfer (fun i => (ha.below i).le) hx hr hI hc h⟩

end InfinitaryCombinatorics.PCF
