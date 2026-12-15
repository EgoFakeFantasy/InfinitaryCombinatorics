import InfinitaryCombinatorics.PCF.RevisedDensity
import InfinitaryCombinatorics.PCF.BoundedGuesses
import InfinitaryCombinatorics.Principles.ClubGuessing
import InfinitaryCombinatorics.Principles.Guessing

/-!
# Revised GCH and diamond

Abraham–Magidor, Cardinal Arithmetic §8.3, Theorem 8.21.
The lists below guess both the target and the same club of guesses.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set Ordinal PcfProject
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {L μ σ : Cardinal.{u}}

/-- Reconstruct a closed trace using one dense subfamily member. -/
theorem CutBook.dense_trace (b : CutBook X) (x : X) {P : Set (Set (Iio x))}
    (hd : DenseSubsets P (Order.cof (Iio x))) (hco : ℵ₀ ≤ Order.cof (Iio x)) (A : Set X)
    (hc : ∀ y < x, b.tag y A < x) :
    ∃ B ∈ P, (⋃ t ∈ B, b.read t.val) = A ∩ Iio x := by
  obtain ⟨T,hT,ht⟩ := Ordinal.exists_ord_cof_eq (Iio x)
  let e : T ≃o Point (Order.cof (Iio x)) :=
    OrderIso.ofRelIsoLT (Ordinal.type_eq.mp (ht.trans (type_toType _).symm)).some
  let f (i : Point (Order.cof (Iio x))) := (e.symm i).val
  let g (i : Point (Order.cof (Iio x))) : Iio x := ⟨b.tag (f i).val A,hc _ (f i).property⟩
  have hg : Function.Injective g := by
    intro i j h
    apply e.symm.injective
    exact Subtype.ext (Subtype.ext (b.unique (congrArg Subtype.val h)))
  obtain ⟨B,hB,hsub⟩ := hd.2 (range g) ((mk_range_eq _ hg).trans (mk_ord_toType _))
  refine ⟨B,hB,Subset.antisymm ?_ ?_⟩
  · intro z hz
    obtain ⟨t,ht,hz⟩ := mem_iUnion₂.mp hz
    obtain ⟨i,rfl⟩ := hsub ht
    rw [show (g i).val = b.tag (f i).val A from rfl,b.decode] at hz
    exact ⟨hz.1,(show z < _ from hz.2).trans (f i).property⟩
  · rintro z ⟨hz,hzx⟩
    obtain ⟨w,hw,hle⟩ := hT ⟨z,hzx⟩
    let i := e ⟨w,hw⟩
    have hb : ¬ B ⊆ g '' Iic i := by
      intro hh
      have hh' := (mk_le_mk_of_subset hh).trans mk_image_le
      letI := Cardinal.noMaxOrder hco
      obtain ⟨j,hj⟩ := exists_gt i
      exact ((hh'.trans (mk_le_mk_of_subset (Iic_subset_Iio.mpr hj))).trans_lt
        (initial_small j)).ne (hd.1 _ hB)
    obtain ⟨t,ht,hn⟩ := not_subset.mp hb
    obtain ⟨j,rfl⟩ := hsub ht
    have hij : i < j := lt_of_not_ge fun h => hn (mem_image_of_mem g h)
    have hwj : w < f j := by
      have h := e.symm.strictMono hij
      rw [show i = e ⟨w,hw⟩ from rfl,e.symm_apply_apply] at h
      exact h
    refine mem_iUnion₂.mpr ⟨_,ht,?_⟩
    rw [show (g j).val = b.tag (f j).val A from rfl,b.decode]
    exact ⟨hz,hle.trans_lt hwj⟩

variable [NoMaxOrder X]

theorem CutBook.plus_of_density (b : CutBook X) (hn : Order.cof X ≠ ℵ₀)
    (hi : SmallInitialSegments (alpha := X)) {D S : Set X} (hd : IsClub D)
    (hs : Stationary S)
    (hp : ∀ x ∈ S ∩ D, ℵ₀ ≤ Order.cof (Iio x) ∧
      ∃ P : Set (Set (Iio x)), #P ≤ #(Iio x) ∧ DenseSubsets P (Order.cof (Iio x))) :
    DiamondPlusOn S := by
  classical
  have pick (x : X) : ∃ d : X → Set X, (∀ i, d i ⊆ Iio x) ∧
      (x ∈ S ∩ D → ∀ A : Set X, (∀ y < x, b.tag y A < x) →
        ∃ i < x, d i = A ∩ Iio x) := by
    by_cases h : x ∈ S ∩ D
    · obtain ⟨hc,P,⟨e⟩,he⟩ := hp x h
      let d (i : X) := {z | z < x ∧ ∃ B : P, (e B).val = i ∧ z ∈ ⋃ t ∈ B.val, b.read t.val}
      refine ⟨d,fun _ _ h => h.1,fun _ A hA => ?_⟩
      obtain ⟨B,hB,hb⟩ := b.dense_trace x he hc A hA
      refine ⟨_,(e ⟨B,hB⟩).property,?_⟩
      ext z
      constructor
      · rintro ⟨_,W,hw,hz⟩
        have : W = ⟨B,hB⟩ := e.injective (Subtype.ext hw)
        subst W
        exact hb.subset hz
      · intro hz
        exact ⟨hz.2,⟨B,hB⟩,rfl,hb.symm.subset hz⟩
    exact ⟨fun _ => ∅,fun _ => empty_subset _,fun h' => (h h').elim⟩
  choose d hd' hg using pick
  refine ⟨hs,d,hd',fun A => ?_⟩
  obtain ⟨C,hC,hsub,hc⟩ := b.closed_club hn hi hd A
  refine ⟨C,hC,fun x hx => ?_⟩
  have hx' := hg x ⟨hx.1,hsub hx.2⟩
  exact ⟨hx' A (fun y hy => (hc _ hx.2 y hy).1),hx' C (fun y hy => (hc _ hx.2 y hy).2)⟩

/-- One diamond-plus sequence works on the whole interval of cofinalities. -/
theorem revised_diamond_plus (hm : μ.IsStrongLimit) (hu : ℵ₀ < μ) (hl : μ ≤ L)
    (hg : 2 ^ L = Order.succ L) :
    ∃ σ < μ, ℵ₀ < σ ∧ DiamondPlusOn
      {x : Point (Order.succ L) | σ ≤ Order.cof (Iio x) ∧ Order.cof (Iio x) < μ} := by
  have hk := isRegular_succ (hu.le.trans hl)
  have hr := hu.trans_le (hl.trans (Order.le_succ L))
  letI := Cardinal.noMaxOrder hr.le
  obtain ⟨σ,hσ,hs,h⟩ := revised_density (X := Point L) hm hu
    (hl.trans_eq (mk_ord_toType _).symm)
  obtain ⟨b⟩ := cutBook_of_gch (hu.le.trans hl) hg
  obtain ⟨t,ht⟩ := large_segments L
  refine ⟨σ,hσ,hs,b.plus_of_density
    (cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hk hr)
    (smallInitialSegments_ord_toType_of_isRegular hk) (PcfProject.isClub_Ici t) ?_ ?_⟩
  · have hlt := hm.isSuccLimit.succ_lt hσ
    refine (cofinalityPoints_stationary (isRegular_succ hs.le) hk
      (hlt.trans_le (hl.trans (Order.le_succ _)))).mono ?_
    intro x hx
    exact ⟨(Order.le_succ _).trans_eq hx.2.symm,hx.2.trans_lt hlt⟩
  · rintro x ⟨⟨hxs,hxm⟩,hx⟩
    have he : #(Iio x) = #(Point L) := (ht x hx).trans (mk_ord_toType _).symm
    obtain ⟨P,hp,hd⟩ := h _ (hxs.trans_eq (Order.cof_ord_cof _).symm) hxm
    obtain ⟨e⟩ := he.le
    obtain ⟨Q,hQ,hq⟩ := hd.transfer e
    exact ⟨hs.le.trans hxs,Q,(hQ.trans_eq hp).trans_eq he.symm,hq⟩

theorem revised_diamond_all (hm : μ.IsStrongLimit) (hu : ℵ₀ < μ) (hl : μ ≤ L)
    (hg : 2 ^ L = Order.succ L) :
    ∃ σ < μ, ℵ₀ < σ ∧ ∀ S : Set (Point (Order.succ L)), Stationary S →
      (∀ x ∈ S, σ ≤ Order.cof (Iio x) ∧ Order.cof (Iio x) < μ) → DiamondOn S := by
  have hk := isRegular_succ (hu.le.trans hl)
  have hr := hu.trans_le (hl.trans (Order.le_succ L))
  letI := Cardinal.noMaxOrder hr.le
  letI : Infinite (Point (Order.succ L)) := aleph0_le_mk_iff.mp (hr.le.trans_eq (mk_ord_toType _).symm)
  obtain ⟨σ,hσ,hs,h⟩ := revised_diamond_plus hm hu hl hg
  refine ⟨σ,hσ,hs,fun S hS hx => h.star.diamond
    (cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hk hr)
    (fun x => ?_) hS (fun _ h => hx _ h)⟩
  simpa using smallInitialSegments_ord_toType_of_isRegular hk x

theorem diamond_gch {S : Set (Point (Order.succ L))} (hl : ℵ₀ ≤ L) (h : DiamondOn S) :
    2 ^ L = Order.succ L := by
  letI := Cardinal.noMaxOrder (hl.trans (Order.le_succ _))
  obtain ⟨t,ht⟩ := large_segments L
  have hp := (power_le_power_left (by simp : (2 : Cardinal.{u}) ≠ 0)
    ((ht t le_rfl).symm.trans_le (mk_le_mk_of_subset Iio_subset_Iic_self))).trans (h.power_bound t)
  rw [mk_ord_toType] at hp
  exact le_antisymm hp (Order.succ_le_iff.mpr (cantor _))

theorem revised_diamond_iff (hm : μ.IsStrongLimit) (hu : ℵ₀ < μ) (hl : μ ≤ L) :
    DiamondOn (univ : Set (Point (Order.succ L))) ↔ 2 ^ L = Order.succ L := by
  refine ⟨diamond_gch (hu.le.trans hl),fun hg => ?_⟩
  obtain ⟨σ,hσ,hs,h⟩ := revised_diamond_all hm hu hl hg
  have hlt := hm.isSuccLimit.succ_lt hσ
  have hS := cofinalityPoints_stationary (isRegular_succ hs.le) (isRegular_succ (hu.le.trans hl))
    (hlt.trans_le (hl.trans (Order.le_succ _)))
  obtain ⟨d,hd,he⟩ := h _ hS (fun _ hx => ⟨(Order.le_succ _).trans_eq hx.2.symm,
    hx.2.trans_lt hlt⟩)
  exact ⟨d,hd,fun A => (he A).mono fun _ hx => ⟨mem_univ _,hx.2⟩⟩

/-- Abraham–Magidor, Theorem 8.21. -/
theorem diamond_iff_gch_above_beth_omega (hl : ℶ_ ω ≤ L) :
    DiamondOn (univ : Set (Point (Order.succ L))) ↔ 2 ^ L = Order.succ L := by
  refine revised_diamond_iff (isStrongLimit_beth.mpr isSuccLimit_omega0.isSuccPrelimit) ?_ hl
  exact beth_zero.symm.trans_lt (beth_strictMono omega0_pos)

end InfinitaryCombinatorics.PCF
