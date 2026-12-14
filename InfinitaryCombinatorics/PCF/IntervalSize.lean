import InfinitaryCombinatorics.PCF.LadderBounds
import InfinitaryCombinatorics.PCF.RegularInterval

/-!
# The size of the spectrum of a progressive interval

Abraham–Magidor, Cardinal Arithmetic, Theorem 7.1. We first bound
the labels, then count them using an actual maximum. The latter
step is needed for strict inequality, even for regular bounds.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {τ κ : Cardinal.{u}} {ξ : Ordinal.{u}}

/-- The obstruction applies starting at any coordinate. The aleph
index need not be fixed in advance as the index of the supremum. -/
theorem RegularInterval.label_lt (ha : RegularInterval a) (hk : ℵ₀ ≤ κ)
    (hi : #I ≤ κ) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, κ < a i)
    (i : I) (hx : a i ≤ ℵ_ ξ) (hτ : Possible a τ) :
    τ < ℵ_ (ξ + (Order.succ (Order.succ (Order.succ (Order.succ κ)))).ord) := by
  let σ := Order.succ (Order.succ (Order.succ κ))
  let L := ℵ_ (ξ + (Order.succ σ).ord)
  have hs : ℵ₀ ≤ σ := hk.trans ((Order.le_succ κ).trans
    ((Order.le_succ _).trans (Order.le_succ _)))
  have hreg := isRegular_succ hs
  have hm := isSuccLimit_ord hreg.aleph0_le
  have hδ := Ordinal.isSuccLimit_add ξ hm
  have hL : Order.IsSuccLimit L := isNormal_aleph.map_isSuccLimit hδ
  have cof : L.ord.cof = Order.succ σ := by
    rw [show L = _ from rfl,ord_aleph,Ordinal.cof_omega hδ,
      Ordinal.cof_add _ hm.ne_zero,hreg.cof_ord]
  have ht : σ < L.ord.cof := (Order.lt_succ _).trans_eq cof.symm
  have hx' : ℵ_ ξ < L := aleph_lt_aleph.mpr (lt_add_of_pos_right _ hm.pos)
  have hs' := ht.trans_le ((Ordinal.cof_le_card L.ord).trans_eq (card_ord L))
  obtain ⟨γ,hγ,hg,hnot⟩ := spectrum_successor_gap hk hi hr hp hL ht
    (le_max_left _ _) (max_lt hs' hx')
  by_contra! hn
  have hg' := (le_max_right _ _).trans hγ
  exact hnot (ha.no_holes hr (fun j => hi.trans_lt (hp j)) (possible_coordinate a hr i) hτ
    (isRegular_succ ((aleph0_le_aleph _).trans hg')) (Order.lt_succ_of_le (hx.trans hg')).le
    ((hL.succ_lt hg).le.trans hn))

/-- On finite index sets no strict accumulation point is possible,
so the spectrum is exactly the set of coordinates. -/
theorem spectrum_eq_range_of_finite (hi : #I < ℵ₀) (hr : ∀ i, (a i).IsRegular) :
    {ν | Possible a ν} = range a := by
  ext ν
  constructor
  · intro h
    rcases ((completePossible_aleph0_iff hr).mpr h).coordinate_or_limit hr
      (fun i => hi.trans_le (hr i).aleph0_le) with h | ⟨μ,hμ,h⟩
    · exact h
    · exact (hi.not_ge ((isRegular_cof (isSuccLimit_ord h.1.aleph0_le)).aleph0_le.trans
        hμ.cof_le)).elim
  · rintro ⟨i,rfl⟩
    exact possible_coordinate a hr i

/-- The size bound with the spectrum itself, rather than an arbitrarily
chosen listing. The lift accounts for the universe of the factors. -/
theorem RegularInterval.spectrum_size_lt (ha : RegularInterval a)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    #{ν // Possible a ν} < lift.{u+1} (Order.succ (Order.succ (Order.succ (Order.succ #I)))) := by
  classical
  let θ := Order.succ (Order.succ (Order.succ (Order.succ #I)))
  rcases lt_or_ge #I ℵ₀ with hi | hi
  · have h (x : {ν // Possible a ν}) : ∃ i, a i = x.val := by
      exact (show x.val ∈ range a from (spectrum_eq_range_of_finite hi hr) ▸ x.property)
    choose f hf using h
    have hinj : Function.Injective f := fun x y he =>
      Subtype.ext ((hf x).symm.trans ((congrArg a he).trans (hf y)))
    have hs := lift_mk_le_lift_mk_of_injective hinj
    have ht : #I < θ := (Order.lt_succ #I).trans_le ((Order.le_succ _).trans
      ((Order.le_succ _).trans (Order.le_succ _)))
    exact (show #{ν // Possible a ν} ≤ lift.{u+1} #I from by
      rwa [← Cardinal.lift_umax.{u+1,u},Cardinal.lift_id] at hs).trans_lt
      (lift_lt.mpr ht)
  letI : Infinite I := aleph0_le_mk_iff.mp hi
  obtain ⟨_,⟨i,rfl⟩,hmin⟩ := Cardinal.lt_wf.has_min (range a) (range_nonempty a)
  obtain ⟨ξ,hξ⟩ := mem_range_aleph_iff.mpr (hr i).aleph0_le
  have idx (x : {ν // Possible a ν}) : ∃ o < θ.ord, ℵ_ (ξ + o) = x.val := by
    obtain ⟨j,hj⟩ := x.property.lower hr
    have hx : ℵ_ ξ ≤ x.val := hξ.le.trans
      ((le_of_not_gt (hmin _ (mem_range_self j))).trans hj)
    obtain ⟨η,hη⟩ := mem_range_aleph_iff.mpr x.property.1.aleph0_le
    have hle := aleph_le_aleph.mp (hx.trans_eq hη.symm)
    have he := Ordinal.add_sub_cancel_of_le hle
    refine ⟨η - ξ,?_,by rw [he,hη]⟩
    apply (add_lt_add_iff_left ξ).mp
    rw [he]
    exact aleph_lt_aleph.mp (hη.trans_lt (ha.label_lt hi le_rfl hr hp i hξ.ge x.property))
  choose f hf hg using idx
  let m : {ν // Possible a ν} := ⟨_,(pointwise_maximum hr hp).1⟩
  have bound (x) : f x ≤ f m := by
    apply (add_le_add_iff_left ξ).mp
    apply aleph_le_aleph.mp
    rw [hg,hg]
    exact x.property.le_pointwise
  let g (x) : (Order.succ (f m)).ToType :=
    Ordinal.ToType.mk ⟨f x,Order.lt_succ_of_le (bound x)⟩
  have hinj : Function.Injective g := by
    intro x y he
    have he' : f x = f y := congrArg Subtype.val (Ordinal.ToType.mk.injective he)
    exact Subtype.ext ((hg x).symm.trans (by rw [he',hg]))
  have hs : #{ν // Possible a ν} ≤ lift.{u+1} #(Order.succ (f m)).ToType := by
    have h := lift_mk_le_lift_mk_of_injective hinj
    rwa [← Cardinal.lift_umax.{u+1,u},Cardinal.lift_id] at h
  apply hs.trans_lt
  rw [lift_lt,mk_toType,← lt_ord]
  have ht : ℵ₀ ≤ θ := hi.trans ((Order.le_succ _).trans ((Order.le_succ _).trans
    ((Order.le_succ _).trans (Order.le_succ _))))
  exact (isSuccLimit_ord ht).succ_lt (hf m)

/-- The range-size formulation counts each label only once, even if
there are many copies of it in the progressive product. -/
theorem RegularInterval.spectrum_size_lt_range (ha : RegularInterval a)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    #{ν // Possible a ν} <
      Order.succ (Order.succ (Order.succ (Order.succ #(range a)))) := by
  have hs : SurjOn a univ (range a) := by rw [SurjOn,image_univ]
  obtain ⟨S,_,hinj,hS⟩ := hs.exists_subset_injOn_image_eq
  let b (x : S) := a x.val
  have hb : range b = range a := by
    change range (a ∘ (Subtype.val : S → I)) = range a
    rw [range_comp,Subtype.range_val,hS]
  have hbi : Function.Injective b := fun x y h => Subtype.ext (hinj x.property y.property h)
  have hc := mk_range_eq_of_injective hbi
  rw [← Cardinal.lift_umax.{u+1,u},Cardinal.lift_id,hb] at hc
  have hbr (x) : (b x).IsRegular := hr x.val
  have hbp (x) : #S < b x := (mk_set_le _).trans_lt (hp _)
  have hba : RegularInterval b := fun x y ν hn hx hy =>
    hb.symm ▸ ha x.val y.val ν hn hx hy
  have sub (ν) (h : Possible a ν) : Possible b ν := by
    apply possible_of_possible hbr (fun x => hp x.val) _ h
    intro i
    obtain ⟨x,hx⟩ := show a i ∈ range b from hb.symm ▸ mem_range_self i
    exact hx ▸ possible_coordinate b hbr x
  have h := hba.spectrum_size_lt hbr hbp
  simp only [lift_succ,← hc] at h
  exact (mk_le_of_injective (f := fun x : {ν // Possible a ν} =>
    (⟨x.val,sub _ x.property⟩ : {ν // Possible b ν}))
      (fun _ _ he => Subtype.ext (congrArg (Subtype.val : {ν // Possible b ν} → _) he))).trans_lt h

end InfinitaryCombinatorics.PCF
