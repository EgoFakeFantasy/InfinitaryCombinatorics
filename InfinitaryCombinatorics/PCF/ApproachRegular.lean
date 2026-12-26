import InfinitaryCombinatorics.PCF.ApproachableStationary
import InfinitaryCombinatorics.PCF.CoherentSegments
import InfinitaryCombinatorics.Principles.Approachability

/-!
# Small cofinalities at the successor of a regular cardinal

Thin a coherent row using a cofinal set of its order type, chosen once
for that type. The rule can be applied to a proper prefix without knowing
the whole row: only the parameter for its original type is needed.
This covers the boundary case of Shelah, Sh:420, Conclusion 1.7.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set Ordinal
universe u
variable {X Y : Type u} [LinearOrder X] [WellFoundedLT X]
  [LinearOrder Y] [WellFoundedLT Y] {χ μ κ : Cardinal.{u}}

/-- Keep those entries of a row whose positions occur in a prescribed
pattern. The pattern may have order type larger than a given row. -/
def rowTrace (S : Set X) (P : Set Y) : Set X :=
  {x | x ∈ S ∧ ∃ y ∈ P, typein (α := Y) (· < ·) y = typeLT (S ∩ Iio x : Set X)}

theorem rowTrace_cut (S : Set X) (P : Set Y) (z : X) :
    rowTrace (S ∩ Iio z) P = rowTrace S P ∩ Iio z := by
  ext x
  by_cases h : x < z
  · have eq : S ∩ Iio z ∩ Iio x = S ∩ Iio x :=
      Set.ext fun y => ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,lt_trans e.2 h⟩,e.2⟩⟩
    have he := (OrderIso.setCongr _ _ eq).toRelIsoLT.ordinalType_congr
    simp only [rowTrace,Set.mem_setOf_eq,mem_inter_iff,mem_Iio,h,and_true,he]
  simp [rowTrace,h]

theorem rowTrace_mem {S : Set X} {P : Set Y} (e : S ≃o Y) (x : S) :
    x.val ∈ rowTrace S P ↔ e x ∈ P := by
  let f : (S ∩ Iio x.val : Set X) → Iio x := fun t => ⟨⟨t.val,t.property.1⟩,t.property.2⟩
  have hs : StrictMono f := fun _ _ h => h
  have he : Function.Surjective f := fun t =>
    ⟨⟨t.val.val,t.val.property,t.property⟩,rfl⟩
  have hpos : typein (α := Y) (· < ·) (e x) = typeLT (S ∩ Iio x.val : Set X) :=
    (typein_apply e.toRelIsoLT.toInitialSeg x).trans
      ((hs.orderIsoOfSurjective _ he).toRelIsoLT.ordinalType_congr.symm)
  constructor
  · rintro ⟨_,y,hy,h⟩
    exact typein_injective (α := Y) (· < ·) (h.trans hpos.symm) ▸ hy
  exact fun h => ⟨x.property,e x,h,hpos⟩

/-- An order-type pattern can thin a cofinal row to minimal order type. -/
theorem rowTrace_cofinal {S : Set X} {z : X} {P : Set Y} (e : S ≃o Y)
    (hs : S ⊆ Iio z) (hc : ∀ x < z, ∃ y ∈ S, x ≤ y) (hl : ℵ₀ ≤ Order.cof (Iio z))
    (hp : IsCofinal P) (ho : typeLT P = (Order.cof Y).ord) :
    z ∈ PcfProject.StrictLimitPoints (rowTrace S P) ∧
      typeLT (rowTrace S P) = (Order.cof (Iio z)).ord := by
  let g : S → Iio z := fun y => ⟨y.val,hs y.property⟩
  have hgc : IsCofinal (range g) := by
    intro x
    obtain ⟨y,hy,h⟩ := hc _ x.property
    exact ⟨_,mem_range_self (⟨y,hy⟩ : S),h⟩
  have heq := e.cof_congr.symm.trans (Order.cof_congr_of_strictMono
    (show StrictMono g from fun _ _ h => h) hgc)
  constructor
  · constructor
    · by_contra! h
      have ht : IsEmpty (Iio z) := ⟨fun x => (h x.val).not_gt x.property⟩
      exact (aleph0_pos.trans_le hl).ne' (Order.cof_eq_zero_iff.mpr ht)
    intro x hx
    have h' : ∃ t < z, x < t := by
      by_contra! h
      have h1 : Order.cof (Iio z) = 1 :=
        Order.cof_eq_one_iff.mpr ⟨⟨x,hx⟩,fun y => h y.val y.property⟩
      exact hl.not_gt (h1.trans_lt one_lt_aleph0)
    obtain ⟨t,ht,hxt⟩ := h'
    obtain ⟨y,hy,hxy⟩ := hc t ht
    obtain ⟨v,hv,hle⟩ := hp (e ⟨y,hy⟩)
    refine ⟨_,(rowTrace_mem e (e.symm v)).mpr (by simpa using hv),
      (hxt.trans_le hxy).trans_le ?_,hs (e.symm v).property⟩
    exact e.le_symm_apply.mpr hle
  let p : P → rowTrace S P := fun t =>
    ⟨_,(rowTrace_mem e (e.symm t.val)).mpr (by simp)⟩
  have hm : StrictMono p := fun _ _ h => e.symm.strictMono h
  have hsu : Function.Surjective p := by
    intro t
    let x : S := ⟨t.val,t.property.1⟩
    refine ⟨⟨e x,(rowTrace_mem e x).mp t.property⟩,Subtype.ext ?_⟩
    change (e.symm (e x)).val = x.val
    rw [e.symm_apply_apply]
  exact (hm.orderIsoOfSurjective _ hsu).toRelIsoLT.ordinalType_congr.symm.trans
    (ho.trans (congrArg Cardinal.ord heq))

/-- Package μ many names at each level into one list on μ⁺. On a club
of limits every name at an earlier level has an earlier code. -/
theorem early_rows (hm : ℵ₀ ≤ μ) {J : Type u} (hj : #J ≤ μ)
    (P : Point (Order.succ μ) → J → Set (Point (Order.succ μ)))
    (hp : ∀ x j, #(P x j) < μ) :
    ∃ A : Point (Order.succ μ) → Set (Point (Order.succ μ)), (∀ t, #(A t) < μ) ∧
      ∃ D, IsClub D ∧ ∀ z ∈ D, ∀ y < z, ∀ j, ∃ t < z, A t = P y j := by
  classical
  have hr := isRegular_succ hm
  have hl := Order.lt_succ μ
  have hb : #(Point (Order.succ μ) × J) ≤ #(Point (Order.succ μ)) := by
    simp only [mk_prod,Cardinal.lift_id,Point,mk_ord_toType]
    exact mul_le_of_le hr.aleph0_le le_rfl (hj.trans hl.le)
  obtain ⟨e⟩ : Nonempty ((Point (Order.succ μ) × J) ↪ Point (Order.succ μ)) := hb
  let A := Function.extend e (fun q => P q.1 q.2) (fun _ => ∅)
  have he (q) : A (e q) = P q.1 q.2 := e.injective.extend_apply _ _ _
  choose b hb' using fun y => strict_bound hr (hj.trans_lt hl) (fun j => e (y,j))
  have hd := PcfProject.diagonalClubHypothesis_of_small_initial_segments
    (PcfProject.cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hr (hm.trans_lt hl))
    (PcfProject.smallInitialSegments_ord_toType_of_isRegular hr)
    (fun x => Ici (b x)) (fun _ => PcfProject.isClub_Ici _)
  refine ⟨A,fun t => ?_,_,hd,fun z hz y hy j => ⟨_,(hb' y j).trans_le (hz y hy),he (y,j)⟩⟩
  by_cases h : ∃ q, e q = t
  · obtain ⟨q,rfl⟩ := h
    rw [he]
    exact hp _ _
  have ht : A t = ∅ := by simp [A,h]
  rw [ht,mk_eq_zero]
  exact aleph0_pos.trans_le hm

/-- A single list approaches, on one club, every point of infinite
cofinality strictly below the uncountable regular predecessor. -/
theorem approachable_below_regular (hm : μ.IsRegular) (hu : ℵ₀ < μ) :
    ∃ A : Point (Order.succ μ) → Set (Point (Order.succ μ)), (∀ x, #(A x) < μ) ∧
      ∃ D, IsClub D ∧ ∀ z ∈ D, ℵ₀ ≤ Order.cof (Iio z) → Order.cof (Iio z) < μ →
        Approachable A z := by
  classical
  letI := point_nonempty hm
  obtain ⟨B,hB,_,h⟩ := coherent_segments hm hu
  choose P hp ho using fun t : Point μ => Ordinal.exists_ord_cof_eq (Iio t)
  have hj : #(Point μ × Point μ) ≤ μ := by
    simp only [mk_prod,Cardinal.lift_id,Point,mk_ord_toType,mul_eq_self hm.aleph0_le,le_refl]
  obtain ⟨A,hA,D,hD,he⟩ := early_rows hm.aleph0_le hj
    (fun y j => rowTrace (B y j.1) (P j.2))
    (fun y j => (mk_le_mk_of_subset (show rowTrace (B y j.1) (P j.2) ⊆ B y j.1 from
      fun _ hx => hx.1)).trans_lt (hB y j.1).2)
  refine ⟨A,hA,D,hD,fun z hz hl hc => ?_⟩
  obtain ⟨C,hC,h'⟩ := h z hc
  obtain ⟨i,hi⟩ := PcfProject.isClub_nonempty hC
  let S := B z i
  have ht : typeLT S < typeLT (Point μ) := by
    rw [Ordinal.type_toType,Cardinal.lt_ord,Ordinal.card_type]
    exact (hB z i).2
  obtain ⟨t,ht⟩ := Ordinal.typein_surj _ ht
  let d : S ≃o Iio t := OrderIso.ofRelIsoLT (Ordinal.type_eq.mp ht.symm).some
  obtain ⟨hlim,hord⟩ := rowTrace_cofinal d (hB z i).1 (h' i hi).1 hl (hp t) (ho t)
  refine ⟨rowTrace S (P t),fun _ hx => (hB z i).1 hx.1,hlim,hord,fun x hx => ?_⟩
  obtain ⟨y,⟨hy,hxy⟩,hmin⟩ := wellFounded_lt.has_min {y | y ∈ S ∧ x ≤ y}
    ((h' i hi).1 x hx)
  obtain ⟨r,hr,heq⟩ := he z hz y ((hB z i).1 hy) (i,t)
  have hrow : B y i = S ∩ Iio y := (h' i hi).2 y hy
  refine ⟨r,hr,heq.trans ?_⟩
  dsimp only
  rw [hrow,rowTrace_cut]
  exact Set.ext fun a => ⟨fun ha => ⟨ha.1,lt_of_not_ge fun h =>
    hmin a ⟨ha.1.1,h⟩ ha.2⟩, fun ha => ⟨ha.1,(mem_Iio.mp ha.2).trans_le hxy⟩⟩

/-- Shelah, Sh:420, Conclusion 1.7. For regular χ, κ with χ⁺ < κ, a
stationary subset of the points of cofinality χ is approachable with
respect to a single list. Its entries can all be taken of size < χ. -/
theorem stationary_approachable (hc : χ.IsRegular) (hk : κ.IsRegular)
    (hl : Order.succ χ < κ) :
    ∃ A : Point κ → Set (Point κ), (∀ x, #(A x) < χ) ∧
      Stationary {z | Order.cof (Iio z) = χ ∧ Approachable A z} := by
  classical
  have hs := isRegular_succ hc.aleph0_le
  rcases (Order.succ_le_of_lt hl).eq_or_lt with h | h
  · subst κ
    obtain ⟨A,_,D,hD,ha⟩ := approachable_below_regular hs (hc.aleph0_le.trans_lt (Order.lt_succ _))
    let B (x) := if #(A x) < χ then A x else ∅
    refine ⟨B,fun x => ?_,fun E he => ?_⟩
    · by_cases hx : #(A x) < χ
      · simp [B,hx]
      simp [B,hx,aleph0_pos.trans_le hc.aleph0_le]
    have hn := PcfProject.cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hk
      (hs.aleph0_le.trans_lt hl)
    obtain ⟨z,hz,hlim⟩ := club_cof_point hc hk ((Order.lt_succ _).trans hl) (hD.inter hn he)
    obtain ⟨hd',he'⟩ := PcfProject.strictLimitPoints_subset_of_dirSupClosed
      (hD.inter hn he).dirSupClosed hlim
    obtain ⟨S,hS,hm,ho,hr⟩ := ha z hd' (hc.aleph0_le.trans_eq hz.symm)
      (hz.trans_lt (Order.lt_succ _))
    refine ⟨z,⟨hz,S,hS,hm,ho,fun y hy => ?_⟩,he'⟩
    obtain ⟨t,ht,heq⟩ := hr y hy
    have hsmall : #(A t) < χ := by
      rw [heq]
      exact short_cut hm (ho.trans (congrArg Cardinal.ord hz)).le hy
    exact ⟨t,ht,(if_pos hsmall).trans heq⟩
  exact stationary_approachable_large_gap hc hs (isRegular_succ hs.aleph0_le) hk
    (Order.lt_succ _) (Order.lt_succ _) h

/-- Conclusion 1.7 in the existing ideal interface, with an explicitly
stationary witness, not just boundedly many approachable points. -/
theorem stationary_subset_approachability (hc : χ.IsRegular) (hk : κ.IsRegular)
    (hl : Order.succ χ < κ) :
    ∃ S : Set (Point κ), Stationary S ∧ ApproachabilitySmall S ∧
      ∀ z ∈ S, Order.cof (Iio z) = χ := by
  obtain ⟨A,hA,h⟩ := stationary_approachable hc hk hl
  have hcf : Order.cof (Point κ) = κ := (Ordinal.cof_toType _).trans hk.cof_ord
  exact ⟨_,h,⟨A,fun x => BddAbove.of_not_isCofinal fun hco =>
    ((hA x).trans ((Order.lt_succ χ).trans hl)).not_ge (hcf.ge.trans (Order.cof_le hco)),
    univ,IsClub.univ,fun _ _ hx => hx.2⟩,fun _ hx => hx.1⟩

/-- At a regular successor the *whole* lower infinite cofinality band
is small in the approachability ideal. -/
theorem approachabilitySmall_below_regular (hm : μ.IsRegular) (hu : ℵ₀ < μ) :
    ApproachabilitySmall {z : Point (Order.succ μ) |
      ℵ₀ ≤ Order.cof (Iio z) ∧ Order.cof (Iio z) < μ} := by
  obtain ⟨A,hA,D,hd,h⟩ := approachable_below_regular hm hu
  have hcf : Order.cof (Point (Order.succ μ)) = Order.succ μ :=
    (Ordinal.cof_toType _).trans (isRegular_succ hm.aleph0_le).cof_ord
  exact ⟨A,fun x => BddAbove.of_not_isCofinal fun hco =>
    ((hA x).trans (Order.lt_succ μ)).not_ge (hcf.ge.trans (Order.cof_le hco)),
    D,hd,fun z hz hx => h z hz hx.1 hx.2⟩

end InfinitaryCombinatorics.PCF
