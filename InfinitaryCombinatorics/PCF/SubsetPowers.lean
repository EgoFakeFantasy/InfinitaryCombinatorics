import InfinitaryCombinatorics.PCF.SmallIntervalCover
import InfinitaryCombinatorics.PCF.StrictCovPP

/-!
# Cardinal powers from inclusion cofinalities

Abraham–Magidor, *Cardinal Arithmetic*, (I.37) and the calculation
following Theorem 5.11. Keep the cardinality, cofinality and exact
order distinct, in particular when the power of two is large.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {X I : Type u} {a : I → Cardinal.{u}} {κ θ M : Cardinal.{u}}

/-- Code functions by graphs and sets by enumerations. -/
theorem fixedSets_card (hk : ℵ₀ ≤ κ) (hx : κ ≤ #X) :
    #(FixedSets X κ) = #X ^ κ := by
  classical
  have he (s : FixedSets X κ) : Nonempty (Point κ ≃ s.val) :=
    Cardinal.eq.mp ((mk_ord_toType _).trans s.property.symm)
  let r (s : FixedSets X κ) (i : Point κ) : X := (Classical.choice (he s) i).val
  have hr (s : FixedSets X κ) : range (r s) = s.val := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact (Classical.choice (he s) i).property
    intro h
    obtain ⟨i,hi⟩ := (Classical.choice (he s)).surjective ⟨x,h⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  have hi : Function.Injective r := fun s t h =>
    Subtype.ext ((hr s).symm.trans ((congrArg range h).trans (hr t)))
  have hmul : #(X × Point κ) = #X := by
    rw [mk_prod,lift_id,lift_id,Point,mk_ord_toType,mul_eq_left
      (hk.trans hx) hx (aleph0_pos.trans_le hk).ne']
  obtain ⟨e⟩ := Cardinal.eq.mp hmul
  let g (f : Point κ → X) (i : Point κ) := e (f i,i)
  have hg (f) : Function.Injective (g f) := fun i j h =>
    congrArg Prod.snd (e.injective h)
  let G (f : Point κ → X) : FixedSets X κ :=
    ⟨range (g f),(mk_range_eq _ (hg f)).trans (mk_ord_toType _)⟩
  have hG : Function.Injective G := by
    intro f f' heq
    have h : range (g f) = range (g f') := congrArg Subtype.val heq
    funext i
    obtain ⟨j,hj⟩ := (show g f i ∈ range (g f') by rw [← h]; exact mem_range_self _)
    obtain rfl : j = i := congrArg Prod.snd (e.injective hj)
    exact (congrArg Prod.fst (e.injective hj)).symm
  exact ((mk_le_of_injective hi).antisymm (mk_le_of_injective hG)).trans
    ((power_def X (Point κ)).symm.trans (congrArg (#X ^ ·) (mk_ord_toType _)))

/-- Inclusion cofinality times the internal power set, without needing
strict inequality between κ and |X|. -/
theorem fixedSets_card_mul (hk : ℵ₀ ≤ κ) (hx : κ ≤ #X) :
    #(FixedSets X κ) = Order.cof (FixedSets X κ) * 2 ^ κ := by
  classical
  obtain ⟨P,hP,hp⟩ := Order.exists_cof_eq (FixedSets X κ)
  choose c hc he using hP
  let j (s : FixedSets X κ) : P := ⟨c s,hc s⟩
  let e (t : P) := Classical.choice (Cardinal.eq.mp
    (t.val.property.trans (mk_ord_toType _).symm) : Nonempty (t.val.val ≃ Point κ))
  let g (s : FixedSets X κ) : P × Set (Point κ) :=
    (j s,e (j s) '' (Subtype.val ⁻¹' s.val))
  have recovers (s : FixedSets X κ) : s.val =
      Subtype.val '' ((e (g s).1) ⁻¹' (g s).2) := by
    change s.val = Subtype.val '' ((e (j s)) ⁻¹' (e (j s) '' (Subtype.val ⁻¹' s.val)))
    rw [preimage_image_eq _ (e _).injective]
    ext x
    exact ⟨fun h => ⟨⟨x,he s h⟩,h,rfl⟩,by rintro ⟨y,hy,rfl⟩; exact hy⟩
  have hg : Function.Injective g := by
    intro s t h
    apply Subtype.ext
    rw [recovers s,h,← recovers t]
  have hprod := mk_le_of_injective hg
  rw [mk_prod,lift_id,lift_id,hp,mk_set,Point,mk_ord_toType] at hprod
  refine le_antisymm hprod ?_
  rw [fixedSets_card hk hx]
  have hx' : 2 ≤ #X := two_le_iff_one_lt.mpr (one_lt_aleph0.trans_le (hk.trans hx))
  have h2 : 2 ^ κ ≤ #X ^ κ := power_le_power_right hx'
  have hl := (Order.cof_le_cardinalMk (FixedSets X κ)).trans_eq (fixedSets_card hk hx)
  exact (mul_le_mul' hl h2).trans_eq (mul_eq_self (hk.trans ((cantor κ).le.trans h2)))

theorem fixedSets_cof_base (hk : ℵ₀ ≤ κ) (hx : κ < #X) :
    #X ≤ Order.cof (FixedSets X κ) := by
  rw [fixedSets_cof hk hx.le]
  exact CoverBound.base (covSize_spec le_rfl one_lt_two).1 hk hx
    (one_lt_aleph0.le.trans hk)

/-- König's strict lower bound at and above the cofinality of |X|.
Unlike the elementary power inequality this still detects the jump
when 2^κ ≥ |X|. -/
theorem fixedSets_cof_jump (hk : ℵ₀ ≤ κ) (hx : κ < #X) (hc : (#X).ord.cof ≤ κ) :
    #X < Order.cof (FixedSets X κ) := by
  rw [fixedSets_cof hk hx.le]
  have hs : (#X).IsSingular := ⟨hk.trans hx.le,(hc.trans_lt hx).ne⟩
  have hlo : 2 ≤ (#X).ord.cof := two_le_iff_one_lt.mpr
    (one_lt_aleph0.trans_le (isRegular_cof (isSuccLimit_ord hs.1)).aleph0_le)
  have h := strictCoverBound_succ_iff.mpr
    (show CoverBound X κ κ 2 (covSize X κ κ 2) from (covSize_spec le_rfl one_lt_two).1)
  exact Order.succ_le_iff.mp ((ppGammaStrict_lower hs hlo (Order.lt_succ_iff.mpr hc)).trans
    (h.pp_le (Order.succ_le_iff.mpr hx) le_rfl))

theorem power_eq_cof_max (hk : ℵ₀ ≤ κ) (hx : κ < #X) :
    #X ^ κ = max (Order.cof (FixedSets X κ)) (2 ^ κ) :=
  (fixedSets_card hk hx.le).symm.trans ((fixedSets_card_mul hk hx.le).trans
    (mul_eq_max (hk.trans (hx.le.trans (fixedSets_cof_base hk hx)))
      (hk.trans (cantor κ).le)))

theorem fixedSets_cof_eq_power (hk : ℵ₀ ≤ κ) (hx : κ < #X) (hp : 2 ^ κ < #X) :
    Order.cof (FixedSets X κ) = #X ^ κ :=
  ((power_eq_cof_max hk hx).trans (max_eq_left (hp.le.trans
    (fixedSets_cof_base hk hx)))).symm

/-- On a singular strong limit the inclusion cofinality is the
full power set from cf μ all the way up to, but not including, μ. -/
theorem fixedSets_cof_strong_limit (hs : (#X).IsSingular) (hl : (#X).IsStrongLimit)
    (hc : (#X).ord.cof ≤ κ) (hk : κ < #X) :
    Order.cof (FixedSets X κ) = 2 ^ #X := by
  have hi := (isRegular_cof (isSuccLimit_ord hs.1)).aleph0_le.trans hc
  rw [fixedSets_cof_eq_power hi hk (hl.isStrongPrelimit hk)]
  exact le_antisymm ((power_le_power_left hs.pos.ne' hk.le).trans_eq (power_self_eq hs.1))
    ((singular_strong_limit_power hs hl).symm.trans_le (power_le_power_left hs.pos.ne' hc))

/-- Following Theorem 5.11: compute the ambient cardinal power from
the *pointwise* product cofinality, retaining the full 2^κ term. -/
theorem small_interval_power (hk : ℵ₀ ≤ κ) (hx : Order.succ κ < #X)
    (hr : ∀ i, (a i).IsRegular) (hi : #I ≤ κ) (ha : ∀ i, κ < a i)
    (hb : ∀ i, a i ≤ #X)
    (hall : ∀ ν, Order.succ κ ≤ ν → ν < #X → Order.succ ν ∈ range a) :
    #X ^ κ = max (Order.cof (Section a)) (2 ^ κ) := by
  have hl := (Order.lt_succ κ).trans hx
  rw [power_eq_cof_max hk hl,fixedSets_cof hk hl.le,
    small_interval_cover hk hx hr hi ha hb hall]

theorem interval_cof_le_index (hs : Order.succ κ < #X)
    (hb : ∀ i, a i < #X)
    (hall : ∀ ν, Order.succ κ ≤ ν → ν < #X → Order.succ ν ∈ range a) :
    (#X).ord.cof ≤ #I := by
  have hco : IsCofinal (range (fun i => (Ordinal.ToType.mk
      ⟨(a i).ord,ord_lt_ord.mpr (hb i)⟩ : Point #X))) := by
    intro x
    let ν := (Ordinal.ToType.mk.symm x).val.card
    obtain ⟨i,he⟩ := hall _ (le_max_left (Order.succ κ) ν)
      (max_lt hs (lt_ord.mp (Ordinal.ToType.mk.symm x).property))
    refine ⟨_,mem_range_self i,?_⟩
    apply (Ordinal.ToType.mk.symm.le_iff_le).mp
    rw [OrderIso.symm_apply_apply]
    exact (lt_ord.mpr ((le_max_right _ ν).trans_lt
      ((Order.lt_succ _).trans_eq he.symm))).le
  exact (Ordinal.cof_toType _).symm.trans_le ((Order.cof_le hco).trans mk_range_le)

theorem interval_cof_le (hs : Order.succ κ < #X)
    (hi : #I ≤ κ) (hb : ∀ i, a i < #X)
    (hall : ∀ ν, Order.succ κ ≤ ν → ν < #X → Order.succ ν ∈ range a) :
    (#X).ord.cof ≤ κ :=
  (interval_cof_le_index hs hb hall).trans hi

/-- For a singular strong limit with a small regular interval, the
full power set is an attained possible cofinality, hence regular. -/
theorem small_interval_strong_limit (hk : ℵ₀ ≤ κ) (hx : (#X).IsSingular)
    (hl : (#X).IsStrongLimit) (ht : κ < #X)
    (hr : ∀ i, (a i).IsRegular) (hi : #I ≤ κ) (ha : ∀ i, κ < a i)
    (hb : ∀ i, a i < #X)
    (hall : ∀ ν, Order.succ κ ≤ ν → ν < #X → Order.succ ν ∈ range a) :
    IsGreatest {τ | Possible a τ} (2 ^ #X) := by
  have hs := hx.isSuccLimit.succ_lt ht
  have hc := interval_cof_le hs hi hb hall
  rw [← fixedSets_cof_strong_limit hx hl hc ht]
  exact small_interval_max hk hx ht hr hi ha hb hall

end InfinitaryCombinatorics.PCF
