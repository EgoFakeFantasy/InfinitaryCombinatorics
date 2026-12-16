import InfinitaryCombinatorics.PCF.IntervalSize
import InfinitaryCombinatorics.PCF.AlephCover

/-!
# Fourth-successor index bounds at singular alephs

Abraham–Magidor, Cardinal Arithmetic, Theorems 7.2 and 7.3.
The cofinality bound is unconditional away from fixed points.
The separate power bound keeps track of the cost inside one block.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {X : Type u} {μ κ θ : Cardinal.{u}} {δ : Ordinal.{u}}

/-- Enumerate *all* regulars of (κ,μ), not just its successor cardinals. -/
theorem full_aleph_interval (he : ℵ_ δ = μ) (hk : ℵ₀ ≤ κ) :
    ∃ (S : Set δ.ToType) (a : S → Cardinal.{u}), #S ≤ δ.card ∧
      (∀ i, (a i).IsRegular) ∧ (∀ i, κ < a i) ∧ (∀ i, a i < μ) ∧
      RegularInterval a ∧ ∀ ν, ν.IsRegular → κ < ν → ν < μ → ν ∈ range a := by
  let b (x : δ.ToType) := ℵ_ (Ordinal.ToType.mk.symm x).val
  let S := {x | (b x).IsRegular ∧ κ < b x}
  let a (i : S) := b i.val
  have hb (i : S) : a i < μ := (aleph_lt_aleph.mpr
    (Ordinal.ToType.mk.symm i.val).property).trans_eq he
  have hall (ν) (hr : ν.IsRegular) (hν : κ < ν) (hm : ν < μ) : ν ∈ range a := by
    obtain ⟨β,hβ⟩ := mem_range_aleph_iff.mpr (hk.trans hν.le)
    let i := Ordinal.ToType.mk (o := δ) ⟨β,aleph_lt_aleph.mp (hβ.trans_lt (hm.trans_eq he.symm))⟩
    have hx : b i = ν := by simp [b,i,hβ]
    exact ⟨⟨i,hx.symm ▸ hr,hν.trans_eq hx.symm⟩,hx⟩
  exact ⟨S,a,(mk_set_le _).trans_eq (mk_toType _),fun i => i.property.1,
    fun i => i.property.2,hb,fun i j ν hr hi hj =>
      hall ν hr (i.property.2.trans_le hi) (hj.trans_lt (hb j)),hall⟩

/-- A variable block size at least the size of the aleph index.
The proof has no power-set hypothesis. -/
theorem fixedSets_fourth (hm : (#X).IsSingular) (he : ℵ_ δ = #X)
    (hk : ℵ₀ ≤ κ) (hi : δ.card ≤ κ) (hl : κ < #X) :
    Order.cof (FixedSets X κ) < ℵ_ (Order.succ^[4] κ).ord := by
  obtain ⟨S,a,hs,hr,hp,hb,ha,hall⟩ := full_aleph_interval he hk
  have hmax := small_interval_max hk hm hl hr (hs.trans hi) hp hb
    (fun ν hν hv => hall _ (isRegular_succ (hk.trans (Order.succ_le_iff.mp hν).le))
      ((Order.succ_le_iff.mp hν).trans (Order.lt_succ _)) (hm.isSuccLimit.succ_lt hv))
  obtain ⟨i,heq⟩ := hall _ (isRegular_succ hk) (Order.lt_succ _) (hm.isSuccLimit.succ_lt hl)
  have ht : Order.succ κ < Order.succ^[4] κ := (Order.lt_succ (Order.succ κ)).trans
    ((Order.lt_succ _).trans (Order.lt_succ _))
  have hp' := Ordinal.isPrincipal_add_ord (hk.trans ((Order.le_succ _).trans ht.le))
  have h := ha.label_lt hk (hs.trans hi) hr hp i (heq.le.trans (le_aleph_ord _)) hmax.1
  have h' := Ordinal.isPrincipal_add_iff_add_left_eq_self.mp hp' _ (ord_lt_ord.mpr ht)
  change _ < ℵ_ ((Order.succ κ).ord + (Order.succ^[4] κ).ord) at h
  rwa [h'] at h

/-- The sharp threshold for any infinite exponent through κ. The
one-block covering term always lies below the fourth-successor bound;
the remaining obstruction is exactly the power of the block size. -/
theorem power_fourth_iff (hm : (#X).IsSingular) (he : ℵ_ δ = #X)
    (ht : ℵ₀ ≤ θ) (hk : θ ≤ κ) (hi : δ.card ≤ κ) (hl : κ < #X) :
    #X ^ θ < ℵ_ (Order.succ^[4] κ).ord ↔ κ ^ θ < ℵ_ (Order.succ^[4] κ).ord := by
  have h := fixedSets_fourth hm he (ht.trans hk) hi hl
  rw [fixedSets_cof (ht.trans hk) hl.le] at h
  have hcov : covSize X κ θ 2 ≤ covSize X κ κ 2 := by
    obtain ⟨P,hP,hc,hb⟩ := (covSize_spec (X := X) (κ := κ) le_rfl one_lt_two).1
    exact (covSize_spec hk one_lt_two).2 ⟨P,hP,hc,fun C hC => hb C (hC.trans hk)⟩
  rw [power_eq_cover ht hk hl,max_lt_iff]
  exact and_iff_right (hcov.trans_lt h)

/-- Abraham–Magidor 7.2: unconditional cofinality of the inclusion
order at any singular aleph which is not a fixed point. -/
theorem aleph_fourth_cof (hm : (ℵ_ δ).IsSingular) (hi : δ.card < ℵ_ δ) :
    Order.cof (FixedSets (Point (ℵ_ δ)) δ.card) < ℵ_ (Order.succ^[4] δ.card).ord := by
  have hk := (Ordinal.aleph0_le_cof_iff.mpr
    (Ordinal.one_lt_cof_iff.mpr hm.isSuccLimit_of_aleph)).trans (Ordinal.cof_le_card _)
  have he := (mk_ord_toType (ℵ_ δ)).symm
  exact fixedSets_fourth (he ▸ hm) he hk le_rfl (hi.trans_eq he)

/-- Abraham–Magidor 7.3: the hypothesis on the power of the index
already implies singularity and nonfixedness. -/
theorem aleph_fourth_power (hδ : Order.IsSuccLimit δ) (h : δ.card ^ δ.cof < ℵ_ δ) :
    (ℵ_ δ) ^ δ.cof < ℵ_ (Order.succ^[4] δ.card).ord := by
  have ht := Ordinal.aleph0_le_cof_iff.mpr (Ordinal.one_lt_cof_iff.mpr hδ)
  have hi := (self_le_power _ (one_lt_aleph0.le.trans ht)).trans_lt h
  have hm := isSingular_aleph_iff.mpr ⟨hδ,(Ordinal.cof_le_card _).trans_lt hi⟩
  have he := (mk_ord_toType (ℵ_ δ)).symm
  have hl := (fixedSets_cof_base (ht.trans (Ordinal.cof_le_card _)) (hi.trans_eq he)).trans_lt
    (aleph_fourth_cof hm hi)
  rw [he]
  exact (power_fourth_iff (he ▸ hm) he ht (Ordinal.cof_le_card _) le_rfl
    (hi.trans_eq he)).mpr (h.trans (he.trans_lt hl))

/-- The power-set form at singular strong limits away from fixed points. -/
theorem aleph_fourth_strong_limit (hm : (ℵ_ δ).IsSingular) (hl : (ℵ_ δ).IsStrongLimit)
    (hi : δ.card < ℵ_ δ) : 2 ^ (ℵ_ δ) < ℵ_ (Order.succ^[4] δ.card).ord := by
  have h := aleph_fourth_cof hm hi
  have he := (mk_ord_toType (ℵ_ δ)).symm
  have hc : (ℵ_ δ).ord.cof = δ.cof := by simp [hm.isSuccLimit_of_aleph]
  rw [fixedSets_cof_strong_limit (he ▸ hm) (he ▸ hl) (by
    rw [← he,hc]; exact Ordinal.cof_le_card _) (hi.trans_eq he),← he] at h
  exact h

/-- The absolute cofinality bound at aleph omega. -/
theorem aleph_omega_fourth_cof :
    Order.cof (FixedSets (Point (ℵ_ Ordinal.omega0.{u})) ℵ₀) <
      ℵ_ (Ordinal.omega (4 : Ordinal.{u})) := by
  have h := aleph_fourth_cof isSingular_aleph_omega0.{u} (by simp)
  simpa only [Ordinal.card_omega0,Function.iterate_succ_apply',Function.iterate_zero_apply,
    ← aleph_zero, succ_aleph,ord_aleph] using! h

/-- The countable power is below the critical aleph exactly when
the continuum is. No small-continuum hypothesis is needed for the iff. -/
theorem aleph_omega_fourth_power_iff :
    (ℵ_ Ordinal.omega0.{u}) ^ ℵ₀ < ℵ_ (Ordinal.omega (4 : Ordinal.{u})) ↔
      (2 : Cardinal.{u}) ^ ℵ₀ < ℵ_ (Ordinal.omega (4 : Ordinal.{u})) := by
  have he := (mk_ord_toType (ℵ_ Ordinal.omega0.{u})).symm
  have h := power_fourth_iff (he ▸ isSingular_aleph_omega0) he
    (le_refl ℵ₀) le_rfl (by simp) (by simp)
  rw [← he,power_self_eq (le_refl ℵ₀)] at h
  simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply,
    ← aleph_zero, succ_aleph,ord_aleph] using! h

end InfinitaryCombinatorics.PCF
