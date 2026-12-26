import InfinitaryCombinatorics.PCF.ContinuousResponses
import InfinitaryCombinatorics.PCF.FreeSpectrum
import InfinitaryCombinatorics.PCF.ApproachLadders

/-!
# Simultaneous bounds on restricted spectra along a ladder system

The recursive step in Abraham–Magidor, Cardinal Arithmetic, Theorem 7.1.
One sequence anticipates all the prescribed ladders. Only a conditional
bound fits in the recursion; the representation theorem removes the
condition simultaneously for every ladder caught by the final club.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {L τ ρ : Cardinal.{u}}

/-- Restrict the maximum on the common club before specialising to a ladder. -/
private theorem restricted_bounds {I : Type u} {a : I → Cardinal.{u}} {D C : Set I}
    {ν μ : Cardinal.{u}} (reg : ∀ i, (a i).IsRegular) (hg : ∀ i, #I < a i)
    (dc : D ⊆ C) (hmax : ∀ θ, Possible (fun x : C => a x.val) θ → θ ≤ μ)
    (hν : OnSupport a D ν) :
    ν ≤ Order.cof (Section (fun x : D => a x.val)) ∧
      Order.cof (Section (fun x : D => a x.val)) ≤ μ := by
  have hv := (possible_restrict_iff reg D).mpr hν
  obtain ⟨x,_⟩ := hv.lower (fun t => reg t.val)
  let _ : Nonempty D := ⟨x⟩
  have hM := (pointwise_maximum (a := fun t : D => a t.val) (fun t => reg t.val)
    (fun t => (mk_set_le D).trans_lt (hg t.val))).1
  have hMC := ((possible_restrict_iff reg D).mp hM).mono dc
  exact ⟨hv.le_pointwise, hmax _ ((possible_restrict_iff reg C).mpr hMC)⟩

/-- Each prefix of each ladder carried by the same club has its full
spectrum below the next cardinal in the continuous sequence. No order
type, closedness or guessing property of the ladders is assumed here. -/
theorem ladder_spectrum_bounds (hL : Order.IsSuccLimit L) (ht : τ.IsRegular)
    (hu : ℵ₀ < τ) (hl : τ < L.ord.cof) (hp : τ ≤ ρ) (hρ : ρ < L)
    (H : Point τ → Set (Point τ)) :
    ∃ c : Point τ → Cardinal.{u}, StrictMono c ∧ (∀ i, ρ ≤ c i ∧ c i < L) ∧
      (∀ j ∈ StrictLimitPoints (univ : Set (Point τ)), c j = ⨆ i : Iio j, c i.val) ∧
      ∃ C : Set (Point τ), IsClub C ∧ ∀ k, H k ⊆ C →
        ∀ i j, i < j → ∀ ν, OnSupport (fun z => Order.succ (c z)) (H k ∩ Iic i) ν → ν < c j := by
  classical
  let _ := point_nonempty ht
  let _ := Cardinal.noMaxOrder ht.aleph0_le
  let M (i : Point τ) (u : Iic i → Cardinal.{u}) (k : Point τ) :=
    Order.cof (Section (fun x : ↥(H k ∩ Iic i) => Order.succ (u ⟨x.val,x.property.2⟩)))
  let R (i : Point τ) (u : Iic i → Cardinal.{u}) := ⨆ k, if M i u k < L then M i u k else 0
  have hr (i u) (_ : ∀ x, u x < L) : R i u < L := by
    refine iSup_lt_of_lt_cof_ord ((mk_ord_toType τ).trans_lt hl) ?_
    intro k
    split
    · assumption
    · exact zero_le.trans_lt hρ
  obtain ⟨c,strict,hc,step,hcont⟩ := continuous_responses hL hl.le hρ R hr
  let μ := ⨆ i, c i
  have hb : μ < L := iSup_lt_of_lt_cof_ord ((mk_ord_toType τ).trans_lt hl) (fun i => (hc i).2)
  have low (i) : c i < μ := by
    obtain ⟨j,hj⟩ := exists_gt i
    exact (strict hj).trans_le (le_ciSup (f := c) Cardinal.bddAbove_of_small j)
  let a (i) := Order.succ (c i)
  have high (i) : τ ≤ c i := hp.trans (hc i).1
  have reg (i) : (a i).IsRegular := isRegular_succ (hu.le.trans (high i))
  have hg (i) : #(Point τ) < a i := (mk_ord_toType τ).trans_lt (Order.lt_succ_of_le (high i))
  have low' (i) : a i < μ := by
    obtain ⟨j,hj⟩ := exists_gt i
    exact (Order.succ_le_of_lt (strict hj)).trans_lt (low j)
  have cofinal (ν) (hν : ν < μ) : ∃ i, ν < c i := by
    by_contra! hn
    exact hν.not_ge (ciSup_le' hn)
  have lim : FactorLimit a μ := by
    refine ⟨zero_le.trans_lt (low (Classical.arbitrary _)),?_⟩
    intro ν hν
    obtain ⟨i,hi⟩ := cofinal _ hν
    exact ⟨i,Order.lt_succ_of_le hi.le,low' i⟩
  have hf : Factors a μ := by
    refine ⟨reg,low',?_⟩
    intro ν hν
    obtain ⟨i,hi⟩ := cofinal _ hν
    exact ⟨i,fun j hij => Order.lt_succ_of_le (hi.le.trans (strict.monotone hij))⟩
  obtain ⟨C,hC,hmax,_⟩ := club_representation (lim.singular reg hg) ht hu high hf
    (fun j hj => (hcont j hj).le)
  refine ⟨c,strict,hc,hcont,C,hC,?_⟩
  intro k hK i j hij ν hν
  let u (x : Iic i) := c x.val
  obtain ⟨hνM,hMC⟩ := restricted_bounds reg hg (inter_subset_left.trans hK)
    (fun _ ht => hmax.2 ht) hν
  have hML : M i u k < L := hMC.trans_lt (hL.succ_lt hb)
  have hMR : M i u k ≤ R i u := by
    change _ ≤ ⨆ z, if M i u z < L then M i u z else 0
    exact (ite_eq_left hML : (if M i u k < L then M i u k else 0) = _).symm.le.trans
      (le_ciSup (f := fun z => if M i u z < L then M i u z else 0) Cardinal.bddAbove_of_small k)
  exact (hνM.trans hMR).trans_lt (step i j hij)

/-- General interval obstruction. Above any starting point at least κ⁺³
and below a limit cardinal of cofinality larger than κ⁺³, some successor
does not belong to the spectrum. The original factors need not form an
interval and may have repetitions. -/
theorem spectrum_successor_gap {I : Type u} {a : I → Cardinal.{u}} {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hi : #I ≤ κ) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, κ < a i)
    (hL : Order.IsSuccLimit L) (hl : Order.succ (Order.succ (Order.succ κ)) < L.ord.cof)
    (ho : Order.succ (Order.succ (Order.succ κ)) ≤ ρ) (hρ : ρ < L) :
    ∃ γ, ρ ≤ γ ∧ γ < L ∧ ¬ Possible a (Order.succ γ) := by
  let χ := Order.succ κ
  let σ := Order.succ χ
  let τ := Order.succ σ
  have hχ : χ.IsRegular := isRegular_succ hκ
  have hσ : σ.IsRegular := isRegular_succ hχ.aleph0_le
  have ht : τ.IsRegular := isRegular_succ hσ.aleph0_le
  have hχσ : χ < σ := Order.lt_succ _
  have hστ : σ < τ := Order.lt_succ _
  have hu := hσ.aleph0_le.trans_lt hστ
  obtain ⟨e,he,guess⟩ := ordered_ladder_guess hχ hσ ht hχσ hστ
  obtain ⟨c,_,hc,_,C,hC,bound⟩ := ladder_spectrum_bounds hL ht hu hl ho hρ (fun k => range (e k))
  obtain ⟨k,hk⟩ := guess C hC
  have hk' : range (e k) ⊆ C := range_subset_iff.mpr hk
  let _ := Cardinal.noMaxOrder hχ.aleph0_le
  let f (i : Point χ) := e k (Order.succ i)
  let b (j : Point τ) := Order.succ (c j)
  have high (j) : τ ≤ c j := ho.trans (hc j).1
  have reg (j) : (b j).IsRegular := isRegular_succ (hu.le.trans (high j))
  by_contra! hn
  obtain ⟨x,ν,hν,h⟩ := spectrum_no_long_free hκ hi hr hp (b := b ∘ f)
    (fun i => hn (c (f i)) (hc _).1 (hc _).2)
  have size : #(Iio x) ≤ τ :=
    (mk_set_le _).trans ((mk_ord_toType χ).le.trans (hχσ.trans hστ).le)
  have h' := (onSupport_image_local f reg (Iio x)
    (fun i _ => size.trans_lt (Order.lt_succ_of_le (high (f i))))).mpr h
  have lt : e k x < f x := he k (Order.lt_succ _)
  have hlt := bound k hk' (e k x) (f x) lt ν (h'.mono (by
    rintro _ ⟨i,hix,rfl⟩
    exact ⟨mem_range_self _,(he k).monotone (Order.succ_le_of_lt hix)⟩))
  exact hlt.not_ge ((Order.lt_succ _).le.trans hν)

end InfinitaryCombinatorics.PCF
