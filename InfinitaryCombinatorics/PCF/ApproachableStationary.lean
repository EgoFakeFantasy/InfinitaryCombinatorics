import InfinitaryCombinatorics.PCF.ApproachLadders
import InfinitaryCombinatorics.PCF.Reflection

/-!
# Stationary approachable points and good points of scales

The large-gap case of Shelah, Sh:420, Conclusion 1.7. A common small
sequence codes the initial segments of every history ladder. Closing
one such ladder under a choice of codes yields an approachable point in
any prescribed club. In particular all intermediate regular cofinalities
at the successor of a singular cardinal are covered.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set Ordinal
universe u
variable {χ σ τ κ μ : Cardinal.{u}}

/-- Encoding the proper prefixes of a ladder suffices: a cut anywhere
below its supremum gives the prefix ending at the first point no lower
than the cut. -/
theorem approachable_of_encoded {X : Type u} [LinearOrder X] [WellFoundedLT X]
    {A : X → Set X} {z : X} {p : Point χ → X} (hp : StrictMono p)
    (hc : Order.cof (Iio z) = χ) (hl : ∀ i, p i < z)
    (hs : z ∈ PcfProject.StrictLimitPoints (range p))
    (h : ∀ i, ∃ y < z, A y = p '' Iio i) : Approachable A z := by
  refine ⟨range p,forall_mem_range.mpr hl,hs,?_,fun x hx => ?_⟩
  · rw [hc]
    exact (hp.orderIso p).toRelIsoLT.ordinalType_congr.symm.trans (Ordinal.type_toType _)
  obtain ⟨_,⟨i,rfl⟩,hi,_⟩ := hs.2 x hx
  obtain ⟨j,hj,hm⟩ := wellFounded_lt.has_min {j | x ≤ p j} ⟨i,hi.le⟩
  obtain ⟨y,hy,he⟩ := h j
  refine ⟨y,hy,he.trans ?_⟩
  ext t
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨mem_range_self _,lt_of_not_ge (fun e => hm k e hk)⟩
  · rintro ⟨⟨k,rfl⟩,hk⟩
    exact ⟨k,hp.lt_iff_lt.mp ((mem_Iio.mp hk).trans_le hj),rfl⟩

/-- One sequence of sets, each of size strictly below χ, repeated at
all clubs. The limit point is allowed to depend on the club. -/
theorem stationary_approachable_large_gap (hc : χ.IsRegular) (hs : σ.IsRegular)
    (ht : τ.IsRegular) (hk : κ.IsRegular) (hcs : χ < σ) (hst : σ < τ) (htk : τ < κ) :
    ∃ A : Point κ → Set (Point κ), (∀ x, #(A x) < χ) ∧
      Stationary {z | Order.cof (Iio z) = χ ∧ Approachable A z} := by
  classical
  letI := point_nonempty hk
  obtain ⟨p,hp,hc'⟩ := history_ladders_club hc hs ht hk hcs hst htk
  let J := (Point κ × Point τ) × Point χ
  have hj : #J ≤ #(Point κ) := by
    simp only [J,mk_prod,Cardinal.lift_id,Point,mk_ord_toType]
    exact mul_le_of_le hk.aleph0_le (mul_le_of_le hk.aleph0_le le_rfl htk.le)
      ((hcs.trans hst).trans htk).le
  obtain ⟨e⟩ : Nonempty (J ↪ Point κ) := hj
  let P (i : J) := p i.1 '' Iio i.2
  let A := Function.extend e P (fun _ => ∅)
  have he (i : J) : A (e i) = P i := e.injective.extend_apply _ _ _
  refine ⟨A,fun x => ?_,fun D hd => ?_⟩
  · by_cases h : ∃ i, e i = x
    · obtain ⟨i,rfl⟩ := h
      rw [he]
      exact mk_image_le.trans_lt (initial_small i.2)
    · have hx : A x = ∅ := by simp [A,h]
      rw [hx,mk_eq_zero]
      exact aleph0_pos.trans_le hc.aleph0_le
  obtain ⟨j,z,hz,hcf,hl,hlim,hcode⟩ := hc' (fun S _ => Function.invFun A S) D hd
  refine ⟨z,⟨hcf,approachable_of_encoded (hp j) hcf hl hlim (fun i => ?_)⟩,hz⟩
  exact ⟨_,hcode i,Function.invFun_eq ⟨_,he (j,i)⟩⟩

/-- Shelah, Sh:420, Conclusion 1.7 at the successor of a singular μ.
The two intervening regulars are supplied in ZFC, even when χ is ℵ₀. -/
theorem stationary_approachable_succ_singular (hm : μ.IsSingular)
    (hc : χ.IsRegular) (hχ : χ < μ) :
    ∃ A : Point (Order.succ μ) → Set (Point (Order.succ μ)), (∀ x, #(A x) < χ) ∧
      Stationary {z | Order.cof (Iio z) = χ ∧ Approachable A z} :=
  stationary_approachable_large_gap hc (isRegular_succ hc.aleph0_le)
    (isRegular_succ (hc.aleph0_le.trans (Order.le_succ χ)))
    (isRegular_succ hm.aleph0_le) (Order.lt_succ _) (Order.lt_succ _)
    ((hm.isSuccLimit.succ_lt (hm.isSuccLimit.succ_lt hχ)).trans (Order.lt_succ _))

/-- Simultaneous goodness, with no global approachability assumption.
The ordered index type and the factors may vary from scale to scale. -/
theorem common_good_points (hm : μ.IsSingular) (hc : χ.IsRegular) (hχ : χ < μ)
    {J : Type u} (hj : #J ≤ μ) {I : J → Type u} [∀ j, LinearOrder (I j)]
    {a : ∀ j, I j → Cardinal.{u}} (ha : ∀ j, Factors (a j) μ) (hi : ∀ j, #(I j) < χ)
    (F : ∀ j, TailScale (a j) (Point (Order.succ μ))) :
    Stationary {z | Order.cof (Iio z) = χ ∧ ∀ j, GoodAt (F j).seq z} := by
  letI := point_nonempty (isRegular_succ hm.aleph0_le)
  letI := Cardinal.noMaxOrder (isRegular_succ hm.aleph0_le).aleph0_le
  obtain ⟨A,_,hA⟩ := stationary_approachable_succ_singular hm hc hχ
  have hcf : μ < Order.cof (Point (Order.succ μ)) :=
    (Order.lt_succ _).trans_eq ((Ordinal.cof_toType _).trans
      (isRegular_succ hm.aleph0_le).cof_ord).symm
  have hs (x : Point (Order.succ μ)) : #(Iio x) ≤ μ :=
    Order.lt_succ_iff.mp (initial_small x)
  choose E he hE using fun j => (F j).club_good_of_approachable (ha j) hm.aleph0_le hcf hs A
  have hn := (hm.aleph0_le.trans_lt hcf).ne'
  have hD := IsClub.iInter hn (Cardinal.lift_lt.mpr (hj.trans_lt hcf)) he
  apply (hA.inter_club hD hn).mono
  exact fun z hz => ⟨hz.1.1,fun j =>
    hE j _ (mem_iInter.mp hz.2 j) hz.1.2 ((hi j).trans_eq hz.1.1.symm)⟩

/-- In particular every such scale has stationarily many good points at
each prescribed intermediate regular cofinality, even for a bad scale. -/
theorem TailScale.stationary_good (hm : μ.IsSingular) (hc : χ.IsRegular) (hχ : χ < μ)
    {I : Type u} [LinearOrder I] {a : I → Cardinal.{u}} (ha : Factors a μ) (hi : #I < χ)
    (F : TailScale a (Point (Order.succ μ))) :
    Stationary {z | Order.cof (Iio z) = χ ∧ GoodAt F.seq z} := by
  have hj : #(PUnit.{u+1}) ≤ μ := by rw [mk_punit]; exact one_le_aleph0.trans hm.aleph0_le
  exact (common_good_points hm hc hχ hj (I := fun _ => I) (a := fun _ => a)
    (fun _ => ha) (fun _ => hi) (fun _ => F)).mono fun _ h => ⟨h.1,h.2 PUnit.unit⟩

end InfinitaryCombinatorics.PCF
