import InfinitaryCombinatorics.PCF.NormalCovPP
import InfinitaryCombinatorics.PCF.BoundedRepresentation
import InfinitaryCombinatorics.PCF.SingularArithmetic

/-!
# Normal pseudopowers, bounded representations and SSH

Connect Eisworth's normal representation (Covering numbers and pcf
theory, §4) to actual tail scales. We compute the normal spectrum at
eventually closed singulars of uncountable cofinality and diagonal
covering under the Strong Hypothesis. These are applications of the
representation theorems, not further assertions attributed to them.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {X : Type u} {κ μ θ τ ν : Cardinal.{u}}

/-- One scale works for *all* proper normal ideals on the original
ordinal. The relevant increase and cofinality hold on order tails. -/
theorem TailScale.tcf_normal {a : Point κ → Cardinal.{u}} {J : Ideal (Point κ)}
    (F : TailScale a (Point τ)) (hk : κ.IsRegular) (hr : ∀ i, (a i).IsRegular)
    (ht : τ.IsRegular) (hj : J.IsProper) (hn : IsNormalIdeal J) :
    HasTrueCofinality (frame a J) (length τ) := by
  have tail {P : Point κ → Prop} (h : ∃ i, ∀ j ≥ i, P j) : J.Eventually P := by
    obtain ⟨i,hi⟩ := h
    exact J.subset_small (hn.2 _ (point_ns_bounded hk i)) fun j h' =>
      le_of_not_gt fun hlt => h' (hi j hlt.le)
  exact (tcf_iff_strict_sequence hr hj ht).mpr
    ⟨F.seq,fun _ _ h => tail (F.increasing h),fun g =>
      let ⟨x,hx⟩ := F.cofinal g
      ⟨x,tail hx⟩⟩

theorem NormalRep.of_tail {a : Point κ → Cardinal.{u}} (hk : κ.IsRegular)
    (hu : ℵ₀ < κ) (ht : τ.IsRegular) (h : Factors a μ) (hp : ∀ i, κ < a i)
    (F : TailScale a (Point τ)) : NormalRep κ μ τ := by
  refine ⟨ht,a,_,h.regular,hp,h.below,pointNS_proper hk hu,pointNS_normal hk hu,?_,
    F.tcf_normal hk h.regular ht (pointNS_proper hk hu) (pointNS_normal hk hu)⟩
  intro ρ hρ
  obtain ⟨i,hi⟩ := h.tend ρ hρ
  exact (pointNS hk hu).subset_small ((pointNS_normal hk hu).2 _ (point_ns_bounded hk i))
    fun j h' => le_of_not_gt fun hlt => h' (hi j hlt.le)

/-- No SSH or closure hypothesis for the first successor. -/
theorem NormalRep.succ (hm : μ.IsSingular) (hu : ℵ₀ < μ.ord.cof) :
    NormalRep μ.ord.cof μ (Order.succ μ) := by
  obtain ⟨a,_,h,hp,_,⟨F⟩⟩ := singular_scale hm
  exact NormalRep.of_tail (isRegular_cof (isSuccLimit_ord hm.aleph0_le)) hu
    (isRegular_succ hm.aleph0_le) h hp F

theorem NormalRep.represented (h : NormalRep μ.ord.cof μ τ) (hm : μ.IsSingular)
    (hu : ℵ₀ < μ.ord.cof) (hl : μ.ord.cof ≤ θ) (ht : θ < μ) :
    Represented μ θ τ :=
  (gammaRepresentable_aleph0_iff hm ht).mp
    (((h.gamma (isRegular_cof (isSuccLimit_ord hm.aleph0_le)) hu).representable
      hm (Order.lt_succ_of_le hl) hm.cof_ord_lt).mono le_rfl hu.le)

theorem normalPP_bounds (hm : μ.IsSingular) (hu : ℵ₀ < μ.ord.cof) :
    Order.succ μ ≤ normalPP μ.ord.cof μ ∧ normalPP μ.ord.cof μ ≤ pseudopower μ := by
  have hk := isRegular_cof (isSuccLimit_ord hm.aleph0_le)
  refine ⟨(NormalRep.succ hm hu).le_pp hk hu hm.cof_ord_lt,?_⟩
  rw [← ppGammaStrict_cof hm]
  exact csSup_le' fun _ h => ((gammaRepresentable_aleph0_iff hm hm.cof_ord_lt).mpr
    (NormalRep.represented h hm hu le_rfl hm.cof_ord_lt)).le_pp

/-- Eventual closure is required only for the conversion from an
ordinary representation to a normal one, via the bounded ideal. -/
theorem normalRep_iff_represented (hm : μ.IsSingular) (hu : ℵ₀ < μ.ord.cof)
    (hl : μ.ord.cof ≤ θ) (ht : θ < μ)
    (hc : ∃ ξ < μ, ∀ ν, ξ < ν → ν < μ → ν.IsSingular → ν.ord.cof ≤ θ → ppAt ν θ < μ) :
    NormalRep μ.ord.cof μ τ ↔ Represented μ θ τ := by
  refine ⟨fun h => h.represented hm hu hl ht,fun h => ?_⟩
  obtain ⟨c,hc⟩ := h.by_bounded hm hu hl ht hc
  obtain ⟨F⟩ := hc.scale
  exact NormalRep.of_tail (isRegular_cof (isSuccLimit_ord hm.aleph0_le)) hu
    hc.top.1.1 hc.factors hc.high F

theorem normalPP_of_closed (hm : μ.IsSingular) (hu : ℵ₀ < μ.ord.cof)
    (hl : μ.ord.cof ≤ θ) (ht : θ < μ)
    (hc : ∃ ξ < μ, ∀ ν, ξ < ν → ν < μ → ν.IsSingular → ν.ord.cof ≤ θ → ppAt ν θ < μ) :
    normalPP μ.ord.cof μ = ppAt μ θ := by
  simp only [normalPP,ppAt,normalRep_iff_represented hm hu hl ht hc]

theorem NormalRep.no_holes_of_closed (h : NormalRep μ.ord.cof μ τ)
    (hm : μ.IsSingular) (hu : ℵ₀ < μ.ord.cof) (hl : μ.ord.cof ≤ θ) (ht : θ < μ)
    (hc : ∃ ξ < μ, ∀ η, ξ < η → η < μ → η.IsSingular → η.ord.cof ≤ θ → ppAt η θ < μ)
    (hν : ν.IsRegular) (hmν : μ < ν) (htν : ν ≤ τ) : NormalRep μ.ord.cof μ ν :=
  (normalRep_iff_represented hm hu hl ht hc).mpr
    ((h.represented hm hu hl ht).no_holes hm ht hν hmν htν)

/-- Ordinary covering with < κ blocks implies diagonal covering. -/
theorem diagonalCov_le (hk : κ.IsRegular) (hu : ℵ₀ < κ) (hx : κ ≤ #X) :
    diagonalCov X κ ≤ covSize X κ κ κ := by
  have hc : CoverBound X κ κ κ (covSize X κ κ κ) :=
    (covSize_spec le_rfl (one_lt_aleph0.trans hu)).1
  obtain ⟨P,hP,hc,h⟩ := hc
  refine (diagonalCov_spec X hk hu hx).2 ((diagonalCoverBound_iff hk hu hx).mpr
    ⟨P,hP,hc,?_⟩)
  intro g J hj hn
  obtain ⟨F,hF,hf,hg⟩ := h (range g) (mk_range_le.trans_eq (mk_ord_toType _))
  by_contra! bad
  apply hj
  apply J.subset_small (hn.complete hk hu hf (fun C : F => g ⁻¹' C.val)
    (fun C => bad _ (hF C.property)))
  intro i _
  obtain ⟨C,hC,hi⟩ := mem_sUnion.mp (hg (mem_range_self i))
  exact mem_iUnion.mpr ⟨⟨C,hC⟩,hi⟩

/-- In cofinality κ this covering strictly exceeds the ground size. -/
theorem succ_le_diagonalCov (hu : ℵ₀ < (#X).ord.cof) (hs : (#X).IsSingular) :
    Order.succ #X ≤ diagonalCov X (#X).ord.cof := by
  have hk := isRegular_cof (isSuccLimit_ord hs.aleph0_le)
  rw [diagonalCov_eq_spectrum hk hu hs.cof_ord_lt]
  obtain ⟨ht,a,J,hr,hp,hb,hj,hn,_,h⟩ := NormalRep.succ hs hu
  exact le_csSup (normalSpectrum_bdd _ _) (mem_normalSpectrum_iff.mpr
    ⟨a,hr,hp,fun i => (hb i).le,ht,J,hj,hn,h⟩)

theorem ShelahStrong.normal_pp (h : ShelahStrong.{u})
    (hm : μ.IsSingular) (hu : ℵ₀ < μ.ord.cof) : normalPP μ.ord.cof μ = Order.succ μ :=
  let b := normalPP_bounds hm hu
  b.2.trans_eq (h _ hm) |>.antisymm b.1

/-- Under SSH the diagonal and the ordinary < κ coverings agree.
This does not assert the inclusion-cofinal (one-block) formula. -/
theorem ShelahStrong.diagonal_cov (h : ShelahStrong.{u}) (hk : κ.IsRegular)
    (hu : ℵ₀ < κ) (hx : κ < #X) :
    diagonalCov X κ = if (#X).ord.cof = κ then Order.succ #X else #X := by
  have hle := diagonalCov_le hk hu hx.le
  rw [h.cov_size hu.le le_rfl (one_lt_aleph0.trans hu).le hx hk hu] at hle
  have he : (κ ≤ (#X).ord.cof ∧ (#X).ord.cof ≤ κ) ↔ (#X).ord.cof = κ :=
    ⟨fun a => a.2.antisymm a.1,fun e => ⟨e.ge,e.le⟩⟩
  simp only [he] at hle
  refine le_antisymm hle ?_
  split
  · next hc =>
      subst κ
      exact succ_le_diagonalCov hu ⟨(hu.trans hx).le,hx.ne⟩
  · rw [diagonalCov_eq_spectrum hk hu hx]
    exact normalSpectrum_base hk hu hx

end InfinitaryCombinatorics.PCF
