import InfinitaryCombinatorics.PCF.GammaRows
import InfinitaryCombinatorics.PCF.StrictCovPP

/-!
# Raising the completeness of representations

Eisworth, *The Pseudopower Dichotomy*, Theorems 3.3.1 and 4.2.3.
The intermediate covering hypothesis is the strict cov(η,η,σ,2)
bound. The row argument works directly with the completion of the
threshold ideal.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {X R : Type u} {κ σ ρ υ μ θ τ χ η : Cardinal.{u}}

/-- A strict cover with fourth parameter 2 yields single containing
blocks. Include an anchor to cover the empty test set as well. -/
theorem blocks_of_strictCov (hs : ℵ₀ ≤ σ) (hle : σ ≤ η)
    (hc : strictCov (Point η) η σ 2 < κ) :
    ∃ P : Set (Set (Point η)), #P < κ ∧ (∀ D ∈ P, #D < η) ∧
      ∀ S : Set (Point η), #S < σ → ∃ D ∈ P, S ⊆ D := by
  obtain ⟨P,hp,hD,h⟩ := (strictCov_spec (X := Point η) hle one_lt_two).1
  refine ⟨P,hp.trans_lt hc,hD,?_⟩
  intro S hS
  let x : Point η := Ordinal.ToType.mk ⟨0,(ord_pos.mpr (aleph0_pos.trans_le (hs.trans hle)))⟩
  obtain ⟨F,hf,hF,hsub⟩ := h (insert x S) (mk_insert_le.trans_lt (add_one_lt_of_lt hs hS))
  have h1 : F.Subsingleton := mk_le_one_iff_set_subsingleton.mp
    (le_of_not_gt fun h' => hF.not_ge (two_le_iff_one_lt.mpr h'))
  obtain ⟨D,hd,_⟩ := mem_sUnion.mp (hsub (mem_insert _ _))
  refine ⟨D,hf hd,?_⟩
  intro y hy
  obtain ⟨B,hb,hy'⟩ := mem_sUnion.mp (hsub (mem_insert_of_mem x hy))
  exact (h1 hb hd) ▸ hy'

/-- If κ many rows cannot be covered by <ρ small sets, the intermediate
covering bounds forbid a cover by <υ small sets as well. -/
theorem row_completion {K : Ideal X} {L : R → Set X} (hκ : κ.IsRegular)
    (hs : ℵ₀ ≤ σ) (hle : σ ≤ ρ) (hr : ρ.IsRegular) (hu : υ.IsRegular)
    (hc : ∀ η, ρ ≤ η → η < υ → strictCov (Point η) η σ 2 < κ)
    (hw : ∀ r, #(L r) < σ)
    (hn : ∀ U : Set R, κ ≤ #U → ¬(completion K hr).Small (· ∈ (rowUnion L U))) :
    ∀ U : Set R, κ ≤ #U → ¬(completion K hu).Small (· ∈ (rowUnion L U)) := by
  classical
  let Z := {A : Set X // K.Small (· ∈ A)}
  have no_cover (ν : Cardinal.{u}) : ν < υ → ∀ F : Set Z, #F = ν →
      ∀ U : Set R, κ ≤ #U → ¬∀ x ∈ rowUnion L U, ∃ y ∈ F, x ∈ y.val := by
    induction ν using Cardinal.lt_wf.induction with
    | ind ν ih =>
      intro hv F hF U hU h
      rcases lt_or_ge ν ρ with hl | hl
      · exact hn U hU ⟨F,hF.trans_lt hl,h⟩
      obtain ⟨P,hp,hP,hsub⟩ := blocks_of_strictCov hs (hle.trans hl) (hc ν hl hv)
      obtain ⟨e⟩ := Cardinal.eq.mp (hF.trans (mk_ord_toType ν).symm)
      have select (r : U) : ∃ D : P, ∀ x ∈ L r.val, ∃ i ∈ D.val, x ∈ (e.symm i).val.val := by
        have sel (x : L r.val) : ∃ y : F, x.val ∈ y.val.val := by
          obtain ⟨y,hy,hx⟩ := h x.val (mem_iUnion₂.mpr ⟨r.val,r.property,x.property⟩)
          exact ⟨⟨y,hy⟩,hx⟩
        choose p hp' using sel
        obtain ⟨D,hd,hD⟩ := hsub (range (e ∘ p)) (mk_range_le.trans_lt (hw r.val))
        refine ⟨⟨D,hd⟩,fun x hx => ⟨e (p ⟨x,hx⟩),hD (mem_range_self _),?_⟩⟩
        rw [Equiv.symm_apply_apply]
        exact hp' _
      choose d hd using select
      obtain ⟨D,hD⟩ := large_fiber hκ hU hp d
      let F' := (fun i => (e.symm i).val) '' D.val
      have hsize : #F' < ν := mk_image_le.trans_lt (hP D.val D.property)
      let U' := Subtype.val '' {r : U | d r = D}
      have hU' : κ ≤ #U' := hD.trans_eq
        (mk_image_eq_of_injOn _ _ Subtype.val_injective.injOn).symm
      apply ih #F' hsize (hsize.trans hv) F' rfl U' hU'
      intro x hx
      obtain ⟨_,⟨r,hr',rfl⟩,hx'⟩ := mem_iUnion₂.mp hx
      obtain ⟨i,hi,hix⟩ := hd r x hx'
      have eq : d r = D := hr'
      exact ⟨_,mem_image_of_mem _ (eq ▸ hi),hix⟩
  rintro U hU ⟨F,hF,h⟩
  exact no_cover _ hF F rfl U hU h

/-- Raise completeness on the original ambient family of row labels.
A single high cofinality on a positive piece suffices because the
ordinary maximum gives the reverse inequality. -/
theorem GammaRows.upgrade {b : X → Cardinal.{u}} {L : R → Set X}
    (h : GammaRows μ θ σ ρ τ b L) (hm : μ.IsSingular)
    (hτ : μ < τ) (hi : μ.ord.cof < θ) (hs : ℵ₀ ≤ σ) (hle : σ ≤ ρ)
    (hr : ρ.IsRegular) (hrυ : ρ ≤ υ) (hu : υ.IsRegular)
    (hc : ∀ η, ρ ≤ η → η < υ → strictCov (Point η) η σ 2 < μ.ord.cof) :
    GammaRepresentable μ (Order.succ μ.ord.cof) υ τ := by
  have hp (x) := h.size.trans_lt (hi.trans (h.high x))
  have hn (U : Set R) (hU : μ.ord.cof ≤ #U) :
      ¬(completion (belowIdeal b τ) hr).Small (· ∈ (rowUnion L U)) := by
    obtain ⟨ht,J,hj,hJ,he,htcf⟩ := h.full U hU
    exact (below_completion_iff h.regular hp hr _).mpr
      ⟨J,τ,hj,hJ,he,le_rfl,ht,strict_scale_of_tcf h.regular htcf ht⟩
  have hκ := isRegular_cof (isSuccLimit_ord hm.aleph0_le)
  obtain ⟨K,ν,hk,hK,_,hl,hν,⟨s⟩⟩ := (below_completion_iff h.regular hp hu _).mp
    (row_completion hκ hs hle hr hu hc h.width hn univ (h.rows.ge.trans_eq mk_univ.symm))
  have htcf := tcf_of_scale b hν (s.toScale hk)
  obtain rfl := le_antisymm hl (h.top.2 (possible_of_tcf h.regular hk hν htcf))
  have he (ξ) (hξ : ξ < μ) : K.Eventually (fun x => ξ < b x) := by
    by_contra hn'
    let A := {x | ¬ξ < b x}
    have hj := (K.localize_isProper_iff (· ∈ A)).mpr hn'
    have hc' : SetIdeal.CompleteBelow K σ :=
      fun _ hl' => hK (hl'.trans_le (hle.trans hrυ))
    apply hτ.not_ge
    exact (h.bounded A ⟨ξ,hξ,fun _ ha => le_of_not_gt ha⟩ _
      ⟨hν,_,hj,complete_localize hc' A,
        K.subset_small K.empty_small (fun _ hf => hf.1 hf.2),
        tcf_of_scale _ hν ((s.withLargerIdeal _ (K.le_localize (· ∈ A))).toScale hj)⟩).le
  exact ⟨hm,hτ,hν,X,b,K,Order.lt_succ_iff.mpr h.size,h.inj,h.regular,hp,h.low,hk,hK,
    he,htcf,h.top⟩

/-- Eisworth 3.3.1. No thinning is needed: only the individual widths
of the rows enter the proof. -/
theorem EventuallyGammaClosed.upgrade_iff (h : EventuallyGammaClosed μ θ σ)
    (hθ : θ < μ) (hrθ : θ.IsRegular) (hi : μ.ord.cof < θ) (hs : σ.IsRegular)
    (hle : σ ≤ ρ) (hr : ρ.IsRegular) (hrυ : ρ ≤ υ) (hu : υ.IsRegular)
    (hc : ∀ η, ρ ≤ η → η < υ → strictCov (Point η) η σ 2 < μ.ord.cof) :
    GammaRepresentable μ θ ρ τ ↔ GammaRepresentable μ (Order.succ μ.ord.cof) υ τ := by
  refine ⟨?_,fun ht => ht.mono (Order.succ_le_iff.mpr hi) hrυ⟩
  intro ht
  obtain ⟨X,b,L,hL⟩ := ht.organized hθ hrθ hs (hle.trans ht.cof_bounds.1) h
  exact hL.upgrade ht.1 ht.2.1 hi hs.aleph0_le hle hr hrυ hu hc

/-- Eisworth 4.2.3. The intermediate bounds are checked at each local
base η, against cf η (not against the new completeness parameter). -/
theorem spectrum_iff_of_upgrade_points (hrθ : θ.IsRegular) (hrχ : χ.IsRegular)
    (hs : σ.IsRegular) (hu : υ.IsRegular) (hle : σ ≤ υ) (hlo : υ ≤ μ.ord.cof)
    (hhi : μ.ord.cof < χ) (hχ : χ ≤ θ) (hθ : θ < μ)
    (hp : ∀ ξ < μ, ∃ η ∈ gammaPoints μ θ σ, ξ < η ∧ η.ord.cof < χ ∧
      ∀ ζ, σ ≤ ζ → ζ < υ → strictCov (Point ζ) ζ σ 2 < η.ord.cof) :
    GammaRepresentable μ θ σ τ ↔ GammaRepresentable μ χ υ τ := by
  refine ⟨?_,fun ht => ht.mono hχ hle⟩
  intro ht
  apply GammaRepresentable.continuous ht.1 (hχ.trans hθ.le) hrχ hlo hhi ht.2.2.1 ht.2.1
  intro ξ hξ
  obtain ⟨η,⟨_,_,hi,hθη,hη,hc,hsp⟩,hl,hχη,hcov⟩ := hp ξ hξ
  have he := hc.upgrade_iff (τ := τ) hθη hrθ hi hs le_rfl hs hle hu hcov
  exact ⟨η,hη,hl,(he.mp ((hsp _).mp ht).2).mono (Order.succ_le_iff.mpr hχη) le_rfl⟩

/-- Numerical projection of the spectrum comparison. -/
theorem pp_eq_of_upgrade_points (hrθ : θ.IsRegular) (hrχ : χ.IsRegular)
    (hs : σ.IsRegular) (hu : υ.IsRegular) (hle : σ ≤ υ) (hlo : υ ≤ μ.ord.cof)
    (hhi : μ.ord.cof < χ) (hχ : χ ≤ θ) (hθ : θ < μ)
    (hp : ∀ ξ < μ, ∃ η ∈ gammaPoints μ θ σ, ξ < η ∧ η.ord.cof < χ ∧
      ∀ ζ, σ ≤ ζ → ζ < υ → strictCov (Point ζ) ζ σ 2 < η.ord.cof) :
    ppGammaStrict μ θ σ = ppGammaStrict μ χ υ := by
  unfold ppGammaStrict
  congr 1
  ext τ
  exact spectrum_iff_of_upgrade_points hrθ hrχ hs hu hle hlo hhi hχ hθ hp

end InfinitaryCombinatorics.PCF
