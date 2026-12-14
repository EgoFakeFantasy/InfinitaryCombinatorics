import InfinitaryCombinatorics.PCF.GammaContinuity
import InfinitaryCombinatorics.PCF.LadderProjection

/-!
# No holes and inverse monotonicity for Γ-pseudopowers

Shelah, *Cardinal Arithmetic*, II §2; Eisworth, *The Pseudopower
Dichotomy*, (1.4.9) and Proposition 1.4.3. The lower cofinality is
not obtained by truncating an arbitrary scale. Instead, use its
directedness to build an obedient sequence of the desired length,
interpolate on the original ideal, and then normalize the labels.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {J : Ideal I}
  {μ η θ σ τ ρ ν : Cardinal.{u}}

theorem directed_of_tcf (hr : ∀ i, (a i).IsRegular) (ht : τ.IsRegular)
    (h : HasTrueCofinality (frame a J) (length τ)) (hle : ν ≤ τ) :
    (frame a J).PointwiseStrictDirectedBelow ν := by
  obtain ⟨s⟩ := strict_scale_of_tcf hr h ht
  intro X hx g
  choose r hd using fun x => s.cofinal (g x)
  obtain ⟨z,hz⟩ := strict_bound ht (hx.trans_le hle) r
  exact ⟨s.seq z,fun x => (frame a J).eventuallyLe_eventuallyPointwiseLt_trans
    (hd x) (s.increasing (hz x))⟩

/-- Every regular cardinal strictly above the base and at most the
represented cardinal has a representation of the same kind. Neither the
size cutoff nor the completeness parameter has to be regular here. -/
theorem GammaRepresentable.no_holes (h : GammaRepresentable μ θ σ τ)
    (hν : ν.IsRegular) (hl : μ < ν) (hu : ν ≤ τ) :
    GammaRepresentable μ θ σ ν := by
  obtain ⟨hm,_,ht,I,a,J,hi,_,hr,hp,hb,hj,hc,he,h,_⟩ := h
  have him : #I < μ := by
    by_contra! hn
    exact hj (J.subset_small J.empty_small fun i _ => (hn.not_gt ((hp i).trans (hb i))).elim)
  obtain ⟨b,hr',hle,he',htcf⟩ := OrdinalProduct.profile_of_directed hm him hr hb hj he
    hν hl (directed_of_tcf hr ht h hu)
  exact (GammaRepresentable.of_product hm (min_le_right θ μ) (lt_min hi him)
    hr' (fun i => (hle i).trans_lt (hb i)) hj hc he' hν htcf).mono (min_le_left _ _) le_rfl

/-- Strict inequality avoids assuming that the supremum is attained. -/
theorem GammaRepresentable.of_lt_pp (hν : ν.IsRegular) (hl : μ < ν)
    (hu : ν < ppGammaStrict μ θ σ) : GammaRepresentable μ θ σ ν := by
  by_contra hn
  exact hu.not_ge (csSup_le' (s := {τ | GammaRepresentable μ θ σ τ}) fun τ h =>
    le_of_not_gt fun hlt => hn (GammaRepresentable.no_holes h hν hl hlt.le))

/-- A successor endpoint is included even if the premise only gives a
bound on the supremum. No corresponding assertion is made for regular
limit cardinals. -/
theorem gammaRepresentable_succ_target_iff (hm : μ.IsSingular) (hl : μ ≤ ν) :
    GammaRepresentable μ θ σ (Order.succ ν) ↔ ν < ppGammaStrict μ θ σ := by
  refine ⟨fun h => (Order.lt_succ _).trans_le h.le_pp, fun h => ?_⟩
  by_contra hn
  apply h.not_ge
  exact csSup_le' (s := {τ | GammaRepresentable μ θ σ τ}) fun _ hw =>
    le_of_not_gt fun hlt => hn (GammaRepresentable.no_holes hw
      (isRegular_succ (hm.aleph0_le.trans hl)) (hl.trans_lt (Order.lt_succ _))
      (Order.succ_le_of_lt hlt))

/-- Inverse monotonicity of the whole set of representable cardinals,
not merely its supremum. Here θ ≤ η is the parameter convention for
representability at the smaller base. -/
theorem GammaRepresentable.inverse_mono (h : GammaRepresentable μ θ σ τ)
    (hη : η.IsSingular) (hθ : θ ≤ η) (hrθ : θ.IsRegular)
    (hlt : η < μ) (hu : μ ≤ ppGammaStrict η θ σ) :
    GammaRepresentable η θ σ τ := by
  obtain ⟨_,_,ht,I,a,J,hi,_,hr,_,hb,hj,hc,he,h,_⟩ := h
  let S := {i | η < a i}
  obtain ⟨hk,hk'⟩ := restrict_tcf hr hj ht h (S := S) (he η hlt)
  exact GammaRepresentable.closed (a := fun i : S => a i.val) hη hθ hrθ
    ((mk_subtype_le _).trans_lt hi) hk (complete_restrict hc S)
    (fun i => GammaRepresentable.of_lt_pp (hr _) i.property ((hb _).trans_le hu)) ht hk'

theorem ppGammaStrict_inverse_mono (hη : η.IsSingular) (hθ : θ ≤ η)
    (hrθ : θ.IsRegular) (hlt : η < μ) (hu : μ ≤ ppGammaStrict η θ σ) :
    ppGammaStrict μ θ σ ≤ ppGammaStrict η θ σ :=
  csSup_le' fun _ h => (GammaRepresentable.inverse_mono h hη hθ hrθ hlt hu).le_pp

/-- No holes also holds in the original inclusive-size convention. -/
theorem GammaRep.no_holes (h : GammaRep μ ρ σ τ) (hm : μ.IsSingular) (hs : ρ < μ)
    (hν : ν.IsRegular) (hl : μ < ν) (hu : ν ≤ τ) : GammaRep μ ρ σ ν :=
  (gammaRepresentable_succ_iff hm hs).mp
    (((gammaRepresentable_succ_iff hm hs).mpr h).no_holes hν hl hu)

theorem Represented.no_holes (h : Represented μ ρ τ) (hm : μ.IsSingular) (hs : ρ < μ)
    (hν : ν.IsRegular) (hl : μ < ν) (hu : ν ≤ τ) : Represented μ ρ ν :=
  (gammaRepresentable_aleph0_iff hm hs).mp
    (((gammaRepresentable_aleph0_iff hm hs).mpr h).no_holes hν hl hu)

/-- The inclusive parameter version: its strict cutoff is ρ⁺ and hence
regular when ρ is infinite. -/
theorem ppGamma_inverse_mono (hm : μ.IsSingular) (hη : η.IsSingular)
    (hρ : ℵ₀ ≤ ρ) (hs : ρ < η) (hlt : η < μ) (hu : μ ≤ ppGamma η ρ σ) :
    ppGamma μ ρ σ ≤ ppGamma η ρ σ := by
  rw [← ppGammaStrict_succ hm (hs.trans hlt),← ppGammaStrict_succ hη hs]
  rw [← ppGammaStrict_succ hη hs] at hu
  exact ppGammaStrict_inverse_mono hη (Order.succ_le_of_lt hs) (isRegular_succ hρ) hlt hu

/-- The least possible target is always representable. Take the
bounded ideal on a cofinal family of cf μ many regular factors,
then interpolate inside that same product at μ⁺. -/
theorem GammaRepresentable.succ (hm : μ.IsSingular)
    (hlo : σ ≤ μ.ord.cof) (hhi : μ.ord.cof < θ) :
    GammaRepresentable μ θ σ (Order.succ μ) := by
  classical
  obtain ⟨S,a,hs,ha,_⟩ := singular_factors hm
  have h0 := aleph0_pos.trans_le hm.aleph0_le
  let J := boundedTags a h0
  have hj := ha.boundedTags_proper h0
  have he : ∀ ρ < μ, J.Eventually fun i => ρ < a i :=
    fun ρ hρ => ⟨ρ,hρ,fun _ h => le_of_not_gt h⟩
  have hd : (frame a J).PointwiseStrictDirectedBelow μ := by
    intro X hx g
    change X → Section a at g
    have coord (i) : ∃ b : Point (a i), #X < a i → ∀ x, g x i < b := by
      by_cases h : #X < a i
      · obtain ⟨b,hb⟩ := strict_bound (ha.regular i) h (fun x => g x i)
        exact ⟨b,fun _ => hb⟩
      exact ⟨Ordinal.ToType.mk ⟨0,(ha.regular i).ord_pos⟩,fun hn => (h hn).elim⟩
    choose b hb using coord
    exact ⟨b,fun x => J.eventually_mono (he _ hx) fun i h =>
      ⟨(hb i h x).le,(hb i h x).not_ge⟩⟩
  have ht := isRegular_succ hm.aleph0_le
  have hi := hs.trans_lt hm.cof_ord_lt
  obtain ⟨b,hr,hb,he',htcf⟩ := OrdinalProduct.profile_of_directed hm hi
    ha.regular ha.below hj he ht (Order.lt_succ _)
    (pointwiseStrictDirectedBelow_succ_of_isSingular hm hd)
  exact (GammaRepresentable.of_product hm (min_le_right θ μ) (lt_min (hs.trans_lt hhi) hi)
    hr (fun i => (hb i).trans_lt (ha.below i)) hj (boundedTags_complete h0 hlo)
    he' ht htcf).mono (min_le_left _ _) le_rfl

theorem gammaRepresentable_nonempty_iff (hm : μ.IsSingular) :
    (∃ τ, GammaRepresentable μ θ σ τ) ↔ σ ≤ μ.ord.cof ∧ μ.ord.cof < θ :=
  ⟨fun ⟨_,h⟩ => h.cof_bounds,
   fun h => ⟨_,GammaRepresentable.succ hm h.1 h.2⟩⟩

theorem ppGammaStrict_lower (hm : μ.IsSingular)
    (hlo : σ ≤ μ.ord.cof) (hhi : μ.ord.cof < θ) :
    Order.succ μ ≤ ppGammaStrict μ θ σ :=
  (GammaRepresentable.succ hm hlo hhi).le_pp


end InfinitaryCombinatorics.PCF
