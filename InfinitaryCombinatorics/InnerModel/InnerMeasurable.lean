import InfinitaryCombinatorics.InnerModel.MeasuredLevel

/-! # Expressing the inner-model hypothesis by a sentence

The source witness of `Im_measurable_d` is an entire class presentation.
Normalize its measure and use its Jensen trace. Every target ordinal has
a source ordinal, so the transfer of the stage test below is exhaustive
even in externally ill-founded structures. In the other direction the
upstream theorem constructs a definable inner class satisfying all of ZFC.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
variable {N : Structure.{u}} {e : N.Domain → M.Domain}

private theoremₛ totalImage (Z : M.Models ZF) (W : N.Models ZF)
    (im : Im_d (N := N) (M := M) e) {κ U} (h : Dj_total_d κ U U) :
    Dj_total_d (e κ) (e U) (e U) := by
  let k := ZF.modelsKP Z
  let l := ZF.modelsKP W
  have lift {x} (m : Ja_member_d U x) : Ja_member_d (e U) (e x) := by
    obtain_dep ⟨a, A, oa, level, xa⟩ := m
    exact ⟨e a, e A, (KP.kp_ord_image_l l k e im.inj im.full).mp oa,
      level.image_l e im.inj im.full, im.mem_l.mpr xa⟩
  refine ⟨lift h.1, lift h.2.1, ?_⟩
  intro a X oa level
  obtain_dep ⟨b, rfl⟩ := im.ord a oa
  have ob := (KP.kp_ord_image_l l k e im.inj im.full).mpr oa
  obtain_dep ⟨Y, source⟩ := ja_value_exists_l (ZF.models_kpi_l W) U b
  obtain rfl := ja_value_unique_l (ZF.models_kpi_l Z)
    (source.image_l e im.inj im.full) level
  intro ky uy
  exact (dj_stage_image_iff_l l k e im.inj im.full ob source).mp
    (h.2.2 b Y ob source (im.mem_l.mp ky) (im.mem_l.mp uy))

variable (k : M.Models KP) in
set_predicate Measured / measured_m () in M using k, k.1 :=
  ⟪∃ w κ U, Formula.satisfies_isOmega_iff(w) ∧ w ∈ κ ∧
    Ja_member_d(U,κ) ∧ Ja_member_d(U,U) ∧
    ∀ a X, KP.ord0_sat_l(a) → Ja_value_d(U,a,X) → κ ∈ X → U ∈ X →
      dj_stage_read_l(κ,X,U)⟫

/-- An object-language witness for an inner model with a measurable. -/
def innerMeasurable : Sentence := ⟨measured_m, measured_m_freeClosed⟩

theoremₛ innerMeasurable_iff (Z : M.Models ZF) :
    M.SatisfiesSentence innerMeasurable ↔ Im_measurable_d Z := by
  rw [Structure.satisfiesSentence_iff]
  let k := ZF.modelsKP Z
  have read f := measured_sat_l k (⟨Fin.elim0, f⟩ : Env M 0)
  constructor
  · intro s
    obtain_dep ⟨w, κ, U, hw, wk, total⟩ := (read _).mp (s (fun _ => Classical.choice M.nonempty))
    exact Dj_total_d.inner_l Z hw wk (show Dj_total_d κ U U from total)
  · rintro ⟨P, i, C, cls, d, m⟩ f
    let W := ZFC.models_zf_l C
    have im := cls.inner_l
    obtain_dep ⟨w, V, hw, wd, t⟩ := measuredLevel C m
    obtain_dep ⟨ω, ho, _⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
    have eq := KP.kp_omega_image_eq_l (ZF.modelsKP W) k i im.inj im.full hw ho
    exact (read f).mpr ⟨ω, i d, i V, ho, eq ▸ im.mem_l.mpr wd, totalImage Z W im t⟩

end InfinitaryCombinatorics.DoddJensen
