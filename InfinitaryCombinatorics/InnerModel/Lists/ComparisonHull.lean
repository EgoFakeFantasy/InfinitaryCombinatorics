import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseSpan
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreCondensation

/-! # Counting short mice below a comparison height

A single small collapse fixes the generating interval and every
chosen parameter. The Dodd–Jensen span theorem recovers every short
mouse of no greater height inside that same collapse, including ties.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


open YesMetaZFC.Model.Forcing.Internal
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {w χ μ r t T : M.Domain}

/-- The downward closure is simultaneous for all the mice of a small
transitive set. Keep the collapse for computing bounded tests there. -/
theoremₛ comparison_hull (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w χ)
    (next : M.IsHartogsNumber I μ χ) (rm : M.mem r μ)
    (tr : M.TransitiveSet T) (size : M.CardinalLessOrEqual I T χ) :
    ∃ B, M.TransitiveSet B ∧ M.CardinalLessOrEqual I B χ ∧ M.MemberSubset T B ∧
      M.MemberSubset r B ∧ (∃ ne, (rt_model_l B ne).Models KPi) ∧
      ∀ t, M.mem t T → Dj_short_d k w r t →
        ∀ s, Dj_short_d k w r s → Dj_height_le_d k w s t → M.mem s B := by
  let rows : Lr_formula :=
    ⟨3, dj_basis_layers_m .newest (.bound 1) (.bound 2), by simp -implicitDefEqProofs⟩
  let core : Lr_formula := ⟨2, dj_core_m .newest (.bound 1), by simp -implicitDefEqProofs⟩
  have lim := (ZFC.hartogs_regular_l I C hw inf next).isLimitOrdinal
  have ro := next.1.mem rm
  have small := (next.2 r ro).mp rm
  obtainₛ R, both := ⟪T ∪ r⟫
  have union : M.TransitiveSet R := fun x xr z zx => (both z).mpr
    (((both x).mp xr).imp (fun xt => tr x xt z zx) (fun a => ro.transitive x a z zx))
  obtain_dep ⟨U,basis⟩ := dj_basis_exists_l C hw next.1
  obtain_dep ⟨B,j,η,S,h,bc,em,su,fix⟩ := dj_parameter_hull_l C hw inf [rows,core] union
    (ZF.infinite_union_two_l I Z hw inf size small both) μ U
  have span := dj_span_l C hw h (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) basis lim su em
  have tfix x xt := fix x ((both x).mpr (.inl xt))
  have rfix x xr := fix x ((both x).mpr (.inr xr))
  have le : M.MemberSubset r η := fun x xr =>
    (h.mem_l Z hw (rfix x xr) em).mpr (next.1.transitive r rm x xr)
  refine ⟨B,h.trans,bc,fun x xt => h.src_l (tfix x xt),fun x xr => h.src_l (rfix x xr),
    ⟨h.ne_l,h.native⟩,?_⟩
  intro t ht short s hs lt
  have ts := span.capture (tfix t ht) (short.mono_l le)
  exact h.trans S (h.src_l su) s (span.closed ts (hs.mono_l le) lt)

/-- Retain the size bound on the transitive envelope, not just on
its subset of mouse codes. -/
theoremₛ comparison_envelope (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w χ)
    (next : M.IsHartogsNumber I μ χ) (rm : M.mem r μ)
    (short : Dj_short_d k w r t) :
    ∃ B, M.TransitiveSet B ∧ M.CardinalLessOrEqual I B χ ∧ M.mem t B ∧
      M.MemberSubset r B ∧ (∃ ne, (rt_model_l B ne).Models KPi) ∧
      ∀ s, Dj_short_d k w r s → Dj_height_le_d k w s t → M.mem s B := by
  have reg := ZFC.hartogs_regular_l I C hw inf next
  have wm := (next.2 w (hw.isOrdinal k)).mpr inf.2
  obtain_dep ⟨H,hh⟩ := ZF.h_exists_l I Z reg.isCardinal
  obtain_dep ⟨T,i,tc,im,_,ti⟩ := (hh t).mp ((short.mono_l (next.1.transitive r rm)).small_l
    C hw reg.isLimitOrdinal wm hh)
  obtain_dep ⟨_,ic⟩ := (next.2 i (next.1.mem im)).mp im
  obtain_dep ⟨B,tb,sz,sub,rb,model,all⟩ := comparison_hull C hw inf next rm tc.1
    (ZF.exists_compositionInjection Z I ti ic)
  exact ⟨B,tb,sz,sub t tc.2.1,rb,model,all t tc.2.1 short⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
