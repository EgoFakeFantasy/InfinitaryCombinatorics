import InfinitaryCombinatorics.InnerModel.Tables.JumpCardinal
import InfinitaryCombinatorics.InnerModel.Tables.Upper
import InfinitaryCombinatorics.InnerModel.PowerBound

/-! # Exactly when every table cofinality below the continuum is 𝔡 · κ -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Tables
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Combinatorics

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Product / product_m (w d c) in M using I :=
  ⟪∀ κ D t, Formula.satisfies_isCardinal_iff(κ) → w ⊆ κ → κ ⊆ c →
    Formula.satisfies_isPowerSet_iff(D,κ) → Formula.satisfies_isCardinal_iff(t) →
    (RowBound(w,D,t) ↔ d ⊆ t ∧ κ ⊆ t)⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w N d c κ D t : M.Domain}

theoremₛ lower (hw : M.IsOmega w) (sp : M.IsFunctionSpace I N w w)
    (cd : M.IsCardinal I d) (hd : Ev_d_d I w N d)
    (ck : M.IsCardinal I κ) (wk : M.MemberSubset w κ) (pow : M.IsPowerSetOf D κ)
    (ct : M.IsCardinal I t) (h : RowBound I w D t) : M.MemberSubset d t ∧ M.MemberSubset κ t := by
  have dt : M.MemberSubset d t := by
    rcases KP.ordinal_trichotomy_l K cd.1 ct.1 with eq | lt | td
    · exact eq ▸ fun _ m => m
    · exact ct.1.transitive d lt
    exact (hd.2 t td (dominatingOfRows C hw sp wk pow ct.1 h)).elim
  refine ⟨dt, ?_⟩
  rcases KP.ordinal_trichotomy_l K (hw.isOrdinal K) ck.1 with eq | lt | kw
  · subst κ
    exact ct.1.transitive w (dt w (ev_d_gt_omega_l I Z hw sp cd hd))
  · obtain_dep ⟨P, ps, blocks⟩ := blocksOfRows C hw wk pow ct.1 h
    have inf : M.IsInfiniteCardinal I w w :=
      ⟨ZF.omega_cardinal_l I Z hw, ZF.exists_inclusionInjection Z I (fun _ m => m)⟩
    have kt := transLE C (inclusionLower C hw inf ⟨ck, lt⟩ lt blocks) ps
    rcases KP.ordinal_trichotomy_l K ck.1 ct.1 with e | m | m
    · exact e ▸ fun _ h => h
    · exact ct.1.transitive κ m
    exact (ZF.cardinal_not_le_member_l I Z ck m kt).elim
  exact (KP.mem_irrefl_d K κ (wk κ kw)).elim

theoremₛ blocksAt (law : InclusionLaw I) (hw : M.IsOmega w)
    (sp : M.IsFunctionSpace I N w w) (cd : M.IsCardinal I d) (hd : Ev_d_d I w N d)
    (gap : Gap I w d c) (ck : M.IsCardinal I κ) (wk : M.MemberSubset w κ)
    (kc : M.MemberSubset κ c) (ct : M.IsCardinal I t)
    (dt : M.MemberSubset d t) (kt : M.MemberSubset κ t) : Blocks I κ w t := by
  have ww : M.CardinalLessOrEqual I w w := ZF.exists_inclusionInjection Z I (fun _ m => m)
  rcases KP.ordinal_trichotomy_l K (hw.isOrdinal K) ck.1 with eq | lt | kw
  · subst κ
    obtainₛ P, one := ⟪{w}⟫ via Z
    refine ⟨P, singletonBound C one (dt w (ev_d_gt_omega_l I Z hw sp cd hd)), ?_,
      fun Y sub _ => ⟨w, (one w).mpr rfl, sub⟩⟩
    intro Y yp
    obtain rfl := (one Y).mp yp
    exact ⟨fun _ m => m, ww⟩
  · have iw : M.IsInfiniteCardinal I w w := ⟨ZF.omega_cardinal_l I Z hw, ww⟩
    have lim := ZF.infiniteCardinal_isLimitOrdinal Z I hw iw.1
      ⟨ck, ZF.exists_inclusionInjection Z I wk⟩
    obtain_dep ⟨δ, cf⟩ := ZF.cofinality_exists_l I Z lim
    obtain_dep ⟨u, next⟩ := ZF.exists_hartogsNumber Z I κ
    have exactSize := law w κ w δ u hw ⟨ck, lt⟩ iw lt cf next
    have raise b (bt : M.MemberSubset b t) (h : Blocks I κ w b) : Blocks I κ w t := by
      obtain_dep ⟨P, size, blocks⟩ := h
      exact ⟨P, transLE C size (ZF.exists_inclusionInjection Z I bt), blocks⟩
    by_cases high : M.mem w δ
    · exact raise κ kt (exactSize.2 high).1
    have dw : M.MemberSubset δ w := by
      rcases KP.ordinal_trichotomy_l K cf.1.1 (hw.isOrdinal K) with e | m | m
      · exact e ▸ fun _ h => h
      · exact (hw.isOrdinal K).transitive δ m
      exact (high m).elim
    have kd : M.mem κ d := by
      rcases KP.ordinal_trichotomy_l K cd.1 ck.1 with e | m | m
      · exact (high (high_of_gap C hw sp cd hd ck (e ▸ fun _ h => h) kc cf gap)).elim
      · exact (high (high_of_gap C hw sp cd hd ck (ck.1.transitive d m) kc cf gap)).elim
      exact m
    have ut : M.MemberSubset u t := by
      rcases KP.ordinal_trichotomy_l K next.1 ct.1 with e | m | m
      · exact e ▸ fun _ h => h
      · exact ct.1.transitive u m
      exact (ZF.cardinal_not_le_member_l I Z ct (dt κ kd) ((next.2 t ct.1).mp m)).elim
    exact raise u ut (exactSize.1 dw).1
  exact (KP.mem_irrefl_d K κ (wk κ kw)).elim

theoremₛ productOfGap (law : InclusionLaw I) (hw : M.IsOmega w)
    (sp : M.IsFunctionSpace I N w w) (cd : M.IsCardinal I d)
    (hd : Ev_d_d I w N d) (gap : Gap I w d c) : Product I w d c := by
  intro k D t ck wk kc pow ct
  refine ⟨lower C hw sp cd hd ck wk pow ct, ?_⟩
  rintro ⟨dt, kt⟩
  obtain_dep ⟨H, dom, size⟩ := hd.1
  exact rowsOfBlocks C hw sp wk pow ⟨ct, ZF.exists_inclusionInjection Z I (fun i m => kt i (wk i m))⟩
    ⟨H, dom, transLE C size (ZF.exists_inclusionInjection Z I dt)⟩
    (blocksAt C law hw sp cd hd gap ck wk kc ct dt kt)

theoremₛ gapOfProduct (hw : M.IsOmega w) (sp : M.IsFunctionSpace I N w w)
    (cd : M.IsCardinal I d) (hd : Ev_d_d I w N d) (cc : M.IsCardinal I c)
    (prod : Product I w d c) : Gap I w d c := by
  obtain_dep ⟨B, intv⟩ := interval_exists C d c
  refine ⟨B, intv, ?_⟩
  refine Classical.byContradiction fun infinite => ?_
  have wd := ev_d_gt_omega_l I Z hw sp cd hd
  obtain_dep ⟨k, δ, ck, dk, kc, cf, dw⟩ := jumpCardinal C hw cc wd intv infinite
  obtainₛ D, pow := ⟪𝒫(k)⟫ via Z
  have wk := ck.1.transitive w (dk w wd)
  have h := (prod k D k ck wk kc pow ck).mpr ⟨dk, fun _ m => m⟩
  obtain_dep ⟨P, size, blocks⟩ := blocksOfRows C hw wk pow ck.1 h
  obtain_dep ⟨u, next⟩ := ZF.exists_hartogsNumber Z I k
  have uk := transLE C (inclusionJump C hw ck cf dw (dk w wd) next blocks) size
  exact KP.mem_irrefl_d K u ((next.2 u next.1).mpr uk)

end InfinitaryCombinatorics.DoddJensen.Tables
