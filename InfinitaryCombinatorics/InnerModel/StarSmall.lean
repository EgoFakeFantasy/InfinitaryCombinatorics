import InfinitaryCombinatorics.InnerModel.StarTests

/-! # Small families pass even the strong tests

A cutoff need not itself be in the corresponding row. We apply the
bounds in Baire space to the table of bounds on surviving points.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.Ideal
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w D κ N R F s t d b f g : M.Domain}

/-- The negation of eventual domination supplies strict wins after
each prescribed start, including in nonstandard models. -/
theoremₛ strictWin (hw : M.IsOmega w)
    (ff : M.IsSetFunctionFromTo I f w w) (gf : M.IsSetFunctionFromTo I g w w)
    (fail : ¬ Ev_le_d I w f g) {m} (mw : M.mem m w) :
    ∃ n a v, M.mem n w ∧ ¬ M.mem n m ∧ M.PairMember I n a f ∧
      M.PairMember I n v g ∧ M.mem v a := by
  apply Classical.byContradiction
  intro bad
  apply fail
  refine ⟨m, mw, ?_⟩
  intro n nw late a v na nv
  rcases (hw.isOrdinal K).compare_eq_l Z.1 (ff.output_mem_of_pairMember na)
    (gf.output_mem_of_pairMember nv) with e | l | l
  · exact Or.inr e
  · exact Or.inl l
  exact (bad ⟨n, a, v, nw, late, na, nv, l⟩).elim

theoremₛ smallMenger (hw : M.IsOmega w) (sp : M.IsFunctionSpace I N w w)
    (ad : AdSeq I w D κ R) (ord : M.IsOrdinal κ)
    (hd : Ev_d_d I w N d) (lt : M.mem κ d) (tm : M.mem t w) : StarRows I w N κ R s t := by
  intro P base F fn
  obtain_dep ⟨p, pp, _⟩ := base.1
  obtain_dep ⟨H, hn, reach⟩ := reachTable C hw sp ad fn
  obtainₛ Y, ran := ⟪ranₛ(H)⟫ via Z, hn
  have size := ZF.range_size_l I Z ord (ZF.exists_inclusionInjection Z I (fun _ h => h)) hn ran
  have sub : M.MemberSubset Y N := fun h m =>
    ((ran h).mp m).elim fun _ e => hn.output_mem_of_pairMember e
  obtain_dep ⟨g, gn, beat⟩ := ev_not_dominating_l I hd lt sub size
  refine ⟨p, pp, g, gn, ?_⟩
  intro i f e
  obtain_dep ⟨h, nh, ih⟩ := hn.2.2 i (fn.input_mem_of_pairMember e)
  obtain_dep ⟨n, a, v, nw, _, na, nv, va⟩ :=
    strictWin C hw ((sp g).mp gn) ((sp h).mp nh) (beat h ((ran h).mpr ⟨i, ih⟩)) tm
  obtain_dep ⟨x, xv, tail⟩ := reach i h ih n v nv
  exact ⟨fun _ => ⟨n, nw, a, x, na, tail,
    Or.inl (((hw.isOrdinal K).mem (((sp g).mp gn).output_mem_of_pairMember na)).transitive v va x xv)⟩,
    fun ht => (ht tm).elim⟩

theoremₛ smallHurewicz (hw : M.IsOmega w) (sp : M.IsFunctionSpace I N w w)
    (ad : AdSeq I w D κ R) (ord : M.IsOrdinal κ)
    (hb : Ev_b_d I w N b) (lt : M.mem κ b) (tm : ¬ M.mem t w) : StarRows I w N κ R s t := by
  intro P base F fn
  obtain_dep ⟨p, pp, _⟩ := base.1
  obtain_dep ⟨H, hn, reach⟩ := reachTable C hw sp ad fn
  obtainₛ Y, ran := ⟪ranₛ(H)⟫ via Z, hn
  have size := ZF.range_size_l I Z ord (ZF.exists_inclusionInjection Z I (fun _ h => h)) hn ran
  have sub : M.MemberSubset Y N := fun h m =>
    ((ran h).mp m).elim fun _ e => hn.output_mem_of_pairMember e
  obtain_dep ⟨g, gn, bound⟩ := ev_small_bound_l I hb lt sub size
  refine ⟨p, pp, g, gn, ?_⟩
  intro i f e
  obtain_dep ⟨h, nh, ih⟩ := hn.2.2 i (fn.input_mem_of_pairMember e)
  obtain_dep ⟨m, mw, late⟩ := bound h ((ran h).mpr ⟨i, ih⟩)
  refine ⟨fun ht => (tm ht).elim, fun _ => ⟨m, mw, ?_⟩⟩
  intro n nw ge
  obtain_dep ⟨v, _, nv⟩ := ((sp h).mp nh).2.2 n nw
  obtain_dep ⟨a, aw, na⟩ := ((sp g).mp gn).2.2 n nw
  obtain_dep ⟨x, xv, tail⟩ := reach i h ih n v nv
  refine ⟨a, x, na, tail, Or.inl ?_⟩
  exact (late n nw ge v a nv na).elim
    (fun va => ((hw.isOrdinal K).mem aw).transitive v va x xv) (fun e => e ▸ xv)

end InfinitaryCombinatorics.DoddJensen
