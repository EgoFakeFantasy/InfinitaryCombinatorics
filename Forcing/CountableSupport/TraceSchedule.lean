import TraceCut

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.SetTheory.Internal

variable {ω κ P W N D V : M.Domain}

variable (M : Structure.{u}) in
set_predicate RequestIn_d / requestIn_m (D V N Y) in M :=
  ⟪Y ⊆ N ∧ Y ⊆ D ∧ traceDense_sat_l(D, V, N, Y)⟫

/-- A schedule of trace requests in W. Every test in W contains
one scheduled test. Each scheduled test contains only old conditions. -/
theorem trace_schedule (outer : Hsub_d pairs ω κ P W)
    (nw : M.mem N W) (dw : M.mem D W) (O : Cond_order_d M D V D) :
    ∃ E, M.IsSetFunctionFromTo pairs E ω W ∧
      (∀ i Y, Entry_d M i Y E → RequestIn_d M D V N Y) ∧
      ∀ X, M.mem X W → TraceDense_d M D V N X →
        ∃ i Y, M.mem i ω ∧ Entry_d M i Y E ∧ M.MemberSubset Y X := by
  let ρ := (((Definable.nilEnv D).push D).push V).push N
  let φ : UnarySchema 3 := { code := closedₛ requestIn_m (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨C, sep⟩ := ZF.separation_exists_d zf φ ρ W
  have mem Y : M.mem Y C ↔ M.mem Y W ∧ RequestIn_d M D V N Y :=
    (sep Y).trans (and_congr Iff.rfl
      (readₛ requestIn_sat_l M Z.1 (ρ.push Y) (.bound 3) (.bound 2) (.bound 1) .newest))
  have cut X (xw : M.mem X W) (dense : TraceDense_d M D V N X) :
      ∃ Y, M.mem Y C ∧ M.MemberSubset Y X := by
    obtain_dep ⟨Y, yw, h⟩ := trace_cut Z outer nw xw dw
    refine ⟨Y, (mem Y).mpr ⟨yw, fun r hr => ((h r).mp hr).1, fun r hr => ((h r).mp hr).2.2, ?_⟩,
      fun r hr => ((h r).mp hr).2.1⟩
    intro p pd pn
    obtain_dep ⟨q, qd, qn, qx, qp⟩ := dense p pd pn
    exact ⟨q, qd, qn, (h q).mpr ⟨qn, qx, qd⟩, qp⟩
  obtain_dep ⟨A, ac, _⟩ := cut D dw (fun p pd pn => ⟨p, pd, pn, pd, O.refl p pd⟩)
  have sub : M.MemberSubset C W := fun x hx => ((mem x).mp hx).1
  obtain_dep ⟨f, hf⟩ := ZF.exists_inclusionInjection zf pairs sub
  obtain_dep ⟨g, hg⟩ := outer.2.2.2.2.1
  obtain_dep ⟨j, hj⟩ := ZF.exists_compositionInjection zf pairs hf hg
  obtain_dep ⟨E, seq, cover⟩ := ZF.injection_retract_l pairs zf hj (fun _ h => h) ac
  refine ⟨E, seq.mono_target_l pairs sub, fun _ Y iy => ((mem Y).mp (seq.output_mem_of_pairMember iy)).2, ?_⟩
  intro X xw dense
  obtain_dep ⟨Y, yc, yx⟩ := cut X xw dense
  obtain_dep ⟨i, hi, yi⟩ := hj.1.2.2 Y yc
  exact ⟨i, Y, hi, cover Y i yi, yx⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
