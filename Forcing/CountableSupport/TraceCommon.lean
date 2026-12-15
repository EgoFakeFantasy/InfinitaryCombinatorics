import TraceForce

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

variable {ω α B R b A T t L C S D V N W E f H m : M.Domain}

variable {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U
variable {χ I κ P : M.Domain}

variable {δ F G w v τ K u' c : M.Domain} {ρ : Env M 0}

/-- Lift compatibility of evaluated labels using the actual common
extension in the two-step forcing, then the row representation. -/
theorem trace_common (row : Row_stage_d M α B R b)
    (two : Two_step_d M B R B b A T L C S) (repr : Row_repr_d M α t C S D V)
    (O : Cond_order_d M D V D) (gen : Generic_d M B R B U)
    {Q J : (later).Domain} (va : Qval_d M B R B U A Q) (vt : Qval_d M B R B U T J)
    {r a s p d z x y} (rd : M.mem r D) (pd : M.mem p D)
    (app : Row_append_d M α t a s r) (app' : Row_append_d M α t d z p)
    (ga : U a) (gd : U d) (vs : Qval_d M B R B U s x) (vz : Qval_d M B R B U z y)
    (cmp : Cmp_d later Q J Q x y) : Cmp_d M D V D r p := by
  obtain_dep ⟨_, _, j, jc, key⟩ := row_repr_decode_l zf row two repr rd (gen.proper a ga).1 app
  obtain_dep ⟨_, _, k, kc, key'⟩ := row_repr_decode_l zf row two repr pd (gen.proper d gd).1 app'
  obtain_dep ⟨v, vx, vy⟩ := cmp
  obtain_dep ⟨h, g, u, code, _, _, hj, hk⟩ := two_step_common_l row.order zf gen two
    (row_repr_order_l zf two row.rows repr O) va vt jc kc key key' ga gd vs vz vx.1 vx.2.2 vy
  obtain_dep ⟨_, _, edge, ord⟩ := row_repr_map_l zf two row.rows repr
  obtain_dep ⟨q, aq⟩ := row_append_exists_l M kp α t g u
  have hq := (edge h q).mpr ⟨hj.1, g, u, code, aq⟩
  have qd := (repr.conditions q).mpr ⟨h, hj.1, g, u, code, aq⟩
  exact ⟨q, ⟨qd, fun eq => KP.mem_irrefl_d kp D (eq ▸ qd),
    (ord h j q r hq ((edge j r).mpr ⟨jc, a, s, key, app⟩)).mpr hj.2.2⟩,
    (ord h k q p hq ((edge k p).mpr ⟨kc, d, z, key', app'⟩)).mpr hk.2.2⟩

theorem guide_value {s}
    (row : Row_stage_d M α B R b) (gen : Generic_d M B R B U) (gm : U m)
    (force : Forces_d M B R B guideSchema.code.erase ((guideEnv T A c H u').push s) m)
    {Q J o Y x y : (later).Domain}
    (va : Qval_d M B R B U A Q) (vt : Qval_d M B R B U T J)
    (vo : Qval_d M B R B U c o) (vh : Qval_d M B R B U H Y)
    (vu : Qval_d M B R B U u' x) (vs : Qval_d M B R B U s y) :
    Guide_d later Q J o Y x y := by
  let η := (guideEnv (M := later) J Q o Y x).push y
  have sat := (forcing_closed_truth_l zf row.order gen guideSchema.code.erase
    guideSchema.code.closed ((guideEnv T A c H u').push s) η
    (Fin.cases vs (Fin.cases vu (Fin.cases vh (Fin.cases vo (Fin.cases va (fun _ => vt))))))).mp
    ⟨m, gm, force⟩
  exact (guide_sat_l _ (extension_ext_l row.order zf gen) η (.bound 4) (.bound 5) (.bound 3)
    (.bound 2) (.bound 1) .newest).mp sat
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
