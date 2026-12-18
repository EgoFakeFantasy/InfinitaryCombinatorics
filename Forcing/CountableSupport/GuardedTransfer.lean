import ChartCrossing
import GuardedForce

/-! From the protected last-coordinate name to splitting over the whole successor hull. -/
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

variable {ω α β γ δ b B R C S D V A T P H K J Q L χ I N X Y W F E v w p q r s t
  a i j k n m f g h d u' y z : M.Domain}
variable {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U

/-- The master obtained from the two-step lemma preserves the
specified splitter for all the infinite reals of the lifted hull,
including names mixed over different first-coordinate conditions. -/
theorem guarded_transfer {ρ : Env M 0} {μ c x}
    (hw : M.IsOmega ω) (hb : M.mem b ω)
    (row : Row_stage_d M α B R b) (fin : Row_stage_d M β D V b)
    (two : Two_step_d M B R B b A T L C S) (repr : Row_repr_d M α t C S D V)
    (raw : names (Definable.nameSchema Laver.formula) ρ B R b A T t)
    (pre : Forces_d M B R B (preord_m .newest (.bound 1)) (ord_env_l M A T) b)
    (read : ReadsHull Z ω b D V N P) (charts : HasCharts M ω α B b t D P N)
    (cw : Check_d M b ω c) (cx : Check_d M b X x) (ng : Ng_name_d M B N μ)
    (nu : Name_d M B u') (mb : M.mem m B)
    (app : Row_append_d M α t m s q) (master : Mstr_d M D V D N q)
    (force : Forces_d M B R B guardedSchema.code.erase ((guardedEnv c x A T μ u').push s) m) :
    SplitMaster Z ω b D V N X q := by
  intro G gen gq
  have nt := ((Definable.decode Z Laver.formula ρ B R b A T t).mp raw).1
  obtain_dep ⟨U,g,Q,J,H,va,vt,over,recover⟩ := recover_rows Z row two repr fin.order nt pre gen
  obtain_dep ⟨gm,z,vs,gz⟩ := (recover q m s master.1 mb app).mp gq
  have gb := g.upward m b gm row.base (row.top m mb)
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l row.order zf g gb
  have ez := preserves_zfc_l row.order Z g
  have omega := image_omega_l (hEN := ez.1) e inj full zf (internal_foundation_l row.order zf g) hw
    (fun Y => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) Y (e ω))
  obtain_dep ⟨S',pos⟩ := laver_in_prefix Z row g gb raw va vt omega
  obtain_dep ⟨Y,vy⟩ := name_value_l (R := R) (z := B) (U := U) ng.1
  obtain_dep ⟨u,vu⟩ := name_value_l (R := R) (z := B) (U := U) nu
  let η := (guardedEnv (M := extension_l M zf B R B U) (e ω) (e X) Q J Y u).push z
  have sat := (forcing_closed_truth_l zf row.order g guardedSchema.code.erase
    guardedSchema.code.closed ((guardedEnv c x A T μ u').push s) η
    (Fin.cases vs (Fin.cases vu (Fin.cases vy (Fin.cases vt (Fin.cases va
      (Fin.cases (chk X x cx) (fun _ => chk ω c cw)))))))).mp ⟨m,gm,force⟩
  exact split_by_readings Z fin read master gen gq fun _ hp hn rich =>
    chart_crossing Z row two repr gen g e chk full inj va over recover pos gz
      (guarded_read ez η |>.mp sat).2 (ng_value_l row.order zf g ng vy) charts hb hp hn rich

end RowQuotient
end InfinitaryCombinatorics.CountableSupport
