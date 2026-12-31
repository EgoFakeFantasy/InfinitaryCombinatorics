import TraceRow
import TraceGuideFusion
import TraceNames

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

/-- Density on N descends to density on N[G], even for requests
belonging only to the outer hull. -/
theorem trace_dense_step
    (hull : Hsub_d pairs ω χ I N) (an : M.mem α N)
    (tn : M.mem t N) (cn : M.mem C N) (dn : M.mem D N)
    (row : Row_stage_d M α B R b) (two : Two_step_d M B R B b A T L C S)
    (repr : Row_repr_d M α t C S D V) (link : Row_link_d pairs α B R D V)
    (gen : Generic_d M B R B U)
    (bn : M.mem B N) (rn : M.mem R N) (hn : M.mem A N) (vn : M.mem V N)
    (outer : Hsub_d pairs ω κ P W) (sub : M.MemberSubset N W)
    (O : Cond_order_d M D V D) (closed : RefinesIn M D V N)
    (master : TraceMaster_d M B R N W m) (gm : U m)
    (seq : M.IsSetFunctionFromTo pairs E ω W)
    (req : ∀ i Y, Entry_d M i Y E → RequestIn_d M D V N Y)
    {Q J Z' : (later).Domain} (va : Qval_d M B R B U A Q) (vt : Qval_d M B R B U T J)
    {e : M.Domain → (later).Domain} (project : Projects Z α t B R E U e Z')
    {i} (hi : M.mem i ω) {x} (hx : (later).mem x Q) (xn : Ng_mem_d M B R B U N x) :
    ∃ v, (later).mem v Q ∧ Ng_mem_d M B R B U N v ∧ Entry_d later v x J ∧
      Solves_d later Z' (e i) v := by
  have std := ordinary_master Z (refine_prefix Z link closed) sub master
  obtain_dep ⟨r, a, s, nr, act, ga, app, vs⟩ :=
    trace_row Z hull an tn cn dn row two repr link gen bn rn hn std gm va xn hx
  obtain_dep ⟨Y, yw, iy⟩ := seq.2.2 i hi
  have h := req i Y iy
  have cut : TraceCut_d M N Y D Y :=
    fun u => ⟨fun hu => ⟨h.1 u hu, hu, h.2.1 u hu⟩, fun hu => hu.2.1⟩
  obtain_dep ⟨q, qn, aq, qr, qy⟩ := trace_quotient Z hull outer sub an bn rn dn vn closed
    row O link gen gm master yw cut h.2.2 nr act
  obtain_dep ⟨c, hc, p, z, key, ap⟩ := (repr.conditions q).mp aq.1
  have step := (two_step_mem_l two key).mp hc
  have pb := step.2.1.1
  have gp := (active_iff Z link gen aq.1 pb ⟨(row.rows p pb).graph,
    row_append_prefix_l (KP.mem_irrefl_d kp α) (row.rows p pb) ap⟩).mp aq
  obtain_dep ⟨v, vz⟩ := name_value_l (R := R) (z := B) (U := U)
    (show Name_d M B z from ⟨L, step.1, two.closed⟩)
  obtain_dep ⟨_, _, d, hd, key'⟩ := row_repr_decode_l zf row two repr act.1 (gen.proper a ga).1 app
  obtain_dep ⟨_, _, edge, ord⟩ := row_repr_map_l zf two row.rows repr
  have le := (ord c d q r ((edge c q).mpr ⟨hc, p, z, key, ap⟩)
    ((edge d r).mpr ⟨hd, a, s, key', app⟩)).mp qr
  have rel := ((two_step_le_l two hc hd key key').mp le).2
  obtain_dep ⟨hw, reg, lt, hh, _, _, _, _, _, model, inc, elem⟩ := hull
  have zn := (row_repr_coords_mem_l Z hw reg lt hh model.2 inc elem an tn cn dn two row.rows
    repr hc ⟨p, z, key, ap⟩ key qn).2
  refine ⟨v, (qval_mem_forcing_l row.order zf gen vz va).mp ⟨p, gp, step.2.2⟩, ⟨z, zn, vz⟩,
    (rel_force_truth_l row.order zf gen vz vs vt).mp ⟨p, gp, rel⟩, ?_⟩
  obtain_dep ⟨y, _, unique, mem⟩ := project i Y iy
  intro w iw
  rw [unique w iw]
  exact (mem v).mpr ⟨q, p, z, qy, gp, ap, vz⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
