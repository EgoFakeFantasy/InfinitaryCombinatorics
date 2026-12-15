import TraceLimit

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

variable {ω χ I N W α B R b β C S D V : M.Domain}

theorem trace_id (row : Row_stage_d M α B R b) : TraceInterval_d pairs α B R b B R N W := by
  intro m τ K trace _ _ _
  have self p (hp : M.mem p B) : M.IsRestrictionOf pairs p p α :=
    ⟨(row.rows p hp).graph, fun i s => ⟨fun h => ⟨(row.rows p hp).domain i s h, h⟩, And.right⟩⟩
  refine ⟨m, trace, self m trace.1, fun r a v c dec _ w splice => ?_⟩
  obtain_dep ⟨rd, _, _, rest, _, ca, _⟩ := dec
  have eq := rest.eq Z.1 (self r rd)
  have same := row_splice_absorb_l Z.1 (row.rows m trace.1) splice
  subst a w
  exact ca.2.2

/-- Compose the strengthened intervals by projecting the old name
and transferring it back through the middle master. -/
theorem trace_comp (hull : Hsub_d pairs ω χ I N) (bn : M.mem β N) (ab : M.MemberSubset α β)
    (row : Row_stage_d M α B R b) (L : Cond_order_d M C S C)
    (first : Row_link_d pairs α B R C S) (last : Row_link_d pairs β C S D V)
    (left : TraceInterval_d pairs α B R b C S N W)
    (right : TraceInterval_d pairs β C S b D V N W) :
    TraceInterval_d pairs α B R b D V N W := by
  intro m τ K trace quot name hit
  obtain_dep ⟨hw, reg, _, hh, _, _, _, _, _, model, sub, elem⟩ := hull
  obtain_dep ⟨σ, K', f, F, ns, qs, proj, cf, app, sk, rel⟩ :=
    row_project_name_l zf hw reg.isLimitOrdinal hh model.2 sub elem bn ab row last quot name hit
  obtain_dep ⟨s, good, ms, low⟩ := left m σ K' trace qs ns sk
  obtain_dep ⟨g, gn⟩ := gname_exists_l zf (first.mem b row.base)
  have accept := row_quot_accept_l zf row.order L first ns good.1 ms qs sk gn low
  obtain_dep ⟨Q, qt, nt, tk⟩ := row_quot_transfer_l zf row L first good.1 ms proj cf quot name ns
    hit rel gn accept
  obtain_dep ⟨q, out, sq, final⟩ := right s τ Q good qt nt tk
  exact ⟨q, out, ms.comp_l sq ab, row_quot_lower_comp_l zf hw reg.isLimitOrdinal hh model.2
    sub elem bn ab row L first proj app name good.1 ms sq low final⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
