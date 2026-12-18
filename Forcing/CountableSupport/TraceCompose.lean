import TraceLimit
import IntervalInduction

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

theorem trace_id (row : Row_stage_d M α B R b) : TraceInterval_d pairs α B R b B R N W :=
  interval_id Z (fun B R => TraceMaster_d M B R N W) (fun _ _ _ h => h.1) row

/-- Compose the strengthened intervals by projecting the old name
and transferring it back through the middle master. -/
theorem trace_comp (hull : Hsub_d pairs ω χ I N) (bn : M.mem β N) (ab : M.MemberSubset α β)
    (row : Row_stage_d M α B R b) (L : Cond_order_d M C S C)
    (first : Row_link_d pairs α B R C S) (last : Row_link_d pairs β C S D V)
    (left : TraceInterval_d pairs α B R b C S N W)
    (right : TraceInterval_d pairs β C S b D V N W) :
    TraceInterval_d pairs α B R b D V N W :=
  interval_comp Z (fun B R => TraceMaster_d M B R N W) (fun _ _ _ h => h.1)
    hull bn ab row L first last left right

end RowQuotient

end InfinitaryCombinatorics.CountableSupport
