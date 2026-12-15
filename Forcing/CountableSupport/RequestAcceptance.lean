import ContinuationTail

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

variable {α B R b D V N τ p q K W η : M.Domain}

/-- A fused condition meets a request whenever the prefix forces
membership of the selected quotient name in the checked request set. -/
theorem meets_request (row : Row_stage_d M α B R b) (O : Cond_order_d M D V D)
    (link : Row_link_d pairs α B R D V) (name : Name_d M B τ) (hq : M.mem q D)
    (rest : M.IsRestrictionOf pairs p q α) (quot : Row_quot_d pairs α B b D N K)
    (member : Mem_force_d M B R B p τ K)
    (lower : Row_quot_lower_d pairs α B R b D V N τ p q)
    (check : Check_d M b W η) (force : Mem_force_d M B R B p τ η)
    {U} (gen : Generic_d M D V D U) (gq : U q) : ∃ r, U r ∧ M.mem r W := by
  have gp := gen.upward q p gq (link.mem p member.1) (link.below q p hq rest)
  have gb := gen.upward p b gp (link.mem b row.base)
    ((link.order p b member.1 row.base).mpr (row.top p member.1))
  obtain_dep ⟨e, chk, full, inj⟩ := check_map_l O zf gen gb
  obtain_dep ⟨γ, gn⟩ := gname_exists_l zf (link.mem b row.base)
  obtain_dep ⟨G, gv⟩ := name_value_l (R := V) (z := D) (U := U) gn.1
  obtain_dep ⟨y, val⟩ := name_value_l (R := V) (z := D) (U := U) (row_name_l link name)
  have yes := row_quot_accept_l zf row.order O link name hq rest quot member gn lower
  obtain ⟨r, gr, rfl⟩ := (gname_value_l zf O gen gn gv e chk y).mp
    ((qval_mem_forcing_l O zf gen val gv).mp ⟨q, gq, yes⟩)
  have nt := check_name_l M (check_range_l M zf) row.base check
  have old := (row_mem_force_l zf row.order O link member.1 name nt).mp force
  exact ⟨r, gr, (image_member_l e inj full).mp
    ((qval_mem_forcing_l O zf gen val (chk W η check)).mp ⟨p, gp, old⟩)⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
