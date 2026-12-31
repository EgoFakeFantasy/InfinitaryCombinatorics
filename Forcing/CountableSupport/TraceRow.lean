import RowQuotient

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

/-- Realize every tree of the lifted hull by an active row of the
original hull. The pair is formed inside N, before taking the quotient. -/
theorem trace_row
    (hull : Hsub_d pairs ω χ I N) (an : M.mem α N)
    (tn : M.mem t N) (cn : M.mem C N) (dn : M.mem D N)
    (row : Row_stage_d M α B R b) (two : Two_step_d M B R B b A T L C S)
    (repr : Row_repr_d M α t C S D V) (link : Row_link_d pairs α B R D V)
    (gen : Generic_d M B R B U)
    (bn : M.mem B N) (rn : M.mem R N) (hn : M.mem A N)
    (master : Mstr_d M B R B N m) (gm : U m)
    {Q x : (later).Domain} (va : Qval_d M B R B U A Q)
    (xn : Ng_mem_d M B R B U N x) (hx : (later).mem x Q) :
    ∃ r a s, M.mem r N ∧ Active M B D V U r ∧ U a ∧ Row_append_d M α t a s r ∧
      Qval_d M B R B U s x := by
  obtain_dep ⟨u, un, vu⟩ := xn
  obtain_dep ⟨hw, reg, lt, hh, _, _, _, _, _, model, sub, elem⟩ := hull
  obtain_dep ⟨s, a, sn, na, sa, ga, vs⟩ :=
    ng_member_pick_l Z hw reg lt hh model.2 row.order gen sub elem bn rn bn un hn master gm vu va hx
  obtain_dep ⟨p, key, pa⟩ := sa
  obtain_dep ⟨s', a', key', sl, _⟩ := two.closed A two.root p pa
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M key key'
  have ha := gen.proper a ga
  obtain_dep ⟨y, ay⟩ := (pairs).total a s
  have yn := selem_kpair_closed_l Z hw reg lt hh model.2 sub elem na sn ay
  have mem := mem_force_entry_l row.order zf ha.1 (qval_name_l vs) ha.1
    (show Entry_d M s a A from ⟨p, key, pa⟩) (row.order.refl a ha.1)
  have yc := (two_step_mem_l two ay).mpr ⟨sl, ⟨ha.1, ha.2, row.top a ha.1⟩, mem⟩
  obtain_dep ⟨F, fn, hf, edge, _⟩ := selem_row_repr_l Z hw reg lt hh model.2 sub elem
    an tn cn dn two row.rows repr
  obtain_dep ⟨r, app⟩ := row_append_exists_l M kp α t a s
  have yr := (edge y r).mpr ⟨yc, a, s, ay, app⟩
  have nr := selem_entry_value_l pairs model.2 (ZF.h_transitive_l pairs zf hh) zf hw
    sub elem fn yn hf.1.1.1.2 yr
  have rd := hf.1.1.output_mem_of_pairMember yr
  exact ⟨r, a, s, nr, (active_iff Z link gen rd ha.1 ⟨(row.rows a ha.1).graph,
    row_append_prefix_l (KP.mem_irrefl_d kp α) (row.rows a ha.1) app⟩).mpr ga, ga, app, vs⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
