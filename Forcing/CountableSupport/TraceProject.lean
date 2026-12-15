import TraceSeed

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

variable {ω χ I N W α B R b D V E p m : M.Domain}

/-- Project a request restricted to N. The projection is dense on
the trace even if E has no extensions below conditions outside N. -/
theorem project_trace (hull : Hsub_d pairs ω χ I N) (an : M.mem α N)
    (row : Row_stage_d M α B R b) (L : Cond_order_d M D V D)
    (link : Row_link_d pairs α B R D V) (closed : RefinesIn M D V N)
    (dn : M.mem D N) (pd : M.mem p D) (pn : M.mem p N) (dense : TraceDense_d M D V N E)
    {Y T} (cut : ∀ s, M.mem s Y ↔ M.mem s N ∧ M.mem s E ∧ M.mem s D)
    (proj : Prj_set_d M B R D V Y p T) : TraceDense_d M B R N T := by
  have self a (ha : M.mem a B) : M.IsRestrictionOf pairs a a α :=
    ⟨(row.rows a ha).graph, fun i s => ⟨fun hs => ⟨(row.rows a ha).domain i s hs, hs⟩, And.right⟩⟩
  intro u ub un
  have nz a (h : M.mem a B) : a ≠ B := fun eq => KP.mem_irrefl_d kp B (eq ▸ h)
  by_cases cmp : Cmp_d M D V D u p
  · obtain_dep ⟨v, vu, vp⟩ := cmp
    obtain_dep ⟨r, rn, rd, ru, rp⟩ := closed D u p (fun _ h => h) dn (link.mem u ub) un pd pn
      ⟨v, vu.1, vu.2.2, vp⟩
    obtain_dep ⟨s, sd, sn, se, sr⟩ := dense r rd rn
    obtain_dep ⟨a, ab, rest⟩ := link.restrict s sd
    obtain_dep ⟨hw, reg, _, hh, _, _, _, _, _, model, sub, elem⟩ := hull
    have aN := selem_restriction_l zf hw reg.isLimitOrdinal hh model.2 sub elem an sn rest
    refine ⟨a, ab, aN, (proj.2 a ab).mpr ⟨nz a ab, .inr ⟨s, sd, (cut s).mpr ⟨sn, se, sd⟩,
      L.trans s r p sd rd pd sr rp, ?_⟩⟩, link.mono s u a u sd (link.mem u ub) rest (self u ub)
        (L.trans s r u sd rd (link.mem u ub) sr ru)⟩
    exact fun x hx sx => link.mono s x a x sd (link.mem x hx) rest (self x hx) sx
  exact ⟨u, ub, un, (proj.2 u ub).mpr ⟨nz u ub, .inl cmp⟩, row.order.refl u ub⟩

/-- A master meeting requests in the larger hull suffices to
reflect trace density into any of its quotient generics. -/
theorem trace_quotient (hull : Hsub_d pairs ω χ I N) {κ P} (outer : Hsub_d pairs ω κ P W)
    (sub : M.MemberSubset N W) (an : M.mem α N) (bn : M.mem B N) (rn : M.mem R N)
    (dn : M.mem D N) (vn : M.mem V N) (closed : RefinesIn M D V N)
    (row : Row_stage_d M α B R b) (L : Cond_order_d M D V D)
    (link : Row_link_d pairs α B R D V) {U} (gen : Generic_d M B R B U) (gm : U m)
    (master : TraceMaster_d M B R N W m)
    {Y} (yw : M.mem Y W) (cut : ∀ s, M.mem s Y ↔ M.mem s N ∧ M.mem s E ∧ M.mem s D)
    (dense : TraceDense_d M D V N E) (pn : M.mem p N) (hp : Active M B D V U p) :
    ∃ s, M.mem s N ∧ Active M B D V U s ∧ Entry_d M s p V ∧ M.mem s E := by
  obtain_dep ⟨hw, reg, _, hh, _, _, _, _, _, model, incl, elem⟩ := outer
  obtain_dep ⟨⟨T, tw, proj⟩, _⟩ := selem_prj_set_l zf hw reg.isLimitOrdinal hh model.2 incl elem
    (sub B bn) (sub R rn) (sub D dn) (sub V vn) yw (sub p pn)
  obtain_dep ⟨u, _, ut, gu⟩ := trace_generic Z gen gm master tw
    (project_trace Z hull an row L link closed dn hp.1 pn dense cut proj)
  have ub := proj.1 u ut
  rcases ((proj.2 u ub).mp ut).2 with no | ⟨s, sd, se, sp, proj'⟩
  · obtain_dep ⟨a, ha, rest⟩ := link.restrict p hp.1
    have ga := (active_iff Z link gen hp.1 ha rest).mp hp
    obtain_dep ⟨c, gc, ca, cu⟩ := gen.directed a u ga gu
    have cb := (gen.proper c gc).1
    obtain_dep ⟨r, splice⟩ := row_splice_exists_l M zf α c p
    obtain ⟨rd, rp, rc⟩ := link.splice p a c r hp.1 rest cb ca splice
    have ru := L.trans r c u rd (link.mem c cb) (link.mem u ub) rc ((link.order c u cb ub).mpr cu)
    exact (no ⟨r, ⟨rd, fun h => KP.mem_irrefl_d kp D (h ▸ rd), ru⟩, rp⟩).elim
  obtain ⟨sn, hit, _⟩ := (cut s).mp se
  exact ⟨s, sn, ⟨sd, fun x hx sx => gen.upward u x gu hx (proj' x hx sx)⟩, sp, hit⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
