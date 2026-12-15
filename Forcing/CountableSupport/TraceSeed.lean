import TraceRequests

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

variable (M : Structure.{u}) in
set_predicate TraceBelow_d / traceBelow_m (V t s) in M :=
  ⟪∃ E p q, triple_sat_l(t, E, p, q) ∧ s ∈ E ∧ entry_sat_l(s, p, V) ∧ entry_sat_l(s, q, V)⟫

variable (M : Structure.{u}) in
set_predicate TracePick_d / tracePick_m (V t s) in M :=
  ⟪(∃ r, traceBelow_sat_l(V, t, r)) → traceBelow_sat_l(V, t, s)⟫

variable {ω N α B R D V W m : M.Domain}

/-- Closure under two-condition refinement in specified old sets.
Taking E = B gives common extensions. Taking p = q gives the
reflection of ordinary dense sets to the trace. -/
def RefinesIn (M : Structure.{u}) (B R N : M.Domain) : Prop :=
  ∀ E p q, M.MemberSubset E B → M.mem E N → M.mem p B → M.mem p N → M.mem q B → M.mem q N →
    (∃ r, M.mem r E ∧ Entry_d M r p R ∧ Entry_d M r q R) →
    ∃ r, M.mem r N ∧ M.mem r E ∧ Entry_d M r p R ∧ Entry_d M r q R

theorem refine_seed (hw : M.IsOmega ω) (D V : M.Domain) :
    ∃ f, ∀ χ I N, Hsub_d pairs ω χ I N → M.mem f N → RefinesIn M D V N := by
  obtain_dep ⟨κ, P, reg, lt, hh, dp⟩ := ZFC.h_cover_l pairs Z hw D
  have tr := ZF.h_transitive_l pairs zf hh
  have closed : PairClosed M P := fun _ _ _ hx hy xy => ZFC.h_kpair_l Z hw reg lt hh xy hx hy
  let φ : BinarySchema 1 := { code := closedₛ tracePick_m (.bound 2) (.bound 1) .newest }
  let η := (Definable.nilEnv D).push V
  have law t r : φ.denote η t r ↔ TracePick_d M V t r :=
    readₛ tracePick_sat_l M Z.1 ((η.push t).push r) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f, sel⟩ := select_class Z φ η _ law P (by
    intro t _
    by_cases ex : ∃ r, TraceBelow_d M V t r
    · obtain_dep ⟨r, hr⟩ := ex
      exact ⟨r, fun _ => hr⟩
    exact ⟨t, fun h => (ex h).elim⟩)
  refine ⟨f, fun χ I N hull fn E p q sub en pd pn qd qn ok => ?_⟩
  obtain_dep ⟨t, ht, key⟩ := inside_triple Z hull closed
    (show Inside M P N E from ⟨ZF.h_subsets_l pairs zf reg.isLimitOrdinal hh dp E sub, en⟩)
    (show Inside M P N p from ⟨tr D dp p pd, pn⟩) (show Inside M P N q from ⟨tr D dp q qd, qn⟩)
  obtain_dep ⟨r, rn, pick⟩ := Selects.lookup Z sel hull fn ht.2 ht.1
  obtain_dep ⟨s, hs⟩ := ok
  obtain_dep ⟨F, x, y, code, good⟩ := pick ⟨s, E, p, q, key, hs⟩
  obtain ⟨rfl, rfl, rfl⟩ := triple_inj_l M key code
  exact ⟨r, rn, good⟩

theorem refine_prefix (link : Row_link_d pairs α B R D V) (refineIn : RefinesIn M D V N) :
    RefinesIn M B R N := by
  rintro E p q sub en pb pn qb qn ⟨r, re, rp, rq⟩
  obtain_dep ⟨s, sn, se, sp, sq⟩ := refineIn E p q (fun x h => link.mem x (sub x h)) en
    (link.mem p pb) pn (link.mem q qb) qn ⟨r, re, (link.order r p (sub r re) pb).mpr rp,
      (link.order r q (sub r re) qb).mpr rq⟩
  exact ⟨s, sn, se, (link.order s p (sub s se) pb).mp sp, (link.order s q (sub s se) qb).mp sq⟩

include Z in
theorem ordinary_master (refineIn : RefinesIn M B R N) (sub : M.MemberSubset N W)
    (master : TraceMaster_d M B R N W m) : Mstr_d M B R B N m := by
  refine ⟨master.1, fun eq => KP.mem_irrefl_d kp B (eq ▸ master.1), fun E en d r hr => ?_⟩
  obtain_dep ⟨s, _, sn, se, cmp⟩ := master.2 E (sub E en) (by
    intro p pb pn
    obtain_dep ⟨q, qp, qe⟩ := d.2 p pb (fun eq => KP.mem_irrefl_d kp B (eq ▸ pb))
    obtain_dep ⟨t, tn, te, tp, _⟩ := refineIn E p p (fun x h => (d.1 x h).1) en pb pn pb pn
      ⟨q, qe, qp.2.2, qp.2.2⟩
    exact ⟨t, (d.1 t te).1, tn, te, tp⟩) r hr
  exact ⟨s, se, sn, cmp⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
