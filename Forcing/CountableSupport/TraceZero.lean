import TraceInduction
import SplitZero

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

variable {ω χ I N W b B R γ F T D V p X H J P : M.Domain}

include Z in
theorem trace_zero (zero : ∀ x, ¬ M.mem x b) (row : Row_stage_d M b B R b)
    (bn : M.mem b N) : TraceMaster_d M B R N W b := by
  refine ⟨row.base, fun E _ dense r hr => ?_⟩
  obtain_dep ⟨s, sb, sn, se, _⟩ := dense b row.base bn
  have eq := Z.1.eq_of_same_members s b (fun v => ⟨fun he => by
    obtain_dep ⟨i, t, code⟩ := (row.rows s sb).graph v he
    exact (zero i ((row.rows s sb).domain i t ⟨v, code, he⟩)).elim, fun h => (zero v h).elim⟩)
  subst s
  exact ⟨b, sb, sn, se, r, below_refl_l row.order hr.1 hr.2.1, hr.2.2⟩

theorem first_trace (zero : ∀ x, ¬ M.mem x b) (row : Row_stage_d M b B R b)
    (next : Row_stage_d M γ D V b) (bn : M.mem b N)
    (interval : TraceInterval_d pairs b B R b D V N W) (hp : M.mem p D) (pn : M.mem p N) :
    ∃ m, TraceMaster_d M D V N W m ∧ Entry_d M m p V := by
  have cut r : M.IsRestrictionOf pairs b r b := ⟨(row_empty_l M (α := b) zero).graph, fun i s =>
    iff_of_false (fun ⟨v, _, hv⟩ => zero v hv) (fun hx => zero i hx.1)⟩
  obtain_dep ⟨K, quot⟩ := row_quot_exists_l zf row.base b D N
  obtain_dep ⟨τ, ct, nt, _⟩ := zf_check_l M zf row.base p
  have refl := below_refl_l row.order row.base (fun eq => KP.mem_irrefl_d kp B (eq ▸ row.base))
  have mem := row_quot_check_l zf row.order row.base quot hp pn row.base (cut p) ct row.base refl.2.2
  obtain_dep ⟨m, good, pre, low⟩ := interval b τ K (trace_zero Z zero row bn) quot nt mem
  have dec : Row_dec_d pairs b B R b D N τ b p b τ :=
    ⟨hp, pn, row.base, cut p, ct, refl, eq_force_refl_l row.order zf row.base nt⟩
  have splice := row_splice_restore_l Z.1 (next.rows m good.1).graph (row_empty_l M (α := b) zero).graph pre.2
  exact ⟨m, good, low p b τ b dec refl m splice⟩

/-- The zero row already supplies density below p on the trace.
The later masters will handle these same requests without having
to preserve every real of a lifted hull. -/
theorem trace_options (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (zero : ∀ x, ¬ M.mem x b) (row : Row_stage_d M b B R b)
    (hull : Hsub_d pairs ω χ I N) (bn : M.mem b N) (hn : M.mem B N) (rn : M.mem R N)
    (power : M.IsPowerSetOf P ω) (trace : Traced M N b P)
    (splits : ∀ Y, M.mem Y N → InfiniteReal_d M ω Y → Split_d M ω Y X)
    (bg : M.mem b γ) (hb : Entry_d M b B F) (hr : Entry_d M b R T)
    (moves : SplitMoves Z ω b F T γ D V H p J N X)
    (closed : RefinesIn M B R N) :
    ∀ q, M.mem q D → M.mem q N → Entry_d M q p V → ∀ i,
      ∃ r, M.mem r D ∧ M.mem r N ∧ Entry_d M r q V ∧ SplitTask_d M ω H V p X J i r := by
  have master := ordinary_master Z closed (show M.MemberSubset N N from fun _ h => h)
    (trace_zero Z zero row bn)
  obtain_dep ⟨U, gen, gb⟩ := internal_generic_l row.order enum onto row.base master.2.1
  have keep := split_zero Z zero row hull hn rn power trace splits master U gen gb
  intro q qd qn qp i
  have active : Active M B D V U q := by
    refine ⟨qd, fun a ha _ => ?_⟩
    have eq := Z.1.eq_of_same_members a b (fun v => ⟨fun he => by
      obtain_dep ⟨j, t, code⟩ := (row.rows a ha).graph v he
      exact (zero j ((row.rows a ha).domain j t ⟨v, code, he⟩)).elim, fun h => (zero v h).elim⟩)
    exact eq.symm ▸ gb
  obtain_dep ⟨r, rn', ar, rq, task⟩ :=
    moves b B R bg bn hb hr b master U gen gb keep q active qn qp i
  exact ⟨r, ar.1, rn', rq, task⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
