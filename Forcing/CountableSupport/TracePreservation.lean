import TraceSplitting
import SplitSerial
import TraceZero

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

variable {ω A b δ F T γ D V : M.Domain}

/-- Uniform adjacent-step test. The parameter set is fixed before
the two hulls and the splitter. Only successors up to γ occur. -/
def TraceSuccessors (ω b F T γ : M.Domain) : Prop :=
  ∃ E, M.CardinalLessOrEqual pairs E ω ∧
    ∀ χ I N κ P W, Hsub_d pairs ω χ I N → Hsub_d pairs ω κ P W →
      M.MemberSubset E N → M.MemberSubset N W → M.mem N W →
      M.mem ω N → M.mem F N → M.mem T N → M.mem b N →
      AdjacentTrace Z F T b N W γ

/-- The adjacent test may use the actual lift and closure chosen during preparation. -/
def LiftedTraceSuccessors (ω b δ F T γ D V : M.Domain) : Prop :=
  ∃ E, M.CardinalLessOrEqual pairs E ω ∧
    ∀ χ I N κ P W, Hsub_d pairs ω χ I N → Hsub_d pairs ω κ P W →
      M.MemberSubset E N → M.MemberSubset N W → M.mem N W →
      M.mem ω N → M.mem F N → M.mem T N → M.mem b N →
      ∀ w v, Hlift_d M ω δ F T b χ I N w v → RefinesIn M D V N →
      AdjacentTrace Z F T b N W γ

/-- No induction hypothesis at any limit is needed from the caller. -/
theorem split_of_lifted_trace {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (fam : OmegaSplit_d M ω A)
    (rule : Row_rule_d pairs true ω φ ρ) (pr : Row_pr_rule_d pairs φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F T)
    (bg : M.mem b γ) (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (next : LiftedTraceSuccessors Z ω b δ F T γ D V) {U} (gen : Generic_d M D V D U) :
    Miller.CheckedAt Z (fun L _ => OmegaSplit_d L) ω A b D V U := by
  have sys := it.1
  have fin := sys.stages γ D V hd hv
  apply split_of_hits Z hw fin enum onto fam.1 _ gen
  intro W H K p J _ bits hp sch rich
  obtain_dep ⟨E, size, step⟩ := next
  obtain_dep ⟨f, refineIn⟩ := refine_seed Z hw D V
  obtain_dep ⟨P, power⟩ := ZF.exists_powerSet zf ω
  obtain_dep ⟨t, L, graph, pt⟩ := check_exists_l M Z.1 (check_ind_l M zf) (check_ops_l M zf) b P
  obtain_dep ⟨Y, count, seed⟩ := add_four Z hw size P L f γ
  obtain_dep ⟨χ, I, N, X, hull, inc, wn, fn, tn, bn, pn, _, xa, splits, w, v, lift, moves⟩ :=
    uniform_split_lift Z hw fam rule pr it hd hv bits hp rich sch count
  obtain ⟨en, hP, ln, hf, gn⟩ := seed N inc
  have closed := refineIn χ I N hull hf
  obtain_dep ⟨B, R, hb, hr⟩ := prefix_rows Z sys hd bg
  have row := sys.stages b B R hb hr
  have dn := hull_lookup Z hull sys.conditions.2.1 fn gn hd
  have le : M.MemberSubset b γ := fun t h => (sys.empty t h).elim
  have opts := trace_options Z enum onto sys.empty row hull bn
    (hull_lookup Z hull sys.conditions.2.1 fn bn hb) (hull_lookup Z hull sys.relations.2.1 tn bn hr)
    power ⟨hP, L, t, ln, graph, pt⟩ splits bg hb hr moves
    (refine_prefix Z (sys.links b γ B R D V hb hr hd hv le) closed)
  obtain_dep ⟨Q, _, seq, tasks⟩ := trace_split_graph Z fin.order closed dn hp pn opts
  obtain_dep ⟨Y', small, seed'⟩ := add_four Z hw hull.2.2.2.2.1 Q N γ X
  obtain_dep ⟨_, κ, H', W', _, _, _, _, outer, inc', ww, _⟩ :=
    row_iteration_pr_prepare_l Z hw rule pr it small
  obtain ⟨sub, qw, nw, _⟩ := seed' W' inc'
  have adj := step χ I N κ H' W' hull outer en sub nw wn fn tn bn w v lift closed
  have stage := trace_induction Z enum onto hull outer sub nw fn tn wn rule it hd hv closed adj
  obtain_dep ⟨m, master, mp⟩ := first_trace Z sys.empty row fin bn
    (stage gn b B R D V bn le hb hr hd hv) hp pn
  obtain_dep ⟨G, g, gm⟩ := internal_generic_l fin.order enum onto master.1
    (fun eq => KP.mem_irrefl_d kp D (eq ▸ master.1))
  have gp := g.upward m p gm hp mp
  exact ⟨X, G, xa, g, gp, trace_split_hits Z outer seq qw ww tasks master g gm gp⟩

theorem split_of_trace {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (fam : OmegaSplit_d M ω A)
    (rule : Row_rule_d pairs true ω φ ρ) (pr : Row_pr_rule_d pairs φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F T)
    (bg : M.mem b γ) (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (next : TraceSuccessors Z ω b F T γ) {U} (gen : Generic_d M D V D U) :
    Miller.CheckedAt Z (fun L _ => OmegaSplit_d L) ω A b D V U := by
  apply split_of_lifted_trace Z enum onto hw fam rule pr it bg hd hv _ gen
  obtain_dep ⟨E, size, step⟩ := next
  exact ⟨E, size, fun χ I N κ P W h o e s n w f t a _ _ _ _ =>
    step χ I N κ P W h o e s n w f t a⟩

end RowQuotient

end InfinitaryCombinatorics.CountableSupport
