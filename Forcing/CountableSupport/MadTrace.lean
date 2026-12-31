import MadRequests
import TracePreservation

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Mad

open RowQuotient Miller YesMetaZFC.SetTheory.Internal

variable {ω A b δ F T γ D V H K p J W : M.Domain}

/-- Trace realization for positive rows. Both hulls and the proper
iteration induction are the original ones. In particular the induction
applies at internal limits of either countable or uncountable cofinality. -/
theorem trace_realization {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (fam : OneHit_d pairs ω A)
    (rule : Row_rule_d pairs true ω φ ρ) (pr : Row_pr_rule_d pairs φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F T)
    (bg : M.mem b γ) (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (next : LiftedTraceSuccessors Z ω b δ F T γ D V)
    (bits : Bits M W D V H K) (hp : M.mem p D) (sch : Schedule M ω J)
    (rich : Rich Z ω A D V H p) :
    ∃ X G, M.mem X A ∧ Generic_d M D V D G ∧ G p ∧
      ∀ k, M.mem k ω → ∃ r, G r ∧ SplitTask_d M ω H V p X J k r := by
  have sys := it.1
  have fin := sys.stages γ D V hd hv
  obtain_dep ⟨E, size, step⟩ := next
  obtain_dep ⟨R, count, rows⟩ := sections Z hw D H
  obtain_dep ⟨E', both⟩ := KP.exists_unionOfTwo kp E R
  have small := ZF.countable_union_two_l pairs zf hw size count both
  obtain_dep ⟨f, refineIn⟩ := refine_seed Z hw D V
  obtain_dep ⟨Y, bound, seed⟩ := add_four Z hw small D p f γ
  obtain_dep ⟨_, χ, I, N, w, v, _, _, hull, inc, wn, fn, tn, _, bn, _, _, lift, _⟩ :=
    row_iteration_pr_prepare_l Z hw rule pr it bound
  obtain ⟨en, dn, pn, hf, gn⟩ := seed N inc
  have closed := refineIn χ I N hull hf
  have rn : M.MemberSubset R N := fun a h => en a ((both a).mpr (.inr h))
  obtain_dep ⟨X, xa, opts⟩ := mad_requests Z hw fam bits hp pn rich hull.2.2.2.2.1 rn rows closed sch
  obtain_dep ⟨Q, _, seq, tasks⟩ := trace_split_graph Z fin.order closed dn hp pn opts
  obtain_dep ⟨Y', cnt, seed'⟩ := add_four Z hw hull.2.2.2.2.1 Q N γ X
  obtain_dep ⟨_, κ, H', W', _, _, _, _, outer, inc', ww, _⟩ :=
    row_iteration_pr_prepare_l Z hw rule pr it cnt
  obtain ⟨sub, qw, nw, _⟩ := seed' W' inc'
  have adj := step χ I N κ H' W' hull outer (fun a h => en a ((both a).mpr (.inl h)))
    sub nw wn fn tn bn w v lift closed
  have stage := trace_induction Z enum onto hull outer sub nw fn tn wn rule it hd hv closed adj
  obtain_dep ⟨B, S, hb, hr⟩ := prefix_rows Z sys hd bg
  have le : M.MemberSubset b γ := fun t h => (sys.empty t h).elim
  obtain_dep ⟨m, master, mp⟩ := first_trace Z sys.empty (sys.stages b B S hb hr) fin bn
    (stage gn b B S D V bn le hb hr hd hv) hp pn
  obtain_dep ⟨G, g, gm⟩ := internal_generic_l fin.order enum onto master.1
    (fun eq => KP.mem_irrefl_d kp D (eq ▸ master.1))
  have gp := g.upward m p gm hp mp
  exact ⟨X, G, xa, g, gp, trace_split_hits Z outer seq qw ww tasks master g gm gp⟩

end Mad

end InfinitaryCombinatorics.CountableSupport
