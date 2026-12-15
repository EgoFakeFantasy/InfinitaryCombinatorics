import MillerTraceData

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

variable {δ F G w v τ K u' c : M.Domain} {ρ : Env M 0}

variable {γ : M.Domain}

/-- One fixed set of parameters for the entire iteration. We read
the selected presentation back at the actual successor, using
uniqueness of its predecessor and of both row functions. -/
theorem miller_trace_seed (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema Miller.formula)) ρ δ F G)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V G) :
    LiftedTraceSuccessors Z ω b δ F G γ D V := by
  have sys := it.1
  obtain_dep ⟨f, fn, pick⟩ := step_selector Z (Definable.nameSchema Miller.formula) ρ δ F G b
  obtain_dep ⟨c, cw, _⟩ := zf_check_l M zf (sys.stages γ D V hd hv).base ω
  obtain_dep ⟨Y, count, seed⟩ := add_four Z hw
    (ZF.exists_inclusionInjection zf pairs (show M.MemberSubset ω ω from fun _ h => h)) f c F G
  refine ⟨Y, count, ?_⟩
  intro χ I N κ P W hull outer yn sub nw _ fn' gn _ w v lift closed
  obtain ⟨_, nf, nc, _⟩ := seed N yn
  intro α B R β D' V' an bn le succ hb hr hd' hv'
  have bd := (sys.conditions.2.2 β).mpr ⟨D', hd'⟩
  have ad := (sys.conditions.2.2 α).mpr ⟨B, hb⟩
  have valid : ∃ y, Presentation (Definable.nameSchema Miller.formula) ρ F G b β y := by
    obtain_dep ⟨A, T, t, step, _, raw⟩ := decode_row Z hw Miller.ordered it succ hb hr hd' hv'
    obtain_dep ⟨L, C, S, pool, two, repr⟩ := step
    obtain_dep ⟨p, pc⟩ := (pairs).total t C
    obtain_dep ⟨y, yp⟩ := (pairs).total A p
    exact ⟨y, α, B, R, D', V', A, T, t, L, C, S, p, succ, hb, hr, hd', hv', raw,
      pool, two, repr, yp, pc⟩
  obtain_dep ⟨y, by', a, B', R', D'', V'', A, T, t, L, C, S, p, succ', hb', hr', hd'', hv'',
    raw, pool, two, repr, yp, pc⟩ := pick β bd valid
  have eq := Structure.SuccessorOf.predecessor_eq Z.1 (sys.conditions.1.mem ad) succ succ'
  subst a
  have bq := sys.conditions.2.1.2 α B' B hb' hb
  have rq := sys.relations.2.1.2 α R' R hr' hr
  have dq := sys.conditions.2.1.2 β D'' D' hd'' hd'
  have vq := sys.relations.2.1.2 β V'' V' hv'' hv'
  subst B' R' D'' V''
  obtain ⟨hn, pn⟩ := hull_coords Z hull (hull_lookup Z hull fn nf bn by') yp
  obtain ⟨tn, cn⟩ := hull_coords Z hull pn pc
  have link := sys.links α β B R D' V' hb hr hd' hv'
    ((sys.conditions.1.mem bd).transitive.memberSubset succ.predecessor_mem)
  have last := sys.links β γ D' V' D V hd' hv' hd hv le
  exact miller_trace_successor Z enum onto hull an tn cn
    (hull_lookup Z hull sys.conditions.2.1 fn' bn hd') (sys.stages α B R hb hr)
    two repr link (hull_lookup Z hull sys.conditions.2.1 fn' an hb)
    (hull_lookup Z hull sys.relations.2.1 gn an hr) hn
    (hull_lookup Z hull sys.relations.2.1 gn bn hv') outer sub (sys.stages β D' V' hd' hv').order
    (refine_prefix Z last closed) nw pool lift ad hb hr cw nc raw
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
