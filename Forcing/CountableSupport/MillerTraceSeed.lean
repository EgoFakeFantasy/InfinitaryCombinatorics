import MillerTraceData
import TracePreservation
import TraceSuccessor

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
theorem trace_seed_for {θ : UnarySchema 2} (spec : Definable.Ordered.{u} θ)
    (guide : Guides.{u} θ) (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema θ)) ρ δ F G)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V G) :
    LiftedTraceSuccessors Z ω b δ F G γ D V := by
  have sys := it.1
  obtain_dep ⟨f, fn, pick⟩ := step_selector Z (Definable.nameSchema θ) ρ δ F G b
  obtain_dep ⟨c, cw, _⟩ := zf_check_l M zf (sys.stages γ D V hd hv).base ω
  obtain_dep ⟨Y, count, seed⟩ := add_four Z hw
    (ZF.exists_inclusionInjection zf pairs (show M.MemberSubset ω ω from fun _ h => h)) f c F G
  refine ⟨Y, count, ?_⟩
  intro χ I N κ P W hull outer yn sub nw _ fn' gn _ w v lift closed
  obtain ⟨_, nf, nc, _⟩ := seed N yn
  intro α B R β D' V' an bn le succ hb hr hd' hv'
  have ad := (sys.conditions.2.2 α).mpr ⟨B, hb⟩
  obtain_dep ⟨A,T,t,L,C,S,_,_,raw,pool,two,repr,_,_,_,hn,tn,cn,link⟩ :=
    read_presentation Z spec it hull fn nf pick bn succ hb hr hd' hv'
  have last := sys.links β γ D' V' D V hd' hv' hd hv le
  exact trace_successor_for Z guide enum onto hull an tn cn
    (hull_lookup Z hull sys.conditions.2.1 fn' bn hd') (sys.stages α B R hb hr)
    two repr link (hull_lookup Z hull sys.conditions.2.1 fn' an hb)
    (hull_lookup Z hull sys.relations.2.1 gn an hr) hn
    (hull_lookup Z hull sys.relations.2.1 gn bn hv') outer sub (sys.stages β D' V' hd' hv').order
    (refine_prefix Z last closed) nw pool lift ad hb hr cw nc raw

theorem miller_trace_seed (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema Miller.formula)) ρ δ F G)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V G) :
    LiftedTraceSuccessors Z ω b δ F G γ D V :=
  trace_seed_for Z Miller.ordered miller_guides enum onto hw it hd hv

end RowQuotient

end InfinitaryCombinatorics.CountableSupport
