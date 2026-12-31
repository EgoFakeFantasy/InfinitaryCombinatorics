import TraceBack
import TraceState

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

/-- The adjacent step, with an arbitrary mixed name for the requested
quotient member. The new trace master has exactly the old prefix. -/
theorem trace_successor_for {θ : UnarySchema 2} (guide : Guides.{u} θ)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hull : Hsub_d pairs ω χ I N) (an : M.mem α N)
    (tn : M.mem t N) (cn : M.mem C N) (dn : M.mem D N)
    (row : Row_stage_d M α B R b) (two : Two_step_d M B R B b A T L C S)
    (repr : Row_repr_d M α t C S D V) (link : Row_link_d pairs α B R D V)
    (bn : M.mem B N) (rn : M.mem R N) (hn : M.mem A N) (vn : M.mem V N)
    (outer : Hsub_d pairs ω κ P W) (sub : M.MemberSubset N W)
    (O : Cond_order_d M D V D) (closed : RefinesIn M D V N)
    (nw : M.mem N W) (pool : Name_pool_d M B A t L)
    (lift : Hlift_d M ω δ F G b χ I N w v)
    (ad : M.mem α δ) (hb : Entry_d M α B F) (hr : Entry_d M α R G)
    (cw : Check_d M b ω c) (nc : M.mem c N)
    (raw : names (Definable.nameSchema θ) ρ B R b A T t) :
    TraceInterval_d pairs α B R b D V N W := by
  obtain_dep ⟨E, seq, req, cover⟩ := trace_schedule Z outer nw (sub D dn) O
  obtain_dep ⟨_, f, H, fn, tags, name⟩ := trace_labels Z row two seq t
  have nT := ((Definable.decode Z θ ρ B R b A T t).mp raw).1
  have nA : Name_d M B A := ⟨L, two.root, two.closed⟩
  have nz := check_name_l M (check_range_l M zf) row.base cw
  intro m τ K master quot nt hit
  obtain_dep ⟨u, ul, hu, sel⟩ := row_select_l zf row two pool repr quot nt hit
  have nu : Name_d M B u := ⟨L, ul, two.closed⟩
  let η := guideEnv T A c H u
  have env : ∀ i, Name_d M B (η.bound i) :=
    Fin.cases nu (Fin.cases name.1 (Fin.cases nz (Fin.cases nA (fun _ => nT))))
  have force := force_guide_for Z guide enum onto hull an tn cn dn row two repr link bn rn hn vn
    outer sub O closed master seq req lift ad hb hr cw nc raw fn tags name quot nt hit hu sel env
  have mb : Below_d M B R B m b := ⟨master.1, fun eq => KP.mem_irrefl_d kp B (eq ▸ master.1),
    row.top m master.1⟩
  obtain_dep ⟨s, j, sl, key, jc, guide⟩ :=
    two_step_witness_l row.order Z guideSchema η 3 env two pool mb force
  have ns : Name_d M B s := ⟨L, sl, two.closed⟩
  have le : Rel_force_d M B R B T m s u :=
    (force_entry_l Z.1 (η.push s) m .newest (.bound 1) (.bound 5)).mp
      ((forces_conj_l _ _ (η.push s) m).mp guide).1
  obtain_dep ⟨q, app⟩ := row_append_exists_l M kp α t m s
  have good := trace_back Z enum onto row two repr O seq req cover fn tags name cw nT nu jc key app guide
  have low := row_select_below_l zf row two repr nT nu ns master.1 le sel
  exact ⟨q, good, ⟨(row.rows m master.1).graph,
    row_append_prefix_l (KP.mem_irrefl_d kp α) (row.rows m master.1) app⟩,
    row_quot_lower_step_l zf row two repr link master.1 good.1 app low⟩

theorem miller_trace_successor (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hull : Hsub_d pairs ω χ I N) (an : M.mem α N)
    (tn : M.mem t N) (cn : M.mem C N) (dn : M.mem D N)
    (row : Row_stage_d M α B R b) (two : Two_step_d M B R B b A T L C S)
    (repr : Row_repr_d M α t C S D V) (link : Row_link_d pairs α B R D V)
    (bn : M.mem B N) (rn : M.mem R N) (hn : M.mem A N) (vn : M.mem V N)
    (outer : Hsub_d pairs ω κ P W) (sub : M.MemberSubset N W)
    (O : Cond_order_d M D V D) (closed : RefinesIn M D V N)
    (nw : M.mem N W) (pool : Name_pool_d M B A t L)
    (lift : Hlift_d M ω δ F G b χ I N w v)
    (ad : M.mem α δ) (hb : Entry_d M α B F) (hr : Entry_d M α R G)
    (cw : Check_d M b ω c) (nc : M.mem c N)
    (raw : names (Definable.nameSchema Miller.formula) ρ B R b A T t) :
    TraceInterval_d pairs α B R b D V N W :=
  trace_successor_for Z miller_guides enum onto hull an tn cn dn row two repr link bn rn hn vn
    outer sub O closed nw pool lift ad hb hr cw nc raw

end RowQuotient

end InfinitaryCombinatorics.CountableSupport
