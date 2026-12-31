import TraceExtension
import TraceDenseStep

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

noncomputable def guideEnv (T A w H u' : M.Domain) : Env M 5 :=
  ((((⟨fun _ => T, fun _ => T⟩ : Env M 1).push A).push w).push H).push u'

noncomputable def guideSchema : UnarySchema 5 := {
  code := closedₛ guide_m (.bound 4) (.bound 5) (.bound 3) (.bound 2) (.bound 1) .newest }

noncomputable def existsGuide : Formula 1 5 :=
  .existsE (.conj (.mem .newest (Definitional.Term.bound (3 : Fin 5)).weaken) guideSchema.code.erase)

/-- Factor-level sufficient condition for meeting projected requests
from an outer hull. The list H need not belong to the inner hull. -/
def Guides (θ : UnarySchema 2) : Prop :=
  ∀ (G : Structure.{u}) (z : G.Models ZFC) {ω χ I N A T S P H : G.Domain},
    Formula.satisfies ((((Definable.nilEnv (M := G) A).push T).push A).push S)
      θ.code.erase →
    Hsub_d (pairing z) ω χ I N → G.mem ω N → G.mem A N → G.mem P A → G.mem P N →
    (∀ i, G.mem i ω → ∀ Q, G.mem Q A → G.mem Q N →
      ∃ R, G.mem R A ∧ G.mem R N ∧ Entry_d G R Q T ∧ Solves_d G H i R) →
    ∃ q, G.mem q A ∧ Guide_d G A T ω H P q

theorem miller_guides : Guides.{u} Miller.formula := by
  intro G z ω χ I N A T S P H sat hull wn an hp pn dense
  obtain_dep ⟨w,hw,pos⟩ := (Miller.formula_iff z
    ((((Definable.nilEnv (M := G) A).push T).push A).push S)).mp sat
  have eq := Structure.IsOmega.eq_l z.1 hw hull.1
  subst w
  exact trace_guide z hull wn an pos hp pn dense

/-- The mixed name selected from the quotient need not be in N.
Its value is represented by an N-row separately in every generic. -/
theorem force_guide_for {θ : UnarySchema 2} (guide : Guides.{u} θ)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hull : Hsub_d pairs ω χ I N) (an : M.mem α N)
    (tn : M.mem t N) (cn : M.mem C N) (dn : M.mem D N)
    (row : Row_stage_d M α B R b) (two : Two_step_d M B R B b A T L C S)
    (repr : Row_repr_d M α t C S D V) (link : Row_link_d pairs α B R D V)
    (bn : M.mem B N) (rn : M.mem R N) (hn : M.mem A N) (vn : M.mem V N)
    (outer : Hsub_d pairs ω κ P W) (sub : M.MemberSubset N W)
    (O : Cond_order_d M D V D) (closed : RefinesIn M D V N)
    (master : TraceMaster_d M B R N W m)
    (seq : M.IsSetFunctionFromTo pairs E ω W)
    (req : ∀ i Y, Entry_d M i Y E → RequestIn_d M D V N Y)
    (lift : Hlift_d M ω δ F G b χ I N w v)
    (ad : M.mem α δ) (hb : Entry_d M α B F) (hr : Entry_d M α R G)
    (cw : Check_d M b ω c) (nc : M.mem c N)
    (raw : names (Definable.nameSchema θ) ρ B R b A T t)
    {X} (fn : M.IsSetFunctionFromTo pairs f ω X)
    (tags : ∀ i h, Entry_d M i h f → Labels_d M α t B L E i h)
    (name : Nseq_d M B b f H)
    (quot : Row_quot_d pairs α B b D N K) (nt : Name_d M B τ)
    (hit : Mem_force_d M B R B m τ K) (hu : Mem_force_d M B R B m u' A)
    (sel : ∀ s a, Row_pick_d (M := M) α B R b t D N τ s a → Eq_force_d M B R B a u' s)
    (env : ∀ i, Name_d M B ((guideEnv T A c H u').bound i)) :
    Forces_d M B R B existsGuide (guideEnv T A c H u') m := by
  have std := ordinary_master Z (refine_prefix Z link closed) sub master
  apply forces_countable_l row.order zf enum onto existsGuide
    (show existsGuide.FreeClosed from ⟨⟨rfl, rfl⟩, guideSchema.code.closed⟩) _ env std.1 std.2.1
  intro U gen gm η val
  have gb := gen.upward m b gm row.base (row.top m std.1)
  obtain_dep ⟨e, chk, full, inj⟩ := check_map_l row.order zf gen gb
  obtain_dep ⟨X', Y, inner, ng⟩ := lifted_trace Z row gen std gm lift ad an hb hr e chk
  have va : Qval_d M B R B U A (η.bound 3) := val 3
  have vt : Qval_d M B R B U T (η.bound 4) := val 4
  have vu : Qval_d M B R B U u' (η.bound 0) := val 0
  obtain_dep ⟨S', pos⟩ := factor_in_prefix Z row gen gb raw va vt
  have proj := project_labels Z row two repr seq req fn tags name gen e chk inj (val 1)
  obtain_dep ⟨x, vx⟩ := name_value_l (R := R) (z := B) (U := U) nt
  obtain_dep ⟨r, a, s, rd, rn', app, ga, _, vs⟩ :=
    row_select_value_l zf row two repr quot nt hit sel gen gm vx vu e chk
  obtain_dep ⟨_, _, y, yc, key⟩ := row_repr_decode_l zf row two repr rd (gen.proper a ga).1 app
  have sn : M.mem s N := by
    obtain_dep ⟨hw, reg, lt, hh, _, _, _, _, _, model, inc, elem⟩ := hull
    exact (row_repr_coords_mem_l Z hw reg lt hh model.2 inc elem an tn cn dn two row.rows
      repr yc ⟨a, s, key, app⟩ key rn').2
  have ez := preserves_zfc_l row.order Z gen
  obtain_dep ⟨q, hq, bound⟩ := guide _ ez (S := S') (H := η.bound 1) pos inner ((ng _).mpr ⟨c, nc, chk ω c cw⟩)
    ((ng _).mpr ⟨A, hn, va⟩)
    ((qval_mem_forcing_l row.order zf gen vu va).mp ⟨m, gm, hu⟩) ((ng _).mpr ⟨s, sn, vs⟩)
    (by
      intro j hj Q hQ Qn
      obtain_dep ⟨i, hi, rfl⟩ := (full ω j).mp hj
      obtain_dep ⟨z, hz, zn, le, good⟩ := trace_dense_step Z hull an tn cn dn row two repr
        link gen bn rn hn vn outer sub O closed master gm seq req va vt proj hi hQ ((ng Q).mp Qn)
      exact ⟨z, hz, (ng z).mpr zn, le, good⟩)
  have eq : e ω = η.bound 2 := qval_unique_l (chk ω c cw) (val 2)
  rw [eq] at bound
  refine (Formula.satisfies_exists_iff _ _).mpr ⟨q, (Formula.satisfies_conj_iff _ _ _).mpr
    ⟨(Formula.satisfies_mem_iff _ _ _).mpr hq, ?_⟩⟩
  exact (guide_sat_l _ ez.1 (η.push q) (.bound 4) (.bound 5) (.bound 3) (.bound 2)
    (.bound 1) .newest).mpr bound

theorem force_trace_guide (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hull : Hsub_d pairs ω χ I N) (an : M.mem α N)
    (tn : M.mem t N) (cn : M.mem C N) (dn : M.mem D N)
    (row : Row_stage_d M α B R b) (two : Two_step_d M B R B b A T L C S)
    (repr : Row_repr_d M α t C S D V) (link : Row_link_d pairs α B R D V)
    (bn : M.mem B N) (rn : M.mem R N) (hn : M.mem A N) (vn : M.mem V N)
    (outer : Hsub_d pairs ω κ P W) (sub : M.MemberSubset N W)
    (O : Cond_order_d M D V D) (closed : RefinesIn M D V N)
    (master : TraceMaster_d M B R N W m)
    (seq : M.IsSetFunctionFromTo pairs E ω W)
    (req : ∀ i Y, Entry_d M i Y E → RequestIn_d M D V N Y)
    (lift : Hlift_d M ω δ F G b χ I N w v)
    (ad : M.mem α δ) (hb : Entry_d M α B F) (hr : Entry_d M α R G)
    (cw : Check_d M b ω c) (nc : M.mem c N)
    (raw : names (Definable.nameSchema Miller.formula) ρ B R b A T t)
    {X} (fn : M.IsSetFunctionFromTo pairs f ω X)
    (tags : ∀ i h, Entry_d M i h f → Labels_d M α t B L E i h)
    (name : Nseq_d M B b f H)
    (quot : Row_quot_d pairs α B b D N K) (nt : Name_d M B τ)
    (hit : Mem_force_d M B R B m τ K) (hu : Mem_force_d M B R B m u' A)
    (sel : ∀ s a, Row_pick_d (M := M) α B R b t D N τ s a → Eq_force_d M B R B a u' s)
    (env : ∀ i, Name_d M B ((guideEnv T A c H u').bound i)) :
    Forces_d M B R B existsGuide (guideEnv T A c H u') m :=
  force_guide_for Z miller_guides enum onto hull an tn cn dn row two repr link bn rn hn vn
    outer sub O closed master seq req lift ad hb hr cw nc raw fn tags name quot nt hit hu sel env

end RowQuotient

end InfinitaryCombinatorics.CountableSupport
