import GuardedName
import SplitMaster
import TraceExtension
import LaverLiftedClub

/-! Force the simultaneous master and splitting requirements in a Laver extension. -/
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

variable {ω α β γ δ b B R C S D V A T P H K J Q L χ I N X Y W F E v w p q r s t
  a i j k n m f g h d u' y z : M.Domain}
variable {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U

theorem laver_in_prefix {ρ : Env M 0}
    (row : Row_stage_d M α B R b) (gen : Generic_d M B R B U)
    (gb : U b) (raw : names (Definable.nameSchema Laver.formula) ρ B R b A T t)
    {Q J : (later).Domain} (va : Qval_d M B R B U A Q) (vt : Qval_d M B R B U T J)
    {o} (ho : (later).IsOmega o) :
    ∃ S, TreeFactor.TreeOrder_d (M := later) Laver.test o Q J S := by
  obtain_dep ⟨_, _, nt, _, _, _, _, _, force⟩ :=
    (Definable.decode Z Laver.formula ρ B R b A T t).mp raw
  obtain_dep ⟨s, vs⟩ := name_value_l (R := R) (z := B) (U := U) nt
  let η := (((Definable.nilEnv (M := later) Q).push J).push Q).push s
  have sat := (forcing_closed_truth_l zf row.order gen Laver.formula.code.erase
    Laver.formula.code.closed ((((Definable.nilEnv B).push T).push A).push t) η
    (Fin.cases vs (Fin.cases va (Fin.cases vt (fun i => Fin.elim0 i))))).mp
    ⟨b, gb, force b row.base (gen.proper b gb).2⟩
  have ez := preserves_zfc_l row.order Z gen
  obtain_dep ⟨a, ha, pos⟩ := (TreeFactor.formula_iff ez Laver.test η).mp sat
  have eq := ez.1.eq_of_same_members a o (fun i => ⟨ha.2 _ ho.1 i, ho.2 _ ha.1 i⟩)
  subst a
  exact ⟨s, pos⟩

/-- Select in each prefix extension below the value of the mixed
name. This value has a representative in the lifted hull, even
when the mixed name itself is outside the original hull. -/
theorem force_guarded (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hull : Hsub_d pairs ω χ I N) (an : M.mem α N)
    (tn : M.mem t N) (cn : M.mem C N) (dn : M.mem D N)
    (row : Row_stage_d M α B R b) (two : Two_step_d M B R B b A T L C S)
    (repr : Row_repr_d M α t C S D V)
    (closed : PairClosed M W) (choose : Chooser Z baseSchema W b f) (fn : M.mem f N)
    (bn : Inside M W N B) (rn : Inside M W N R) (wn : Inside M W N ω)
    (master : Mstr_d M B R B N m) (keep : SplitMaster Z ω b B R N X m)
    {G c x μ τ} {ρ : Env M 0} (lift : Hlift_d M ω δ F G b χ I N w v)
    (ad : M.mem α δ) (hb : Entry_d M α B F) (hr : Entry_d M α R G)
    (cw : Check_d M b ω c) (nc : M.mem c N) (cx : Check_d M b X x) (ng : Ng_name_d M B N μ)
    (raw : names (Definable.nameSchema Laver.formula) ρ B R b A T t)
    (quot : Row_quot_d pairs α B b D N K) (nt : Name_d M B τ)
    (hit : Mem_force_d M B R B m τ K) (hu : Mem_force_d M B R B m u' A)
    (sel : ∀ s a, Row_pick_d (M := M) α B R b t D N τ s a → Eq_force_d M B R B a u' s)
    (env : ∀ i, Name_d M B ((guardedEnv c x A T μ u').bound i)) :
    Forces_d M B R B existsGuarded (guardedEnv c x A T μ u') m := by
  apply forces_countable_l row.order zf enum onto existsGuarded
    (show existsGuarded.FreeClosed from ⟨⟨rfl,rfl⟩,guardedSchema.code.closed⟩) _ env master.1 master.2.1
  intro U gen gm η val
  have gb := gen.upward m b gm row.base (row.top m master.1)
  obtain_dep ⟨e,chk,full,_⟩ := check_map_l row.order zf gen gb
  obtain_dep ⟨I',Y,inner,mem⟩ := lifted_trace Z row gen master gm lift ad an hb hr e chk
  have va : Qval_d M B R B U A (η.bound 3) := val 3
  have vt : Qval_d M B R B U T (η.bound 2) := val 2
  have vu : Qval_d M B R B U u' (η.bound 0) := val 0
  obtain_dep ⟨S',pos⟩ := laver_in_prefix Z row gen gb raw va vt inner.1
  obtain_dep ⟨C',base,club⟩ := lifted_club Z hull closed choose fn row gen bn rn wn e chk inner.1 pos
  obtain_dep ⟨u,vτ⟩ := name_value_l (R := R) (z := B) (U := U) nt
  obtain_dep ⟨r,a,s,rd,rn',app,ga,_,vs⟩ :=
    row_select_value_l zf row two repr quot nt hit sel gen gm vτ vu e chk
  obtain_dep ⟨_,_,y,yc,key⟩ := row_repr_decode_l zf row two repr rd (gen.proper a ga).1 app
  have sn : M.mem s N := by
    obtain_dep ⟨hw,reg,lt,hh,_,_,_,_,_,model,inc,elem⟩ := hull
    exact (row_repr_coords_mem_l Z hw reg lt hh model.2 inc elem an tn cn dn two row.rows
      repr yc ⟨a,s,key,app⟩ key rn').2
  have ez := preserves_zfc_l row.order Z gen
  obtain_dep ⟨q,below,ms,protect⟩ := Laver.guard_hull ez inner ((mem _).mpr ⟨c,nc,chk ω c cw⟩)
    ((mem _).mpr base) club (fun z hz => keep U gen gm e chk z ((mem z).mp hz))
    ((qval_mem_forcing_l row.order zf gen vu va).mp ⟨m,gm,hu⟩) ((mem _).mpr ⟨s,sn,vs⟩)
  have hw : η.bound 5 = e ω := qval_unique_l (val 5) (chk ω c cw)
  have hx : η.bound 4 = e X := qval_unique_l (val 4) (chk X x cx)
  have hy : η.bound 1 = Y := ez.1.eq_of_same_members _ _ (fun z =>
    (ng_value_l row.order zf gen ng (val 1) z).trans (mem z).symm)
  refine (Formula.satisfies_exists_iff _ _).mpr ⟨q,(Formula.satisfies_conj_iff _ _ _).mpr
    ⟨(Formula.satisfies_mem_iff _ _ _).mpr below.1,(guarded_read ez (η.push q)).mpr ?_⟩⟩
  change (_ ∧ Mstr_d _ (η.bound 3) (η.bound 2) (η.bound 3) (η.bound 1) q) ∧
    AllCharts_d _ (η.bound 5) (η.bound 3) (η.bound 1) (η.bound 4) q
  rw [hw,hx,hy]
  exact ⟨⟨below,ms⟩,protect⟩

end RowQuotient
end InfinitaryCombinatorics.CountableSupport
