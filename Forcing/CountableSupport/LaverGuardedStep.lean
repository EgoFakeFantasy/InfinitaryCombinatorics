import GuardedTransfer
import SplitInterval

/-! A Laver successor with the old prefix and the old splitter. -/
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

/-- Adjacent splitting-preserving proper iteration lemma for the
Laver factor. The prefix is fixed and the quotient argument is an
arbitrary name forced to be in the quotient of the hull. -/
theorem laver_guarded_step (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hull : Hsub_d pairs ω χ I N) (an : M.mem α N)
    (tn : M.mem t N) (cn : M.mem C N) (dn : M.mem D N)
    (row : Row_stage_d M α B R b) (fin : Row_stage_d M β D V b)
    (two : Two_step_d M B R B b A T L C S) (pool : Name_pool_d M B A t L)
    (repr : Row_repr_d M α t C S D V) (link : Row_link_d pairs α B R D V)
    (closed : PairClosed M W) (choose : Chooser Z baseSchema W b f) (fn : M.mem f N)
    (bn : Inside M W N B) (rn : Inside M W N R) (wn : Inside M W N ω)
    {G c} {ρ : Env M 0} (lift : Hlift_d M ω δ F G b χ I N w v)
    (ad : M.mem α δ) (hb : Entry_d M α B F) (hr : Entry_d M α R G)
    (cw : Check_d M b ω c) (nc : M.mem c N) (zero : M.mem b ω)
    (raw : names (Definable.nameSchema Laver.formula) ρ B R b A T t)
    (read : ReadsHull Z ω b D V N P) (charts : HasCharts M ω α B b t D P N) :
    SplitInterval Z ω α B R b D V N X := by
  have pre : Forces_d M B R B (preord_m .newest (.bound 1)) (ord_env_l M A T) b := by
    obtain_dep ⟨A',T',t',_,_,_,_,pre,_,unique⟩ :=
      Definable.ordered_factor Z _ Laver.ordered ρ α B R b row
    obtain ⟨rfl,rfl,rfl⟩ := unique A T t raw
    exact pre
  have nT := ((Definable.decode Z Laver.formula ρ B R b A T t).mp raw).1
  have nA : Name_d M B A := ⟨L,two.root,two.closed⟩
  have nz := check_name_l M (check_range_l M zf) row.base cw
  obtain_dep ⟨x,cx,nx,_⟩ := zf_check_l M zf row.base X
  obtain_dep ⟨μ,ng⟩ := ng_name_exists_l M zf B N
  intro m master keep τ K quot nt hit
  obtain_dep ⟨u,ul,hu,sel⟩ := row_select_l zf row two pool repr quot nt hit
  have nu : Name_d M B u := ⟨L,ul,two.closed⟩
  let η := guardedEnv c x A T μ u
  have env : ∀ i, Name_d M B (η.bound i) :=
    Fin.cases nu (Fin.cases ng.1 (Fin.cases nT (Fin.cases nA (Fin.cases nx (fun _ => nz)))))
  have force := force_guarded Z enum onto hull an tn cn dn row two repr closed choose fn bn rn wn
    master keep lift ad hb hr cw nc cx ng raw quot nt hit hu sel env
  have mb : Below_d M B R B m b := ⟨master.1,master.2.1,row.top m master.1⟩
  obtain_dep ⟨s,j,sl,key,jc,guard⟩ :=
    two_step_witness_l row.order Z guardedSchema η 3 env two pool mb force
  have ns : Name_d M B s := ⟨L,sl,two.closed⟩
  obtain ⟨le,ms⟩ := guarded_lower Z guard
  obtain_dep ⟨q,app⟩ := row_append_exists_l M kp α t m s
  obtain_dep ⟨hw,reg,lt,hh,_,_,_,_,_,model,inc,elem⟩ := hull
  have first := two_step_master_l row.order Z hw reg lt hh model.2 inc elem bn.2 rn.2 bn.2 two
    (row_repr_order_l zf two row.rows repr fin.order) nT jc key master ng ms
  have good := row_repr_master_l Z hw reg lt hh model.2 inc elem an tn cn dn two row.rows repr
    first (show Row_code_d M α t j q from ⟨m,s,key,app⟩)
  have low := row_select_below_l zf row two repr nT nu ns master.1 le sel
  exact ⟨q,good.1,⟨(row.rows m master.1).graph,
    row_append_prefix_l (KP.mem_irrefl_d kp α) (row.rows m master.1) app⟩,good,
    row_quot_lower_step_l zf row two repr link master.1 good.1 app low,
    guarded_transfer Z hw zero row fin two repr raw pre read charts cw cx ng nu master.1 app good guard⟩

end RowQuotient
end InfinitaryCombinatorics.CountableSupport
