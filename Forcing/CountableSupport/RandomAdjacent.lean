import RandomReplyTransfer
import RandomForceReply

/-! The adjacent interval theorem, with no restriction on the incoming quotient name. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomPreservation RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

local_alias "mark" => Bounding.Mark_d M
local_alias "tagged" => RandomTree.Tag_d M
variable {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B Ω
variable {π : M.Domain}

/-- One adjacent interval of the actual iteration. The prefix
condition is kept verbatim, including at a nontrivial prefix. -/
theoremₛ adjacent_step {φ : UnarySchema 2} {ρ : Env M 0}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (spec : Definable.Ordered.{u} φ) (factor : Factor.{u} φ)
    (hull : Hsub_d pairs w χ I N) (an : M.mem α N)
    (tn : M.mem t N) (cn : M.mem C N) (dn : M.mem D N)
    (bn : M.mem B N) (rn : M.mem R N)
    (row : Row_stage_d M α B R b) (fin : Row_stage_d M β D V b)
    (two : Two_step_d M B R B b A T L C S) (pool : Name_pool_d M B A t L)
    (repr : Row_repr_d M α t C S D V) (link : Row_link_d pairs α B R D V)
    (lift : Hlift_d M w δ F G b χ I N ω v)
    (ad : M.mem α δ) (hb : ent α B F) (hr : ent α R G)
    (cw : Check_d M b w d) (nd : M.mem d N)
    (raw : names (Definable.nameSchema φ) ρ B R b A T t)
    (alpha : Alphabet_d pairs w E) (xw : M.MemberSubset x w)
    (read : Tests Z w b D V N) (trace : Traced M N b P)
    (sub : ∀ Q, Stock_d M w D V Q → M.MemberSubset Q P)
    (supply : ∀ Q, Stock_d M w D V Q →
      ∃ π h, M.mem h N ∧ Issued_d (M := M) kit ρ w b α B R t D V A T E J Q π h) :
    Interval Z w b α B R D V N E J x := by
  have pre : Forces_d M B R B (preord_m .newest (.bound 1)) (ord_env_l M A T) b := by
    obtain_dep ⟨A',T',t',_,_,_,_,pre,_,unique⟩ :=
      Definable.ordered_factor Z _ spec ρ α B R b row
    obtain ⟨rfl,rfl,rfl⟩ := unique A T t raw
    exact pre
  have nT := ((Definable.decode Z φ ρ B R b A T t).mp raw).1
  have nA : Name_d M B A := ⟨L,two.root,two.closed⟩
  obtain_dep ⟨μ,ng⟩ := ng_name_exists_l M zf B N
  intro m master keep τ K quot nt hit Q θ bank _ valid
  obtain_dep ⟨π,h,hn,data⟩ := supply Q bank
  have np : Name_d M B π := by
    obtain_dep ⟨_,chart,_⟩ := id data.1
    exact chart.1
  obtain_dep ⟨a,code⟩ := six Z w D Q E J x
  obtain_dep ⟨c,ca,nc,_⟩ := zf_check_l M zf row.base a
  obtain_dep ⟨u,ul,_,sel⟩ := row_select_l zf row two pool repr quot nt hit
  have nu : Name_d M B u := ⟨L,ul,two.closed⟩
  let η := replyEnv c π θ A T μ u
  have env : ∀ i, Name_d M B (η.bound i) :=
    Fin.cases nu (Fin.cases ng.1 (Fin.cases nT (Fin.cases nA
      (Fin.cases valid.1 (Fin.cases np (fun _ => nc))))))
  have force := force_reply Z enum onto factor row two repr raw master keep lift an ad hb hr
    cw nd code ca ng data hn quot nt hit sel valid env link
  have mb : Below_d M B R B m b := ⟨master.1,master.2.1,row.top m master.1⟩
  obtain_dep ⟨s,j,sl,key,jc,guard⟩ :=
    two_step_witness_l row.order Z replySchema η 3 env two pool mb force
  have ns : Name_d M B s := ⟨L,sl,two.closed⟩
  obtain ⟨le,ms⟩ := reply_lower Z guard
  obtain_dep ⟨q,app⟩ := row_append_exists_l M kp α t m s
  obtain_dep ⟨hw,reg,lt,hh,_,_,_,_,_,model,inc,elem⟩ := id hull
  have first := two_step_master_l row.order Z hw reg lt hh model.2 inc elem bn rn bn two
    (row_repr_order_l zf two row.rows repr fin.order) nT jc key master ng ms
  have good := row_repr_master_l Z hw reg lt hh model.2 inc elem an tn cn dn two row.rows repr
    first (show Row_code_d M α t j q from ⟨m,s,key,app⟩)
  have low := row_select_below_l zf row two repr nT nu ns master.1 le sel
  have done := fun Ω gen gq => transfer Z hull alpha bn rn row fin two repr link nT pre
    trace (sub Q bank) data.1 code ca ng nu valid.1 master app good.1 guard (Ω := Ω) gen gq
  refine ⟨q,good,⟨(row.rows m master.1).graph,
    row_append_prefix_l (KP.mem_irrefl_d kp α) (row.rows m master.1) app⟩,
    row_quot_lower_step_l zf row two repr link master.1 good.1 app low,?_,
    fun Ω gen gq => (done Ω gen gq).2⟩
  intro Ω gen gq
  exact read q good Ω gen gq E J x alpha xw
    (fun H hn dec => (done Ω gen gq).1 H hn ((bank H).mpr dec))

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
