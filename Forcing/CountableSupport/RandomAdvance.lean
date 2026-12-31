import RandomRelayLift
import IntervalInduction
import RandomContinuation

/-! The common extension step for composition and countable-support limits. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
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
/-- Extend to the middle row, preparing a continuation with a
prescribed dense-set hit and a new column. The cut is used for a
limit thread. The last implication composes two intervals. -/
theoremₛ advance (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hull : Hsub_d pairs w χ I N) (wn : M.mem w N) (alpha : Alphabet_d pairs w E)
    (bn : M.mem β N) (ab : M.MemberSubset α β)
    (row : Row_stage_d M α B R b) (next : Row_stage_d M β C S b)
    (first : Row_link_d pairs α B R C S) (last : Row_link_d pairs β C S D V)
    (O : Cond_order_d M D V D)
    (bank : Stock_d M w D V Q)
    (np : M.mem P N) (reserve : Stock_d M w C S P)
    (tr : Transport Z w b J N β C S D V Q U i Y f) (can : CanShift Z w b B R D Q N f)
    (trace : TrialTrace Z w b C S D N)
    (left : Interval Z w b α B R C S N E J x)
    (master : Mstr_d M B R B N m) (keep : Master Z w b B R N E J x m)
    (quot : Row_quot_d pairs α B b D N K) (name : Name_d M B τ)
    (hit : Mem_force_d M B R B m τ K) (valid : Valid Z w b B R D V Q N m τ θ)
    (env : Env M 0) :
    ∃ s W ξ, Mstr_d M C S C N s ∧ M.IsRestrictionOf pairs m s α ∧
      Master Z w b C S N E J x s ∧ Row_quot_d pairs β C b D N W ∧ Mem_force_d M C S C s τ W ∧
      Row_cut_lower_d pairs α B R b D N τ m β S s ∧
      Record_d (M := M) carry env w b C S D V Q N E J x i Y U s τ θ ξ ∧
      ∀ q, M.IsRestrictionOf pairs s q β → Row_quot_lower_d pairs β C S b D V N τ s q →
        Row_quot_lower_d pairs α B R b D V N τ m q := by
  obtain_dep ⟨hw,reg,_,hh,_,_,_,_,_,model,sub,elem⟩ := id hull
  have link := row_link_comp_l zf O ab first last
  obtain_dep ⟨σ,K',g,G,ns,qs,proj,cg,app,sk,rel⟩ :=
    row_project_name_l zf hw reg.isLimitOrdinal hh model.2 sub elem bn ab row last quot name hit
  obtain_dep ⟨ψ,mapF⟩ := reindex_name Z enum onto row link master quot name hit valid can
  have ready := project_valid Z hull wn row O first last link quot name hit proj cg rel tr reserve valid mapF
  obtain_dep ⟨s,ms,rest,low,kept,good⟩ := left m master keep σ K' qs ns sk P ψ reserve np ready
  obtain_dep ⟨a,gn⟩ := gname_exists_l zf next.base
  have accept := row_quot_accept_l zf row.order next.order first ns ms.1 rest qs sk gn low
  obtain_dep ⟨W,qt,_,tk⟩ := row_quot_transfer_l zf row next.order first ms.1 rest
    proj cg quot name ns hit rel gn accept
  have cut := row_cut_project_l zf hw reg.isLimitOrdinal hh model.2 sub elem bn ab row proj app low
  obtain_dep ⟨ξ,record⟩ := continuation Z enum onto hull wn alpha row next first last O master.1 rest
    name valid bank tr mapF trace ms good qt tk env
  exact ⟨s,W,ξ,ms,rest,kept,qt,tk,cut,record,fun q sq final =>
    row_quot_lower_comp_l zf hw reg.isLimitOrdinal hh model.2 sub elem bn ab
      row next.order first proj app name ms.1 rest sq low final⟩

/-- The existence of a valid trial already supplies a table in the
hull. This avoids having to add a default test to the definition. -/
theoremₛ one_table (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (row : Row_stage_d M α B R b) (link : Row_link_d pairs α B R D V)
    (master : Mstr_d M B R B N m)
    (quot : Row_quot_d pairs α B b D N K) (name : Name_d M B τ)
    (hit : Mem_force_d M B R B m τ K) (valid : Valid Z w b B R D V Q N m τ θ) :
    ∃ H, M.mem H Q ∧ M.mem H N := by
  obtain_dep ⟨A,gen,gm⟩ := internal_generic_l row.order enum onto master.1 master.2.1
  obtain_dep ⟨e,chk,_,_⟩ := check_map_l row.order zf gen (gen.upward m b gm row.base (row.top m master.1))
  obtain_dep ⟨r,_,_,vr⟩ := read_quotient Z row link quot name hit gen gm e chk
  obtain_dep ⟨F,vf⟩ := name_value_l (R := R) (z := B) (U := A) valid.1
  have ez := preserves_zfc_l row.order Z gen
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨_,H,_,_,_,_,hq,hn,_⟩ := (valid.2 A gen gm ez e chk r vr F vf).2.2 o ho
  exact ⟨H,hq,hn⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
