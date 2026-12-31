import RandomStart
import SplitStart
import RandomZero
import RandomStageSeed

/-! Dense avoidance of an arbitrary new test at a nonempty stage. -/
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

/-- The point is chosen *after* putting the requested table and
its constant trial name into the hull. The argument works for each
old set of positive outer measure, regardless of measurability. -/
theoremₛ dense {φ : UnarySchema 2} {ρ : Env M 0}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (spec : Definable.Ordered.{u} φ) (factor : Factor.{u} φ)
    (hw : M.IsOmega w) (alpha : Alphabet_d pairs w E) (part : Partition_d pairs w J)
    (rule : Row_rule_d pairs true w (successor (Definable.nameSchema φ)) ρ)
    (pr : Row_pr_rule_d pairs (successor (Definable.nameSchema φ)) ρ)
    (it : Row_iteration_d pairs true w b (successor (Definable.nameSchema φ)) ρ δ F G)
    (hd : ent γ D F) (hv : ent γ V G) (bg : M.mem b γ)
    (pos : Positive_d pairs w X) : Avoids pairs w D V E J X := by
  have sys := it.1
  have fin := sys.stages γ D V hd hv
  obtain_dep ⟨P,py,sub,large⟩ := pos
  obtain_dep ⟨B,R,hb,hr⟩ := prefix_rows Z sys hd bg
  have row := sys.stages b B R hb hr
  have link := sys.links b γ B R D V hb hr hd hv (fun i hi => (sys.empty i hi).elim)
  obtain_dep ⟨K,arrange⟩ := stage_seed Z enum onto spec factor hw alpha part rule it hd hv
  obtain_dep ⟨Q,bank⟩ := stock Z w D V
  obtainₛ U,pd := ⟪D × Q⟫ using pairs
  obtainₛ W,rect := ⟪U × w⟫ using pairs
  obtain_dep ⟨C,toTest⟩ := reflect_tests Z hw py alpha J
  obtain_dep ⟨Y,space⟩ := ZF.exists_functionSpace zf pairs w w
  obtain_dep ⟨t,T,graph,pt⟩ := check_exists_l M Z.1 (check_ind_l M zf) (check_ops_l M zf) b Y
  obtain_dep ⟨a,first⟩ := RandomTree.tag Z K C Q
  obtain_dep ⟨d,second⟩ := RandomTree.tag Z γ Y T
  obtain_dep ⟨c,key⟩ := (pairs).total a d
  obtain_dep ⟨j,empty,hj⟩ := hw.1.1
  obtain_dep ⟨l,s,hl⟩ := hw.1.2 j hj
  have small := ZF.finite_countable_l pairs zf hw (ZF.finite_empty_l pairs zf hw empty)
  intro H dec p hp
  have hq := (bank H).mpr dec
  obtain_dep ⟨f,seq,same⟩ := constant_trials Z pd rect hp hq hl
  obtain_dep ⟨θ,check,_⟩ := zf_check_l M zf row.base f
  obtain_dep ⟨_,size,seed⟩ := add_four Z hw small c p H θ
  obtain_dep ⟨_,χ,I,N,u,v,G',_,hull,inc,wn,fn,gn,_,bn,_,jn,lift,checked,total,_⟩ :=
    row_iteration_pr_prepare_l Z hw rule pr it size
  obtain ⟨_,cn,pn,hn,nt⟩ := seed N inc
  obtain ⟨na,nd⟩ := hull_coords Z hull cn key
  obtain ⟨kn,nc,qn⟩ := tag_from Z hull na first
  obtain ⟨ny,yn,tn⟩ := tag_from Z hull nd second
  obtain_dep ⟨x,hx,rand⟩ := randoms Z hw py hull.2.2.2.2.1 large sub
  have pass := toTest χ I N hull wn nc x rand
  have base := empty_master Z sys.empty row bn
  have kept := master_zero Z sys.empty row hull (hull_lookup Z hull sys.conditions.2.1 fn bn hb)
    (hull_lookup Z hull sys.relations.2.1 gn bn hr) space ⟨yn,T,t,tn,graph,pt⟩ alpha pass base
  have interval := arrange χ I N hull wn fn gn kn u v lift G' jn checked total x pass.1
    ny b B R D V bn bg hb hr hd hv
  obtain_dep ⟨r,rp,k,hk,miss⟩ := start Z enum onto sys.empty row fin link base kept interval bank qn
    hp pn hn s.predecessor_mem hl seq same hq check nt
  exact ⟨r,rp,x,hx,j,hj,k,hk,miss⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
