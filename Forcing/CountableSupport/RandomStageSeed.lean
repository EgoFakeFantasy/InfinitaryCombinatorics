import RandomAdjacent
import RandomFusion
import RandomToolSelector

/-! Ground choices for every strict interval, including limits of countable cofinality. -/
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

/-- A single ground parameter suffices for all points, all incoming
lists and all stages up to the indicated row. The two selectors are
formed before the elementary hull and use its lift only afterwards. -/
theoremₛ stage_seed {φ : UnarySchema 2} {ρ : Env M 0}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (spec : Definable.Ordered.{u} φ) (factor : Factor.{u} φ)
    (hw : M.IsOmega w) (alpha : Alphabet_d pairs w E) (part : Partition_d pairs w J)
    (rule : Row_rule_d pairs true w (successor (Definable.nameSchema φ)) ρ)
    (it : Row_iteration_d pairs true w b (successor (Definable.nameSchema φ)) ρ δ F G)
    (hd : ent γ D F) (hv : ent γ V G) :
    ∃ K, ∀ χ I N, Hsub_d pairs w χ I N → M.mem w N → M.mem F N → M.mem G N → M.mem K N →
      ∀ u v, Hlift_d M w δ F G b χ I N u v → ∀ C, M.mem C N → Check_graph_d M b C →
        (∀ γ D, ent γ D F → ∃ a, ent D a C) →
        ∀ x, M.MemberSubset x w → Stage Z w b F G N E J x γ := by
  have sys := it.1
  have base := (sys.stages γ D V hd hv).base
  obtain_dep ⟨f,fn,pick⟩ := step_selector Z (Definable.nameSchema φ) ρ δ F G b
  obtain_dep ⟨g,gg,select⟩ := tool_selector Z (Definable.nameSchema φ) ρ w b δ F G E J
  obtain_dep ⟨d,cw,_⟩ := zf_check_l M zf base w
  obtain_dep ⟨P,sup⟩ := room Z w D
  obtain_dep ⟨t,T,graph,pt⟩ := check_exists_l M Z.1 (check_ind_l M zf) (check_ops_l M zf) b P
  obtain_dep ⟨L,prepare⟩ := parameters Z enum onto hw sys base alpha part
  obtain_dep ⟨a,tag⟩ := RandomTree.tag Z f g d
  obtain_dep ⟨c,key⟩ := RandomTree.tag Z P T L
  obtain_dep ⟨K,pair⟩ := (pairs).total a c
  refine ⟨K,?_⟩
  intro χ I N hull wn fn' gn kn u v lift C cn check total x xw
  obtain ⟨na,nc⟩ := hull_coords Z hull kn pair
  obtain ⟨nf,ng,nd⟩ := tag_from Z hull na tag
  obtain ⟨pn,tn,ln⟩ := tag_from Z hull nc key
  have prep := prepare χ I N hull wn fn' gn ln u v lift C cn check total
  apply of_adjacent Z enum onto hull prep rule it hd hv xw
  intro α B R β D' V' an bn le succ hb hr hd' hv'
  obtain_dep ⟨A,T',t',L',C',S,_,_,raw,pool,two,repr,_,_,_,_,nt,nC,link⟩ :=
    read_presentation Z spec it hull fn nf pick bn succ hb hr hd' hv'
  have last := sys.links β γ D' V' D V hd' hv' hd hv le
  exact adjacent_step Z enum onto spec factor hull an nt nC
    (hull_lookup Z hull sys.conditions.2.1 fn' bn hd')
    (hull_lookup Z hull sys.conditions.2.1 fn' an hb)
    (hull_lookup Z hull sys.relations.2.1 gn an hr)
    (sys.stages α B R hb hr) (sys.stages β D' V' hd' hv') two pool repr link lift
    ((sys.conditions.2.2 α).mpr ⟨B,hb⟩) hb hr cw nd raw alpha xw
    (prep.read β D' V' bn hd' hv' last.mem).1 ⟨pn,T,t,tn,graph,pt⟩ (sup D' V' · last.mem)
    (fun Q bank => supply Z enum onto spec factor hull sys alpha part gg ng select bn succ
      hb hr hd' hv' two repr link raw bank)

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
