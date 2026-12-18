import RandomHistory

/-! Project the enriched history and apply the two previously proved fusion theorems. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomTree
open RandomCode CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal YesMetaZFC.SetTheory.Descriptive
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "aux" => Miller.Poset_d pairs w B R S
local_alias "order" => TreeFactor.TreeOrder_d (M := M) Laver.test w A T S
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "pool" => Pool_d pairs w S A B T D Q E J x k N I
local_alias "spaceD" => Arena_d pairs w A Q D
local_alias "playSeq" => Play pairs w S A T B R Q N I V o σ X H U p z
local_alias "fused" => Miller.Fusion M S H q

theoremₛ play (hw : M.IsOmega w) (m : aux) (trees : Trees M w S A T B)
    (space : spaceD) (good : pool) (hull : Hsub_d pairs w χ τ N)
    (empty : ∀ a, ¬ M.mem a o) (an : M.mem A N) (inj : M.IsSetInjectionFromTo pairs σ N w)
    (hn : M.mem ε N) (hq : M.mem ε Q) (hz : M.mem z I) (c : Tag_d M z t p h) :
    ∃ V X H U, playSeq := by
  obtainₛ W,rect := ⟪S × A⟫ using pairs
  obtain_dep ⟨V,bound⟩ := bounds Z hw Q
  have pn := (tag_from Z hull (good z hz).2.1 c).2.1
  obtain_dep ⟨F,L,base,f,zf',root⟩ := initial Z m trees space good rect bound hz c pn
  obtain_dep ⟨U,Y,seq,lev,first,step⟩ :=
    labelled Z hw m trees space good hull rect bound empty an inj hn hq base
  obtainₛ X,px := ⟪𝒫(W)⟫
  obtainₛ H,fn,read := ⟪i ∈ w ↦ K ∈ X | ∃ G, entry_sat_l(i,G,U) ∧
    Formula.satisfies_isFunctionFromTo_iff(G,K,V)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨G,_,ig⟩ := seq.2.2 i hi
    obtain_dep ⟨_,K,_,_,g⟩ := lev i G ig
    exact ⟨K,G,ig,g⟩
  case unique =>
    rintro i _ A B ⟨G,ig,g⟩ ⟨K,ik,k⟩
    have eq := seq.1.2 _ _ _ ig ik
    subst K
    exact domain Z g k
  case bound =>
    rintro i K _ ⟨G,ig,g⟩
    obtain_dep ⟨_,V',sub,_,g'⟩ := lev i G ig
    exact (px K).mpr (domain Z g' g ▸ sub)
  have labels i K (ik : ent i K H) := ((read i K).mp ik).2
  have valid i K (ik : ent i K H) : Miller.Front_d pairs w B N K := by
    obtain_dep ⟨G,ig,g⟩ := labels i K ik
    obtain_dep ⟨_,K',_,fr,g'⟩ := lev i G ig
    exact domain Z g' g ▸ fr
  have next i j K M' (s : M.SuccessorOf j i) (ik : ent i K H) (jm : ent j M' H) :
      Miller.Advance_d pairs w B R o i K M' := by
    obtain_dep ⟨G,ig,g⟩ := labels i K ik
    obtain_dep ⟨F',jf,f'⟩ := labels j M' jm
    obtain_dep ⟨K',L',_,_,g',ff,adv,_⟩ := step i j G F' s ig jf
    exact domain Z g' g ▸ domain Z ff f' ▸ adv
  refine ⟨V,X,H,U,⟨fn,valid,?_,next,Miller.chain_of_steps Z hw fn next⟩,
    labels,fun i G ig => (lev i G ig).1,?_,step,ancestry Z hw seq step⟩
  · intro e emp
    have eq := Z.1.eq_of_same_members e o fun x =>
      ⟨fun a => (emp x a).elim,fun a => (empty x a).elim⟩
    subst e
    exact ⟨L,t,(read o L).mpr ⟨seq.input_mem_of_pairMember first,F,first,f⟩,root⟩
  intro G og
  exact seq.1.2 o F G first og ▸ zf'

theoremₛ fusion (hw : M.IsOmega w) (m : aux) (trees : Trees M w S A T B)
    (run : playSeq) : ∃ q, fused ∧ M.mem q A ∧ M.MemberSubset q p := by
  by_cases eq : A = B
  · subst A
    exact Miller.fuse Z hw m run.run
  have pos := trees.kind.resolve_left eq
  apply Laver.fusion_branches Z hw pos m run.run
  intro i j L K ij il jk s r sr
  obtain_dep ⟨F,fi,f⟩ := run.labels i L il
  obtain_dep ⟨G,gj,g⟩ := run.labels j K jk
  obtain_dep ⟨y,h,hy,c⟩ := entry_tag Z g sr
  obtain_dep ⟨_,_,_,_,_,_,_,_,all⟩ := run.step i j F G ij fi gj
  obtain_dep ⟨a,ha,n,_,_,t,d,b,v,q,g',ta,vs,_,_,_,_,u,ud,ext,_,choice⟩ := all y hy
  obtain ⟨rfl,rfl,rfl⟩ := tag_eq vs c
  have same := choice.resolve_left eq
  subst u
  exact ⟨t,d,n,tag_entry Z f ha ta,ud,ext⟩

end RandomTree
end InfinitaryCombinatorics.CountableSupport
