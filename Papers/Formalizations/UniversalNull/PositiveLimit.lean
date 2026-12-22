import Formalizations.UniversalNull.SumLimit

/-! Endpoint and strict positivity tests for the grid codes. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
variable {A B R S D V z b F G T x y a d t : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
variable {w U W X Y I J L H K Q P E C i j k l n f g h u v m p q r s : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {o d e N O : M.Domain}
open CantorMass

theoremₛ null_limit (trials : Trials_d pairs w J I L) (panel : Panel_d pairs A R z J F)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H) (lim : Limit_d pairs w H F z r)
    (nk : ent n k r) : ∀ i, ¬ M.mem i k := by
  obtain_dep ⟨U,hu,ok⟩ := lim.2 n k nk
  obtain_dep ⟨D,du⟩ := ultra.2.1 U hu
  obtain_dep ⟨X,cut,cell⟩ := ok D du
  obtain_dep ⟨C,E,cd,ex,f,fn⟩ := cell.2.1
  obtain_dep ⟨d,hd⟩ := (trials.1 D (ultra.1.1 U hu D du)).2.2
  intro i hi
  obtain_dep ⟨v,pair⟩ := (pairs).total i d
  obtain_dep ⟨u,he,_⟩ := fn.1.2.2 v ((cd v).mpr ⟨i,hi,d,hd,pair⟩)
  obtain_dep ⟨_,_,j,jx,_⟩ := (ex u).mp he
  obtain_dep ⟨_,W,jw,zw⟩ := (cut j).mp jx
  obtain_dep ⟨_,_,_,states⟩ := panel
  exact (states j W jw).1.2.1 zw

theoremₛ full_limit (hw : M.IsOmega w) (trials : Trials_d pairs w J I L)
    (panel : Panel_d pairs A R z J F) (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (hb : M.mem b A) (top : ∀ x, M.mem x A → ent x b R)
    (lim : Limit_d pairs w H F b r) (nk : ent n k r) : k = n := by
  obtain_dep ⟨U,hu,ok⟩ := lim.2 n k nk
  obtain_dep ⟨D,du⟩ := ultra.2.1 U hu
  obtain_dep ⟨X,cut,cell⟩ := ok D du
  obtain_dep ⟨_,_,fn,states⟩ := panel
  have sub : M.MemberSubset D X := by
    intro j hj
    have jj := (trials.1 D (ultra.1.1 U hu D du)).1 j hj
    obtain_dep ⟨W,_,jw⟩ := fn.2.2 j jj
    have state := states j W jw
    obtain_dep ⟨x,xw⟩ := state.1.2.2.1
    exact (cut j).mpr ⟨hj,W,jw,state.2.1 x xw b hb (top x (state.1.1 x xw))⟩
  obtainₛ C,cd := ⟪n × D⟫ using pairs
  obtainₛ E,ex := ⟪n × X⟫ using pairs
  have le := cell.2.2 n (.inr rfl) ⟨C,E,cd,ex,
    CantorMass.product Z cd ex (CantorMass.refl Z n) (CantorMass.inc Z sub)⟩
  rcases cell.1 with kn | eq
  · rcases le with lt | eq
    · exact (KP.mem_irrefl_d kp n (((hw.isOrdinal kp).mem
        (lim.1.input_mem_of_pairMember nk)).transitive k kn n lt)).elim
    exact eq.symm
  exact eq

theoremₛ positive_limit (hw : M.IsOmega w) (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (sub : M.MemberSubset L H) (lim : Limit_d pairs w H F x r)
    (hn : M.mem n w) (fr : Frequent_d pairs L F n x) :
    ∃ m k, ent m k r ∧ ∃ i, M.mem i k := by
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨l,lo,hl⟩ := hw.1.2 o ho
  obtain_dep ⟨m,mn,hm⟩ := hw.1.2 n hn
  obtain_dep ⟨k,_,mk⟩ := lim.1.2.2 m hm
  obtain_dep ⟨U,hu,ok⟩ := lim.2 m k mk
  obtain_dep ⟨V,hv,enough⟩ := fr
  obtain_dep ⟨D,_,du,dv⟩ := common_trial ultra hu (sub V hv)
  obtain_dep ⟨X,cut,cell⟩ := ok D du
  obtain_dep ⟨E,ex,de⟩ := enough D dv X cut
  have wo := hw.isOrdinal kp
  have om : M.mem o m := by
    rcases wo.compare_eq_l Z.1 ho hn with eq | lt | gt
    · exact eq.symm ▸ mn.predecessor_mem
    · exact (mn o).mpr (.inl lt)
    exact (empty n gt).elim
  have one i (hi : M.mem i l) : i = o := by
    rcases (lo i).mp hi with lt | eq
    · exact (empty i lt).elim
    exact Z.1.eq_of_same_members i o eq
  have lm : M.mem l m ∨ l = m := by
    rcases wo.compare_eq_l Z.1 hl hm with eq | lt | gt
    · exact .inr eq
    · exact .inl lt
    exact (empty o ((one m gt) ▸ om)).elim
  obtainₛ C,cd := ⟪l × D⟫ using pairs
  obtain_dep ⟨T,see,_,size⟩ := CantorMass.tags Z cd
  have dc := (size o lo.predecessor_mem C (by
    intro v
    refine ⟨fun vc => ⟨vc,?_⟩,And.left⟩
    obtain_dep ⟨i,hi,d,_,pair⟩ := (cd v).mp vc
    exact (one i hi) ▸ see v i d vc pair)).2
  obtainₛ B,bx := ⟪m × X⟫ using pairs
  have eb := CantorMass.product Z ex bx
    (CantorMass.inc Z ((wo.mem hm).transitive.memberSubset mn.predecessor_mem)) (CantorMass.refl Z X)
  have good := cell.2.2 l lm ⟨C,B,cd,bx,CantorMass.trans Z dc (CantorMass.trans Z de eb)⟩
  refine ⟨m,k,mk,o,?_⟩
  rcases good with lt | eq
  · exact (wo.mem (lim.1.output_mem_of_pairMember mk)).transitive l lt o lo.predecessor_mem
  exact eq ▸ lo.predecessor_mem

end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
