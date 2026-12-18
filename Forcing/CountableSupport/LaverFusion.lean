import LaverRun

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Laver
open YesMetaZFC.SetTheory.Descriptive Miller
variable {ω S A T B R p q r t s v u x D : M.Domain}
local_alias "order" => TreeFactor.TreeOrder_d (M := M) test ω A T S
local_alias "aux" => Miller.Poset_d pairs ω B R S
variable {N J o X H L K i : M.Domain}
local_alias "seq" => Run pairs ω B R N o X H p
local_alias "steps" => ∀ i j L K, M.SuccessorOf j i → Entry_d M i L H → Entry_d M j K H →
  ∀ v Q, Entry_d M v Q K → Direct_d pairs ω S A T J i L v Q

theoremₛ front_splits (hw : M.IsOmega ω) (m : aux) (run : seq) (f : Fusion M S H q)
    (il : Entry_d M i L H) (tp : Entry_d M t r L) : Split_d pairs ω q t := by
  intro n hn
  obtain_dep ⟨j,ij,hj⟩ := hw.1.2 i (run.seq.input_mem_of_pairMember il)
  obtain_dep ⟨K,_,jk⟩ := run.seq.2.2 j hj
  obtain_dep ⟨a,ha,na,w,v,Q,ext,wv,vq⟩ := (run.step i j L K ij il jk).1 t r tp n hn
  have ts := nodes Z m (run.valid i L il) tp
  obtain_dep ⟨l,hl,fn⟩ := (m.1 t).mp ts
  obtain_dep ⟨k,w',hk,fn',ext'⟩ := ZF.fseq_end_exists_l pairs zf hw hl fn ha
  have same := fseq_end_rebuild_l pairs Z.1 ext ext'
  subst w'
  exact ⟨a,ha,na,w,(f w).mpr ⟨(m.1 w).mpr ⟨k,hk,fn'⟩,j,K,v,Q,jk,vq,wv⟩,ext⟩

variable (M : Structure.{u}) in
set_predicate Miss_d / miss_m (H x i) in M :=
  ⟪∀ L v Q, entry_sat_l(i,L,H) → entry_sat_l(v,Q,L) → ¬ x ⊆ v⟫

/-- A nonsplitting node above the trunk would have to miss every
front. Induct in the model, using that a step never skips a level. -/
theoremₛ fusion_branches (hw : M.IsOmega ω) (pos : order) (m : aux)
    (run : seq) (next : ∀ i j L K, M.SuccessorOf j i → Entry_d M i L H → Entry_d M j K H →
      ∀ v Q, Entry_d M v Q K → BranchAt_d pairs ω L v) :
    ∃ q, Fusion M S H q ∧ M.mem q A ∧ M.MemberSubset q p := by
  obtain_dep ⟨q,f,hq,sub⟩ := fuse Z hw m run
  obtain_dep ⟨e,empty,_⟩ := hw.1.1
  obtain_dep ⟨L,t,el,root⟩ := run.start e empty
  have tp := (root t p).mpr ⟨rfl,rfl⟩
  have ts := nodes Z m (run.valid e L el) tp
  refine ⟨q,f,member Z pos ⟨m.1,((m.2.1 q).mp hq).1,t,
    (f t).mpr ⟨ts,e,L,t,p,el,tp,fun _ h => h⟩,?_,?_⟩,sub⟩
  · intro x hx
    obtain_dep ⟨u,P,up,_,comp⟩ := locate Z hw m run f el hx
    exact ((root u P).mp up).1 ▸ comp
  intro x hx tx
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨xs,j,K,v,Q,jk,vq,xv⟩ := (f x).mp hx
  have conflict {a Y y P} (ay : Entry_d M a Y H) (yp : Entry_d M y P Y)
      (xy : M.MemberSubset x y) (yx : M.MemberSubset y x) : False := by
    have eq := Z.1.eq_of_same_members y x fun z => ⟨yx z,xy z⟩
    exact no (eq ▸ front_splits Z hw m run f ay yp)
  have miss : ∀ i, M.mem i ω → Miss_d M H x i := by
    apply hw.induction (Miss_d M H x)
    · obtainₛ C,law := ⟪i ∈ ω | miss_sat_l(H,x,i)⟫
      exact ⟨C,law⟩
    · intro z hz Y y P zy yp xy
      have ze := Z.1.eq_of_same_members z e (fun a =>
        ⟨fun h => (hz a h).elim,fun h => (empty a h).elim⟩)
      subst z
      have yl := run.seq.1.2 e Y L zy el
      subst Y
      exact conflict el yp xy (((root y P).mp yp).1.symm ▸ tx)
    intro i hi ih a ia Y y P ay yp xy
    obtain_dep ⟨U,_,iu⟩ := run.seq.2.2 i hi
    obtain_dep ⟨w,W,b,ww,_,ext⟩ := next i a U Y ia iu ay y P yp
    exact conflict ay yp xy (child Z hw m xs ext (ih U w W iu ww) (.inl xy))
  exact miss j (run.seq.input_mem_of_pairMember jk) K v Q jk vq xv

theoremₛ fusion (hw : M.IsOmega ω) (pos : order) (m : aux)
    (run : seq) (next : steps) :
    ∃ q, Fusion M S H q ∧ M.mem q A ∧ M.MemberSubset q p := by
  exact fusion_branches Z hw pos m run (fun i j L K ij il jk v Q e => (next i j L K ij il jk v Q e).1)

/-- All nodes in the fusion above a front node belong to its label. -/
theoremₛ above (hw : M.IsOmega ω) (m : aux) (run : seq) (f : Fusion M S H q)
    (il : Entry_d M i L H) (tp : Entry_d M t r L)
    (hx : M.mem x q) (tx : M.MemberSubset t x) : M.mem x r := by
  have front := run.valid i L il
  obtain_dep ⟨v,Q,vq,h,comp⟩ := locate Z hw m run f il hx
  have eq : r = Q := by
    rcases comp with xv | vx
    · exact (front.2 t r v Q tp vq (go tx xv)).2
    exact (compare Z hw m (nodes Z m front tp) (nodes Z m front vq)
      ((f x).mp hx).1 tx vx).elim (fun tv => (front.2 t r v Q tp vq tv).2)
        (fun vt => (front.2 v Q t r vq tp vt).2.symm)
  exact eq.symm ▸ h

end Laver
end InfinitaryCombinatorics.CountableSupport
